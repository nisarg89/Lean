import FairDivision.Finite.ProjectionRanking.StockRanking
import FairDivision.Finite.ProjectionRanking.Addition
import FairDivision.Finite.ProjectionRanking.EndpointGeometry

/-! At an odd total, transfer the one pivot item needed to exchange the
parent stocks. Each parity has an explicit dummy score. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.Finite.ProjectionRanking.EndpointRanking

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.ProjectionOrder FairDivision.Finite.ProjectionRanking.TopHalves
open FairDivision.Finite.ProjectionRanking.Replacement FairDivision.Finite.ProjectionRanking.StockRanking FairDivision.Finite.ProjectionRanking.Addition
open FairDivision.Finite.ProjectionRanking.StockSchedule FairDivision.Finite.ProjectionRanking.EndpointGeometry

private theorem real_keys_ties {m : ℕ} (S : Finset (Fin m)) (dummy dir : Plane)
    (hdir : dir ≠ (0,0)) (level : ℝ) :
    ((S.map (realEmbedding m)).filter (fun k => scoreKey (S,dummy) dir k = level)).card ≤ 2 := by
  classical
  have representation :
      (S.map (realEmbedding m)).filter (fun k => scoreKey (S,dummy) dir k = level) =
        (S.filter (fun j => projection dir (realPoint j) = level)).map (realEmbedding m) := by
    ext k
    cases k with
    | none =>
      have absent (T : Finset (Fin m)) : none ∉ T.map (realEmbedding m) := by
        intro present
        obtain ⟨j,_,equal⟩ := Finset.mem_map.mp present
        change some j = none at equal
        exact Option.some_ne_none j equal
      simp only [Finset.mem_filter, absent, false_and]
    | some j =>
      have member (T : Finset (Fin m)) : some j ∈ T.map (realEmbedding m) ↔ j ∈ T := by
        constructor
        · intro present
          obtain ⟨i,inside,equal⟩ := Finset.mem_map.mp present
          change some i = some j at equal
          exact Option.some.inj equal ▸ inside
        · intro present
          exact Finset.mem_map.mpr ⟨j,present,rfl⟩
      simp only [Finset.mem_filter, member]
      rfl
  rw [representation, Finset.card_map]
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans
    (real_tie_card dir hdir level)

private theorem pivot_not_tied {m : ℕ} (S : Finset (Fin m)) (f : Fin m) (absent : f ∉ S)
    (dummy dir : Plane) (hdir : dir ≠ (0,0)) :
    ∀ a ∈ S.map (realEmbedding m), ∀ b ∈ S.map (realEmbedding m), a ≠ b →
      scoreKey (S,dummy) dir a = scoreKey (S,dummy) dir b →
      scoreKey (S,dummy) dir (some f) ≠ scoreKey (S,dummy) dir a := by
  classical
  intro a ha b hb ne equal bad
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
  change projection dir (realPoint x) = projection dir (realPoint y) at equal
  change projection dir (realPoint f) = projection dir (realPoint x) at bad
  have contains : ({f,x,y} : Finset (Fin m)) ⊆
      Finset.univ.filter (fun j => projection dir (realPoint j) = projection dir (realPoint x)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj.elim (fun eq => eq ▸ bad) (fun h =>
      h.elim (fun eq => eq ▸ rfl) (fun eq => eq ▸ equal.symm))⟩
  have limit := (Finset.card_le_card contains).trans
    (real_tie_card dir hdir (projection dir (realPoint x)))
  have distinct : ({f,x,y} : Finset (Fin m)).card = 3 := Finset.card_triple_eq_three_iff.mpr
    ⟨fun eq => absent (eq.symm ▸ hx), fun eq => absent (eq.symm ▸ hy),
      fun eq => ne (congrArg (realEmbedding m) eq)⟩
  omega

private theorem add_to_even {m : ℕ} (S : Finset (Fin m)) (f : Fin m)
    (absent : f ∉ S) (even : S.card % 2 = 0)
    (dir : Plane) (hdir : dir ≠ (0,0)) :
    CloseFrames (S,realPoint f) (insert f S,realPoint f) dir := by
  classical
  let C := S.map (realEmbedding m)
  let score := scoreKey (S,realPoint f) dir
  have fOut : some f ∉ C := by simpa [C, realEmbedding] using absent
  have dOut : none ∉ C := by simp [C, realEmbedding]
  have keysS : keys S = C := by simp [keys, even, C]
  have odd : (insert f S).card % 2 ≠ 0 := by rw [Finset.card_insert_of_notMem absent]; omega
  have keysT : keys (insert f S) = insert (some f) (insert none C) := by
    simp [keys, odd, C, Finset.map_insert, realEmbedding, Finset.insert_comm]
  intro A B hA hB side
  let a := A.val
  let b := B.val
  have hcutA : RankCut (keys S) score a := rankCut_on_keys hA score (fun _ _ => rfl)
  have hcutB : RankCut (keys (insert f S)) score b :=
    rankCut_on_keys hB score (fun _ _ => rfl)
  have cutA : RankCut C score a := keysS ▸ hcutA
  have cutB : RankCut (insert (some f) (insert none C)) score b := keysT ▸ hcutB
  have cardA : 2 * a.card = C.card := keysS ▸ A.property.2
  have cardB : 2 * b.card = (insert (some f) (insert none C)).card := keysT ▸ B.property.2
  have fresh : some f ∉ insert none C := by simpa using fOut
  rw [Finset.card_insert_of_notMem fresh, Finset.card_insert_of_notMem dOut] at cardB
  obtain ⟨hiA,hiB,loA,loB⟩ := projected_rank_addition f score fOut dOut rfl cutA cutB
    (by omega) (real_keys_ties S (realPoint f) dir hdir)
    (pivot_not_tied S f absent (realPoint f) dir hdir)
  fin_cases side
  · change (projectedHalf A 0 \ projectedHalf B 0).card ≤ 1 ∧
      (projectedHalf B 0 \ projectedHalf A 0).card ≤ 1
    rw [projected_zero, projected_zero]
    exact ⟨hiA,hiB⟩
  · change (projectedHalf A 1 \ projectedHalf B 1).card ≤ 1 ∧
      (projectedHalf B 1 \ projectedHalf A 1).card ≤ 1
    rw [projected_one, projected_one]
    change (((keys S \ a).eraseNone) \ ((keys (insert f S) \ b).eraseNone)).card ≤ 1 ∧
      (((keys (insert f S) \ b).eraseNone) \ ((keys S \ a).eraseNone)).card ≤ 1
    rw [keysS, keysT]
    exact ⟨loA,loB⟩

private theorem add_to_odd {m : ℕ} (S : Finset (Fin m)) (f : Fin m)
    (pivot : f.val = m / 2) (absent : f ∉ S) (odd : S.card % 2 = 1)
    (singleBand : (∀ j ∈ S, j.val < m / 2) ∨ (∀ j ∈ S, f.val < j.val))
    (dir : Plane) (hdir : dir ≠ (0,0)) :
    CloseFrames (S,(0,0)) (insert f S,(0,0)) dir := by
  classical
  let C := S.map (realEmbedding m)
  let score := scoreKey (S,(0,0)) dir
  have fOut : some f ∉ C := by simpa [C, realEmbedding] using absent
  have dOut : none ∉ C := by simp [C, realEmbedding]
  have odd' : S.card % 2 ≠ 0 := by omega
  have keysS : keys S = insert none C := by simp [keys, odd', C]
  have even : (insert f S).card % 2 = 0 := by rw [Finset.card_insert_of_notMem absent]; omega
  have keysT : keys (insert f S) = insert (some f) C := by
    simp [keys, even, C, Finset.map_insert, realEmbedding]
  have opposite : OppositeAtTie C score none (some f) := by
    intro a ha b hb ne eq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    exact origin_opposite_at_pivot_tie dir hdir f x y pivot
      (fun equal => ne (congrArg (realEmbedding m) equal))
      (singleBand.elim (fun h => Or.inl ⟨h x hx,h y hy⟩)
        (fun h => Or.inr ⟨h x hx,h y hy⟩)) eq
  exact close_of_replacement dir score (fun _ _ => rfl) (fun _ _ => rfl) C
    none (some f) keysS keysT dOut fOut (real_keys_ties S (0,0) dir hdir) opposite

private theorem close_symm {m : ℕ} {S T : RankProfile m} {dir : Plane}
    (h : CloseFrames S T dir) : CloseFrames T S dir := by
  intro B A hB hA side
  exact (h A B hA hB side).symm

theorem rank_end_exchange {m : ℕ} (hm : m % 2 = 1) :
    ∃ (oldLeftDummy newRightDummy : Plane) (pivot : Fin m),
      pivot.val = m / 2 ∧
      movingStock m (m / 2) \ {pivot} = otherStock m 0 ∧
      insert pivot (otherStock m (m / 2)) = movingStock m 0 ∧
      ∀ dir : Plane, dir ≠ (0, 0) →
        CloseFrames (movingStock m (m / 2), oldLeftDummy)
          (otherStock m 0, newRightDummy) dir ∧
        CloseFrames (otherStock m (m / 2), oldLeftDummy)
          (movingStock m 0, newRightDummy) dir := by
  obtain ⟨f, pos, delete, add⟩ := odd_stocks_exchange hm
  let h := m / 2
  have atEnd : f ∈ movingStock m h := by
    simp only [movingStock, itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, pos]
    dsimp [h]
    omega
  have atStart : f ∈ movingStock m 0 := by
    simp only [movingStock, itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, pos]
    omega
  have absent0 : f ∉ otherStock m 0 := fun h => (Finset.mem_sdiff.mp h).2 atStart
  have absentH : f ∉ otherStock m h := fun h => (Finset.mem_sdiff.mp h).2 atEnd
  have addBack : insert f (otherStock m 0) = movingStock m h := by
    rw [← delete]
    have erase : movingStock m h \ {f} = (movingStock m h).erase f := by
      ext j
      simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [erase, Finset.insert_erase atEnd]
  have count0 := (stock_schedule (m := m) (i := 0) (Nat.zero_le _)).2.1
  have countH := (stock_schedule (m := m) (i := h) (le_refl _)).2.1
  by_cases ev : h % 2 = 0
  · refine ⟨realPoint f, realPoint f, f, pos, delete, add, fun dir ne => ⟨?_,?_⟩⟩
    · rw [← addBack]
      exact close_symm (add_to_even _ f absent0 (by rwa [count0]) dir ne)
    · rw [← add]
      exact add_to_even _ f absentH (by rwa [countH]) dir ne
  · have odd : h % 2 = 1 := by omega
    have upperStock (j : Fin m) (mem : j ∈ otherStock m 0) : f.val < j.val := by
      simp only [otherStock, movingStock, itemInterval, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and, pos] at mem ⊢
      omega
    have lowerStock (j : Fin m) (mem : j ∈ otherStock m h) : j.val < m / 2 := by
      simp only [otherStock, movingStock, itemInterval, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and] at mem
      have jbound := j.isLt
      dsimp [h] at *
      omega
    refine ⟨(0,0),(0,0),f,pos,delete,add,fun dir ne => ⟨?_,?_⟩⟩
    · rw [← addBack]
      exact close_symm (add_to_odd _ f pos absent0 (by rwa [count0]) (Or.inr upperStock) dir ne)
    · rw [← add]
      exact add_to_odd _ f pos absentH (by rwa [countH]) (Or.inl lowerStock) dir ne


end FairDivision.Finite.ProjectionRanking.EndpointRanking
