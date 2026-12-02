import FairDivision.Finite.ProjectionRanking.Extremes
import FairDivision.Finite.ProjectionRanking.StockSchedule

/-! The two parent stocks keep one-close optimal half choices across a
one-item translation of the moving window. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.Finite.ProjectionRanking.StockRanking

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.ProjectionOrder FairDivision.Finite.ProjectionRanking.Extremes
open FairDivision.Finite.ProjectionRanking.TopHalves FairDivision.Finite.ProjectionRanking.StockSchedule FairDivision.Finite.ProjectionRanking.Replacement

theorem rankCut_on_keys {m : ℕ} {S : RankProfile m} {dir : Plane} {A : Half S.1}
    (hA : RankOptimal (scoreKey S dir) A) (score : Keys m → ℝ)
    (eq : ∀ k ∈ keys S.1, scoreKey S dir k = score k) :
    RankCut (keys S.1) score A.val := by
  refine ⟨A.property.1, ?_⟩
  intro a ha b hb
  rw [← eq a (A.property.1 ha), ← eq b (Finset.mem_sdiff.mp hb).1]
  exact hA a ha b hb

theorem close_of_replacement {m : ℕ} {S T : RankProfile m} (dir : Plane)
    (score : Keys m → ℝ) (sameS : ∀ k ∈ keys S.1, scoreKey S dir k = score k)
    (sameT : ∀ k ∈ keys T.1, scoreKey T dir k = score k)
    (common : Finset (Keys m)) (depart enter : Keys m)
    (oldKeys : keys S.1 = insert depart common) (newKeys : keys T.1 = insert enter common)
    (oldOut : depart ∉ common) (newOut : enter ∉ common)
    (smallTies : ∀ level, (common.filter (fun k => score k = level)).card ≤ 2)
    (opposite : OppositeAtTie common score depart enter) : CloseFrames S T dir := by
  intro A B hA hB side
  let rawA := A.val
  let rawB := B.val
  have cutA₀ : RankCut (keys S.1) score rawA := rankCut_on_keys hA score sameS
  have cutB₀ : RankCut (keys T.1) score rawB := rankCut_on_keys hB score sameT
  have cutA : RankCut (insert depart common) score rawA := oldKeys ▸ cutA₀
  have cutB : RankCut (insert enter common) score rawB := newKeys ▸ cutB₀
  have stocks : (insert depart common).card = (insert enter common).card := by
    rw [Finset.card_insert_of_notMem oldOut, Finset.card_insert_of_notMem newOut]
  have halfA : 2 * rawA.card = (insert depart common).card := oldKeys ▸ A.property.2
  have halfB : 2 * rawB.card = (insert enter common).card := newKeys ▸ B.property.2
  obtain ⟨hiA, hiB, loA, loB⟩ := projected_rank_replacement score oldOut newOut cutA cutB
    (by omega) stocks smallTies opposite
  fin_cases side
  · change (projectedHalf A 0 \ projectedHalf B 0).card ≤ 1 ∧
      (projectedHalf B 0 \ projectedHalf A 0).card ≤ 1
    rw [projected_zero, projected_zero]
    exact ⟨hiA,hiB⟩
  · change (projectedHalf A 1 \ projectedHalf B 1).card ≤ 1 ∧
      (projectedHalf B 1 \ projectedHalf A 1).card ≤ 1
    rw [projected_one, projected_one]
    change (((keys S.1 \ rawA).eraseNone) \ ((keys T.1 \ rawB).eraseNone)).card ≤ 1 ∧
      (((keys T.1 \ rawB).eraseNone) \ ((keys S.1 \ rawA).eraseNone)).card ≤ 1
    rw [oldKeys, newKeys]
    exact ⟨loA,loB⟩

private def extendedX {m : ℕ} (dummy : ℝ) (item : Keys m) : ℝ :=
  item.elim dummy abscissa

private def inLower {m : ℕ} (item : Keys m) : Prop := item.elim True (fun j => j.val < m / 2)

private instance {m : ℕ} : DecidablePred (inLower (m := m)) := Classical.decPred _

private theorem x_mem {m : ℕ} {dummy : ℝ} (hd : dummy ∈ Set.Icc (0 : ℝ) 1)
    (j : Keys m) : extendedX dummy j ∈ Set.Icc (0 : ℝ) 1 := by
  cases j with
  | none => exact hd
  | some j => exact abscissa_mem j

private theorem x_injective {m : ℕ} {dummy : ℝ} (hd : ∀ j : Fin m, dummy ≠ abscissa j) :
    Function.Injective (extendedX (m := m) dummy) := by
  intro a b equal
  cases a <;> cases b
  · rfl
  · exact (hd _ equal).elim
  · exact (hd _ equal.symm).elim
  · exact congrArg some ((abscissa_strictMono m).injective equal)

private theorem score_from_x {m : ℕ} (S : Finset (Fin m)) (dummy : ℝ) (dir : Plane)
    (j : Keys m) : scoreKey (S,lowerCurve dummy) dir j =
      projection dir (if inLower j then lowerCurve (extendedX dummy j)
        else upperCurve (extendedX dummy j)) := by
  cases j with
  | none => simp [scoreKey, inLower, extendedX]
  | some j =>
    by_cases left : j.val < m / 2 <;>
      simp [scoreKey, inLower, extendedX, realPoint, left]

private theorem supplied_coordinate {m : ℕ} {S T : Finset (Fin m)} (D : ℝ)
    (dir : Plane) (hdir : dir ≠ (0,0)) (inside : D ∈ Set.Icc (0 : ℝ) 1)
    (different : ∀ j : Fin m, D ≠ abscissa j)
    (common : Finset (Keys m)) (f e : Keys m)
    (left : inLower f) (right : ¬inLower e)
    (extremes :
      ((∀ i ∈ common, inLower i → extendedX D f < extendedX D i) ∧
        (∀ i ∈ common, ¬inLower i → extendedX D i < extendedX D e)) ∨
      ((∀ i ∈ common, inLower i → extendedX D i < extendedX D f) ∧
        (∀ i ∈ common, ¬inLower i → extendedX D e < extendedX D i))) :
    (∀ level, (common.filter (fun k => scoreKey (S, lowerCurve D) dir k = level)).card ≤ 2) ∧
      OppositeAtTie common (scoreKey (T, lowerCurve D) dir) f e := by
  constructor
  · intro level
    simp only [score_from_x]
    exact curve_tie_card common (extendedX D) inLower (fun j _ => x_mem inside j)
      (x_injective different).injOn dir hdir level
  · unfold OppositeAtTie
    simp only [score_from_x]
    exact opposite_curve_extremes common (extendedX D) inLower (x_mem inside)
      (x_injective different) dir hdir f e left right extremes

theorem translation_rank_cliques {m i : ℕ} (hi : i < m / 2) (dir : Plane)
    (hdir : dir ≠ (0, 0)) :
    CloseFrames (intervalProfile m i) (intervalProfile m (i + 1)) dir ∧
      CloseFrames (complementProfile m i) (complementProfile m (i + 1)) dir := by
  classical
  let h := m / 2
  let k := m - h
  have iBound : i < h := hi
  have exitBound : i + k < m := by dsimp [h,k] at *; omega
  let f : Fin m := ⟨i, by dsimp [h] at iBound; omega⟩
  let e : Fin m := ⟨i + k,exitBound⟩
  have fl : inLower (some f : Keys m) := iBound
  have eu : ¬inLower (some e : Keys m) := by
    change ¬ i + k < h
    dsimp [h,k]
    omega
  let L := (keys (movingStock m i)).erase (some f)
  let R := (keys (otherStock m i)).erase (some e)
  have Lreal (j : Fin m) : some j ∈ L ↔ i < j.val ∧ j.val < i + k := by
    simp only [L, Finset.mem_erase, ne_eq, Option.some.injEq, some_mem_keys, movingStock,
      itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, f]
    change j.val ≠ i ∧ i ≤ j.val ∧ j.val < i + k ↔ _
    omega
  have Rreal (j : Fin m) : some j ∈ R ↔ j.val < i ∨ i + k < j.val := by
    simp only [R, Finset.mem_erase, ne_eq, Option.some.injEq, some_mem_keys, otherStock, movingStock,
      itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Fin.ext_iff, e]
    change j.val ≠ i + k ∧ ¬(i ≤ j.val ∧ j.val < i + k) ↔ _
    omega
  have Lold : keys (movingStock m i) = insert (some f) L := by
    apply (Finset.insert_erase ?_).symm
    rw [some_mem_keys]
    simp only [movingStock, itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, f]
    omega
  have Rold : keys (otherStock m i) = insert (some e) R := by
    apply (Finset.insert_erase ?_).symm
    rw [some_mem_keys]
    simp [otherStock, movingStock, itemInterval, e, k, h]
  have oldSize := stock_schedule hi.le
  have newSize := stock_schedule (Nat.succ_le_of_lt hi)
  have Lnew : keys (movingStock m (i + 1)) = insert (some e) L := by
    ext j
    cases j with
    | none =>
      simp [L, oldSize.1, newSize.1]
    | some j =>
      simp only [Finset.mem_insert, Option.some.injEq, Lreal, some_mem_keys, movingStock,
        itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, e]
      change i + 1 ≤ j.val ∧ j.val < i + 1 + k ↔ _
      omega
  have Rnew : keys (otherStock m (i + 1)) = insert (some f) R := by
    ext j
    cases j with
    | none =>
      simp [R, oldSize.2.1, newSize.2.1]
    | some j =>
      simp only [Finset.mem_insert, Option.some.injEq, Rreal, some_mem_keys, otherStock,
        movingStock, itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Fin.ext_iff, f]
      change ¬(i + 1 ≤ j.val ∧ j.val < i + 1 + k) ↔ _
      omega
  let D : ℝ := (((h : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 3)
  have denom : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have dhm : (h : ℝ) ≤ m := by exact_mod_cast (Nat.div_le_self m 2)
  have hd : D ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [D]; positivity, (div_le_iff₀ denom).2 ?_⟩
    linarith
  have Dgt {j : Fin m} (hj : j.val < h) : abscissa j < D := by
    have count : (j.val : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    exact (div_lt_div_iff_of_pos_right denom).2 (by linarith)
  have Dlt {j : Fin m} (hj : h ≤ j.val) : D < abscissa j := by
    have count : (h : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj
    exact (div_lt_div_iff_of_pos_right denom).2 (by linarith)
  have Ddiff (j : Fin m) : D ≠ abscissa j :=
    (lt_or_ge j.val h).elim (fun hj => (Dgt hj).ne.symm) (fun hj => (Dlt hj).ne)
  have originPos (j : Fin m) : 0 < abscissa j := by unfold abscissa; positivity
  have Lfirst (j : Keys m) (hj : j ∈ L) (_low : inLower j) :
      extendedX D (some f) < extendedX D j := by
    cases j with
    | none => exact Dgt iBound
    | some j => exact abscissa_strictMono m ((Lreal j).mp hj).1
  have Llast (j : Keys m) (hj : j ∈ L) (upper : ¬inLower j) :
      extendedX D j < extendedX D (some e) := by
    cases j with
    | none => exact (upper trivial).elim
    | some j => exact abscissa_strictMono m ((Lreal j).mp hj).2
  have Rfirst (j : Keys m) (hj : j ∈ R) (low : inLower j) :
      extendedX 0 j < extendedX 0 (some f) := by
    cases j with
    | none => exact originPos f
    | some j =>
      have options := (Rreal j).mp hj
      change j.val < h at low
      apply abscissa_strictMono m
      change j.val < i
      dsimp [h,k] at *
      omega
  have Rlast (j : Keys m) (hj : j ∈ R) (upper : ¬inLower j) :
      extendedX 0 (some e) < extendedX 0 j := by
    cases j with
    | none => exact (upper trivial).elim
    | some j =>
      have options := (Rreal j).mp hj
      change ¬ j.val < h at upper
      apply abscissa_strictMono m
      change i + k < j.val
      omega
  have Lop := supplied_coordinate (S := movingStock m i) (T := movingStock m i)
    D dir hdir hd Ddiff L (some f) (some e) fl eu (Or.inl ⟨Lfirst,Llast⟩)
  have Rop := supplied_coordinate (S := otherStock m i) (T := otherStock m i)
    0 dir hdir (by simp) (fun j => (originPos j).ne) R (some f) (some e) fl eu
    (Or.inr ⟨Rfirst,Rlast⟩)
  refine ⟨?_,?_⟩
  · exact close_of_replacement dir (scoreKey (movingStock m i, lowerCurve D) dir)
      (fun _ _ => rfl) (fun _ _ => rfl) L (some f) (some e) Lold Lnew
      (by simp [L]) (fun h => lt_irrefl _ ((Lreal e).mp h).2) Lop.1 Lop.2
  · exact close_of_replacement dir (scoreKey (otherStock m i, lowerCurve 0) dir)
      (fun _ _ => rfl) (fun _ _ => rfl) R (some e) (some f) Rold Rnew
      (by simp [R]) (fun h => by have := (Rreal f).mp h; dsimp [f,k,h] at *; omega)
      Rop.1 (fun a ha b hb ne same => (Rop.2 a ha b hb ne same).symm)


end FairDivision.Finite.ProjectionRanking.StockRanking
