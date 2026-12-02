import FairDivision.Finite.ProjectionRanking.Replacement

/-! A parity change adds a real endpoint and a dummy with precisely the
same projection score. The real upper and lower rows remain one-close. -/

set_option autoImplicit false

namespace FairDivision.Finite.ProjectionRanking.Addition

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.TopHalves FairDivision.Finite.ProjectionRanking.Replacement

private theorem upper_addition {m : ℕ} {C A B : Finset (Keys m)} (f : Fin m)
    (score : Keys m → ℝ) (hf : some f ∉ C) (hd : none ∉ C)
    (same : score (some f) = score none)
    (hA : RankCut C score A) (hB : RankCut (insert (some f) (insert none C)) score B)
    (size : B.card = A.card + 1)
    (ties : ∀ t, (C.filter (fun i => score i = t)).card ≤ 2)
    (notTied : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → score a = score b → score (some f) ≠ score a) :
    (A.eraseNone \ B.eraseNone).card ≤ 1 ∧ (B.eraseNone \ A.eraseNone).card ≤ 1 := by
  let common := B ∩ C
  have hcommon : RankCut C score common := by
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro i hi j hj
    obtain ⟨hiB, _⟩ := Finset.mem_inter.mp hi
    obtain ⟨hjC, hjNot⟩ := Finset.mem_sdiff.mp hj
    exact hB.2 i hiB j (Finset.mem_sdiff.mpr ⟨
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjC),
      fun hjB => hjNot (Finset.mem_inter.mpr ⟨hjB,hjC⟩)⟩)
  have outsideInc : B \ C ⊆ {some f, none} := by
    intro k hk
    obtain ⟨hB', hC'⟩ := Finset.mem_sdiff.mp hk
    have possibilities := hB.1 hB'
    simp only [Finset.mem_insert, Finset.mem_singleton] at possibilities ⊢
    tauto
  have splitB := Finset.card_sdiff_add_card_inter B C
  change (B \ C).card + common.card = B.card at splitB
  have outsideCount := (Finset.card_le_card outsideInc).trans Finset.card_le_two
  rcases rankCuts_nested_or_tie score hA hcommon ties with ab | ba | ⟨a,b,as,bs,eq⟩
  · have subset : A.eraseNone ⊆ B.eraseNone :=
      Finset.eraseNone.monotone (ab.trans Finset.inter_subset_left)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr subset, Finset.card_empty,
      Finset.card_sdiff_of_subset subset]
    have realA := Finset.card_eraseNone_of_notMem (show none ∉ A from fun h => hd (hA.1 h))
    have realB := Finset.card_eraseNone_le B
    omega
  · have countCommon := Finset.card_sdiff_add_card_eq_card ba
    have leftInc : A \ B ⊆ A \ common := Finset.sdiff_subset_sdiff_right A Finset.inter_subset_left
    have left := (card_real_sdiff_le A B).trans (Finset.card_le_card leftInc)
    have rightInc : B.eraseNone \ A.eraseNone ⊆ {f} := by
      intro j hj
      obtain ⟨hjb,hja⟩ := Finset.mem_sdiff.mp hj
      rw [Finset.mem_eraseNone] at hjb hja
      rw [Finset.mem_singleton]
      have poss := hB.1 hjb
      simp only [Finset.mem_insert, Option.some_ne_none, false_or, Option.some.injEq] at poss
      exact poss.resolve_right (fun hC => hja (ba (Finset.mem_inter.mpr ⟨hjb,hC⟩)))
    have right := Finset.card_le_card rightInc
    rw [Finset.card_singleton] at right
    exact ⟨by omega,right⟩
  · exfalso
    have eqDiff : (A \ common).card = (common \ A).card := by
      rw [as, bs, Finset.card_singleton, Finset.card_singleton]
    have equalCommon := Finset.card_sdiff_eq_card_sdiff_iff.mp eqDiff
    have oneOutside : (B \ C).card = 1 := by omega
    have aMem : a ∈ A \ common := as.symm ▸ Finset.mem_singleton_self a
    have bMem : b ∈ common \ A := bs.symm ▸ Finset.mem_singleton_self b
    have aInC : a ∈ C := hA.1 (Finset.mem_sdiff.mp aMem).1
    have bInC : b ∈ C := (Finset.mem_inter.mp (Finset.mem_sdiff.mp bMem).1).2
    have aNotB : a ∉ B := fun yes => (Finset.mem_sdiff.mp aMem).2 (Finset.mem_inter.mpr ⟨yes,aInC⟩)
    have bInB : b ∈ B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp bMem).1).1
    have abNe : a ≠ b := by
      intro equal
      subst b
      exact aNotB bInB
    have region := lt_or_gt_of_ne (notTied a aInC b bInC abNe eq)
    have fInStock : some f ∈ insert (some f) (insert none C) := Finset.mem_insert_self _ _
    have dInStock : none ∈ insert (some f : Keys m) (insert none C) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases region with below | above
    · have absent {j : Keys m} (belowJ : score j < score a) : j ∉ B := by
        intro selected
        exact belowJ.not_ge (hB.2 j selected a (Finset.mem_sdiff.mpr ⟨
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem aInC), aNotB⟩))
      have fAbsent := absent below
      have dAbsent := absent (same ▸ below)
      have empty : B \ C = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have inB := (Finset.mem_sdiff.mp hj).1
        have options := outsideInc hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at options
        rcases options with rfl | rfl
        · exact fAbsent inB
        · exact dAbsent inB
      rw [empty, Finset.card_empty] at oneOutside
      omega
    · have present {j : Keys m} (inStock : j ∈ insert (some f) (insert none C))
          (aboveJ : score a < score j) : j ∈ B := by
        by_contra absent
        have chosen := hB.2 b bInB j (Finset.mem_sdiff.mpr ⟨inStock,absent⟩)
        exact aboveJ.not_ge (chosen.trans_eq eq.symm)
      have fPresent := present fInStock above
      have dPresent := present dInStock (same ▸ above)
      have two : ({some f,none} : Finset (Keys m)) ⊆ B \ C := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨fPresent,hf⟩
        · exact Finset.mem_sdiff.mpr ⟨dPresent,hd⟩
      have count := Finset.card_le_card two
      rw [Finset.card_pair (Option.some_ne_none _), oneOutside] at count
      omega

theorem projected_rank_addition {m : ℕ} {C A B : Finset (Keys m)} (f : Fin m)
    (score : Keys m → ℝ) (hf : some f ∉ C) (hd : none ∉ C)
    (same : score (some f) = score none)
    (hA : RankCut C score A) (hB : RankCut (insert (some f) (insert none C)) score B)
    (size : B.card = A.card + 1)
    (ties : ∀ t, (C.filter (fun i => score i = t)).card ≤ 2)
    (notTied : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → score a = score b → score (some f) ≠ score a) :
    (A.eraseNone \ B.eraseNone).card ≤ 1 ∧ (B.eraseNone \ A.eraseNone).card ≤ 1 ∧
      (((C \ A).eraseNone) \ ((insert (some f) (insert none C) \ B).eraseNone)).card ≤ 1 ∧
      (((insert (some f) (insert none C) \ B).eraseNone) \ ((C \ A).eraseNone)).card ≤ 1 := by
  have high := upper_addition f score hf hd same hA hB size ties notTied
  have lowSize :
      (insert (some f) (insert none C) \ B).card = (C \ A).card + 1 := by
    have countA := Finset.card_sdiff_add_card_eq_card hA.1
    have countB := Finset.card_sdiff_add_card_eq_card hB.1
    have notIn : some f ∉ insert none C := by simpa using hf
    rw [Finset.card_insert_of_notMem notIn, Finset.card_insert_of_notMem hd] at countB
    omega
  have low := upper_addition f (fun i => -score i) hf hd (congrArg Neg.neg same)
    (rankCut_compl hA) (rankCut_compl hB) lowSize
    (fun t => by
      have eq : C.filter (fun i => -score i = t) = C.filter (fun i => score i = -t) := by
        ext i
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨hi,equal⟩ <;> exact ⟨hi, by linarith⟩
      rw [eq]
      exact ties (-t))
    (fun a ha b hb ne tie sameLevel =>
      notTied a ha b hb ne (neg_injective tie) (neg_injective sameLevel))
  exact ⟨high.1,high.2,low.1,low.2⟩


end FairDivision.Finite.ProjectionRanking.Addition
