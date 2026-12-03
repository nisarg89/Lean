import EF1FPO.FixedAgents.SideTest

/-! Readout of uncontested goods and scales from the completed block comparisons. -/

set_option autoImplicit false

open scoped BigOperators

namespace EF1FPO.FixedAgents.BlockData

variable {k : ℕ} (I : Instance) (P : BlockData ℚ I.n k)

def unitBid (i : I.Agent) (g : I.Good) : ℚ := P.coeff i * I.v i g

def blockValue (B : Fin k) (g : I.Good) : ℚ :=
  Finset.univ.sup' ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩
    (fun i => if P.block i = B then P.unitBid I i g else 0)

def Separated (q : Fin k → ℝ) : Prop :=
  ∀ (A B : Fin k), A ≠ B → ∀ g : I.Good,
    0 < P.blockValue I A g → 0 < P.blockValue I B g →
      q A / q B ≠ (P.blockValue I B g / P.blockValue I A g : ℚ)

noncomputable def decodedGoods (before : Fin k → Fin k → I.Good → Prop) (i : I.Agent) :
    Finset I.Good := by
  classical
  exact Finset.univ.filter fun g =>
    (∀ D, D ≠ P.block i → before D (P.block i) g) ∧
      ∀ j, j ≠ i → P.block j = P.block i → P.unitBid I j g < P.unitBid I i g

/-- Row contribution to the recovered scale, using the recovered uncontested goods. -/
def rowContribution (goods : I.Agent → Finset I.Good) (i : I.Agent) : ℚ :=
  P.coeff i * ∑ g ∈ goods i, I.v i g

def recover (goods : I.Agent → Finset I.Good) (B : Fin k) : ℚ :=
  (Finset.univ.sup' ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩
    (fun i => if P.block i = B then P.rowContribution I goods i else 0))⁻¹

private theorem bid_eq_scaled (s : Fin k → ℝ) (i : I.Agent) (g : I.Good) :
    I.bid (P.weights s) i g = s (P.block i) * (P.unitBid I i g : ℝ) := by
  simp only [Instance.bid, weights, unitBid, Rat.cast_mul]
  ring

private theorem unitBid_nonneg (hP : P.Valid) (i : I.Agent) (g : I.Good) :
    0 ≤ P.unitBid I i g := mul_nonneg (hP.coeff_pos i).le (I.nonneg i g)

private theorem unitBid_le_blockValue (i : I.Agent) (g : I.Good) :
    P.unitBid I i g ≤ P.blockValue I (P.block i) g := by
  unfold blockValue
  have h := Finset.le_sup' (s := (Finset.univ : Finset I.Agent))
    (fun j => if P.block j = P.block i then P.unitBid I j g else 0) (Finset.mem_univ i)
  simpa using h

private theorem blockValue_eq_unitBid (hP : P.Valid) (i : I.Agent) (g : I.Good)
    (hi : ∀ j, P.block j = P.block i → P.unitBid I j g ≤ P.unitBid I i g) :
    P.blockValue I (P.block i) g = P.unitBid I i g := by
  apply le_antisymm _ (unitBid_le_blockValue I P i g)
  apply Finset.sup'_le
  intro j _
  by_cases hj : P.block j = P.block i
  · simpa only [ite_eq_left hj] using hi j hj
  · simpa only [ite_eq_right hj] using unitBid_nonneg I P hP i g

private theorem blockValue_attained (hP : P.Valid) (B : Fin k) (g : I.Good) :
    ∃ i : I.Agent, P.block i = B ∧ P.blockValue I B g = P.unitBid I i g := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset I.Agent)) ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩
    (fun i => if P.block i = B then P.unitBid I i g else 0)
  change P.blockValue I B g = _ at hj
  by_cases hjB : P.block j = B
  · exact ⟨j, hjB, by simpa only [ite_eq_left hjB] using hj⟩
  · obtain ⟨i, hi⟩ := hP.members_nonempty B
    have hiB : P.block i = B := (Finset.mem_filter.mp hi).2
    have hzero : P.blockValue I B g = 0 := by simpa only [ite_eq_right hjB] using hj
    have hle := unitBid_le_blockValue I P i g
    rw [hiB, hzero] at hle
    exact ⟨i, hiB, hzero.trans (le_antisymm hle (unitBid_nonneg I P hP i g)).symm⟩

private theorem highest_blockValue (hP : P.Valid) {q : Fin k → ℝ} (hq : ∀ B, 0 < q B)
    {i : I.Agent} {g : I.Good} (hi : I.IsHighestBidder (P.weights q) i g) :
    P.blockValue I (P.block i) g = P.unitBid I i g := by
  apply blockValue_eq_unitBid I P hP i g
  intro j hj
  have h := hi j
  rw [bid_eq_scaled, bid_eq_scaled, hj] at h
  exact_mod_cast ((mul_le_mul_iff_of_pos_left (hq _)).mp h)

private theorem forced_iff_strict {w : I.Weights} {i : I.Agent} {g : I.Good} :
    g ∈ I.forcedGoods w i ↔ ∀ j, j ≠ i → I.bid w j g < I.bid w i g := by
  classical
  simp [Instance.forcedGoods]

private theorem restricted_iff {q : Fin k → ℝ} {T : Finset (Fin k)} {i : I.Agent} {g : I.Good} :
    g ∈ P.restrictedGoods I q T i ↔
      I.IsHighestBidder (P.weights q) i g ∧
        ∀ j, j ≠ i → P.block j ∈ T → I.bid (P.weights q) j g < I.bid (P.weights q) i g := by
  classical
  simp [restrictedGoods]

/-- Strict block comparisons, together with the unit bids, determine all forced goods. -/
theorem decodedGoods_eq (hP : P.Valid) {q : Fin k → ℝ} (hqpos : ∀ B, 0 < q B)
    (hcol : PositiveColumns I) {before : Fin k → Fin k → I.Good → Prop}
    (hbefore : ∀ A B, A ≠ B → ∀ g,
      before A B g ↔ q A * (P.blockValue I A g : ℝ) <
        q B * (P.blockValue I B g : ℝ)) (hsep : P.Separated I q) (i : I.Agent) :
    P.decodedGoods I before i = I.forcedGoods (P.weights q) i := by
  classical
  ext g
  rw [forced_iff_strict]
  simp only [decodedGoods, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hbefore', hlocal⟩ j hj
    rw [bid_eq_scaled, bid_eq_scaled]
    by_cases hblock : P.block j = P.block i
    · rw [hblock]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hlocal j hj hblock) (hqpos _)
    · have hmax : P.blockValue I (P.block i) g = P.unitBid I i g := by
        apply blockValue_eq_unitBid I P hP
        intro j' hj'
        by_cases he : j' = i
        · simp [he]
        · exact (hlocal j' he hj').le
      have hcross := (hbefore _ _ hblock g).mp (hbefore' _ hblock)
      rw [hmax] at hcross
      exact (mul_le_mul_of_nonneg_left
        (by exact_mod_cast unitBid_le_blockValue I P j g) (hqpos _).le).trans_lt hcross
  · intro hforced
    have hhighest : I.IsHighestBidder (P.weights q) i g := fun j => by
      by_cases hj : j = i
      · simp [hj]
      · exact (hforced j hj).le
    have hown := highest_blockValue I P hP hqpos hhighest
    refine ⟨fun B hB => ?_, fun j hj hsame => ?_⟩
    · obtain ⟨j, hj, hmax⟩ := blockValue_attained I P hP B g
      have hstrict := hforced j (fun h => hB (hj.symm.trans (congrArg P.block h)))
      rw [bid_eq_scaled, bid_eq_scaled, hj, ← hmax, ← hown] at hstrict
      exact (hbefore B _ hB g).mpr hstrict
    · have hstrict := hforced j hj
      rw [bid_eq_scaled, bid_eq_scaled, hsame] at hstrict
      exact_mod_cast ((mul_lt_mul_iff_of_pos_left (hqpos _)).mp hstrict)

private theorem restricted_single_eq_forced (hP : P.Valid) (hcol : PositiveColumns I)
    {q : Fin k → ℝ} (hqpos : ∀ B, 0 < q B) (hsep : P.Separated I q) (i : I.Agent) :
    P.restrictedGoods I q {P.block i} i = I.forcedGoods (P.weights q) i := by
  classical
  ext g
  rw [restricted_iff, forced_iff_strict]
  constructor
  · rintro ⟨hi, hs⟩ j hj
    by_cases hb : P.block j = P.block i
    · exact hs j hj (Finset.mem_singleton.mpr hb)
    · have hpos : 0 < I.bid (P.weights q) i g := by
        obtain ⟨r, hr⟩ := hcol g
        exact (mul_pos (weights_positive (I := I) hP hqpos r) (by exact_mod_cast hr)).trans_le (hi r)
      by_contra! hge
      have heq : I.bid (P.weights q) j g = I.bid (P.weights q) i g :=
        le_antisymm (hi j) hge
      have hjhighest : I.IsHighestBidder (P.weights q) j g := fun r => heq.symm ▸ hi r
      have hiV := highest_blockValue I P hP hqpos hi
      have hjV := highest_blockValue I P hP hqpos hjhighest
      have hiEq : q (P.block i) * (P.blockValue I (P.block i) g : ℝ) =
          I.bid (P.weights q) i g := by rw [hiV, bid_eq_scaled]
      have hjEq : q (P.block j) * (P.blockValue I (P.block j) g : ℝ) =
          I.bid (P.weights q) j g := by rw [hjV, bid_eq_scaled]
      have hiPosR : 0 < (P.blockValue I (P.block i) g : ℝ) :=
        pos_of_mul_pos_right (hiEq.symm ▸ hpos) (hqpos _).le
      have hjPosR : 0 < (P.blockValue I (P.block j) g : ℝ) :=
        pos_of_mul_pos_right (hjEq.symm ▸ heq.symm ▸ hpos) (hqpos _).le
      apply hsep (P.block i) (P.block j) (Ne.symm hb) g (by exact_mod_cast hiPosR) (by exact_mod_cast hjPosR)
      rw [Rat.cast_div]
      exact (div_eq_div_iff (hqpos _).ne' hiPosR.ne').mpr (hiEq.trans (heq.symm.trans (hjEq.symm.trans (mul_comm _ _))))
  · intro hf
    refine ⟨fun j => ?_, fun j hj _ => hf j hj⟩
    by_cases hj : j = i
    · simp [hj]
    · exact (hf j hj).le

private theorem forced_same_of_one_block (Q : BlockData ℚ I.n 1) (q : Fin 1 → ℝ)
    (hqpos : ∀ B, 0 < q B) (i : I.Agent) :
    I.forcedGoods (Q.weights q) i = I.forcedGoods (Q.weights (fun _ => 1)) i := by
  ext g
  rw [forced_iff_strict, forced_iff_strict]
  have huniform (j : I.Agent) : q (Q.block j) = q (Q.block i) :=
    congrArg q (Subsingleton.elim _ _)
  simp only [bid_eq_scaled, huniform, one_mul, mul_lt_mul_iff_of_pos_left (hqpos (Q.block i))]

/-- The unconstrained greatest scale in each block has a tight spending bound
once pairwise searches have excluded all ties at positive bid levels. -/
theorem recover_greatest (hP : P.Valid) (hp : HasPrivateGoods I) (hcol : PositiveColumns I)
    {q : Fin k → ℝ} (hq : P.IsGreatestScale I q) (hsep : P.Separated I q)
    {goods : I.Agent → Finset I.Good}
    (hgoods : ∀ i, goods i = I.forcedGoods (P.weights q) i) (B : Fin k) :
    (P.recover I goods B : ℝ) = q B := by
  classical
  have hpos := greatestScale_positive hP hq
  have hnot : ¬ P.Raisable I q {B} := by
    rintro ⟨δ, hd, hr⟩
    have hle := (hq.2 (hr (δ / 2) (half_pos hd) (half_lt_self hd))) B
    simp [raise] at hle
    nlinarith [mul_pos (half_pos hd) (hpos B)]
  have hrowNot := mt (raisable_iff I P hP hcol hq.1 hpos {B}).mpr hnot
  push_neg at hrowNot
  obtain ⟨i, hi, hSpendLarge⟩ := hrowNot
  have hiB : P.block i = B := Finset.mem_singleton.mp hi
  have hspend_compat :
      P.restrictedSpend I q {B} i = I.bundlePrice (P.weights q) (I.forcedGoods (P.weights q) i) := by
    rw [restrictedSpend, ← hiB, restricted_single_eq_forced I P hP hcol hpos hsep i, forced_spend_eq]
    change (∑ g ∈ I.forcedGoods (P.weights q) i, P.weights q i * I.value i g) =
      P.weights q i * ∑ g ∈ I.forcedGoods (P.weights q) i, I.value i g
    rw [Finset.mul_sum]
  rw [hspend_compat] at hSpendLarge
  have hSpendingEq : I.bundlePrice (P.weights q) (I.forcedGoods (P.weights q) i) = 1 :=
    le_antisymm (hq.1.2 i) hSpendLarge
  let contribution (j : I.Agent) : ℚ := if P.block j = B then P.rowContribution I goods j else 0
  let hn : (Finset.univ : Finset I.Agent).Nonempty := ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩
  let c := Finset.univ.sup' hn contribution
  have hrowEq (j : I.Agent) (hj : P.block j = B) :
      I.bundlePrice (P.weights q) (I.forcedGoods (P.weights q) j) =
        q B * (contribution j : ℝ) := by
    rw [forced_spend_eq]
    simp only [contribution, ite_eq_left hj, rowContribution, Rat.cast_mul, Rat.cast_sum]
    rw [← hgoods j]
    change (P.coeff j : ℝ) * q (P.block j) * (∑ g ∈ goods j, I.value j g) =
      q B * ((P.coeff j : ℝ) * ∑ g ∈ goods j, I.value j g)
    rw [hj]
    ring
  have hiLe : contribution i ≤ c := Finset.le_sup' contribution (Finset.mem_univ i)
  have hCpos : 0 < c := by
    obtain ⟨g, hg, hgv⟩ := private_good_forced hp i (weights_positive (I := I) hP hpos i)
    have hgm : g ∈ goods i := by rw [hgoods i]; exact hg
    have hsum : I.v i g ≤ ∑ f ∈ goods i, I.v i f :=
      Finset.single_le_sum (fun f _ => I.nonneg i f) hgm
    have h : 0 < contribution i := by
      simp only [contribution, ite_eq_left hiB, rowContribution]
      exact mul_pos (hP.coeff_pos i) (hgv.trans_le hsum)
    exact h.trans_le hiLe
  have hmul : q B * (c : ℝ) = 1 := by
    apply le_antisymm
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hn contribution
      change c = contribution j at hj
      rw [hj]
      by_cases hBj : P.block j = B
      · rw [← hrowEq j hBj]
        exact hq.1.2 j
      · simp [contribution, hBj]
    · rw [← hSpendingEq, hrowEq i hiB]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hiLe) (hpos B).le
  change (((c⁻¹ : ℚ) : ℝ)) = q B
  rw [Rat.cast_inv, ← one_div]
  have hcn : (c : ℝ) ≠ 0 := (by exact_mod_cast hCpos : (0 : ℝ) < (c : ℝ)).ne'
  exact ((eq_div_iff hcn).mpr hmul).symm

/-- With one block, evaluating uncontested bundles at unit scale suffices. -/
theorem recover_one_block (Q : BlockData ℚ I.n 1) (hQ : Q.Valid)
    (hp : HasPrivateGoods I) (hcol : PositiveColumns I)
    {goods : I.Agent → Finset I.Good}
    (hgoods : ∀ i, goods i = I.forcedGoods (Q.weights (fun _ => 1)) i) :
    Q.IsGreatestScale I (fun B => (Q.recover I goods B : ℝ)) := by
  obtain ⟨q, hq⟩ := greatestScale_exists hQ hp
  have hpos := greatestScale_positive hQ hq
  have hsep : Q.Separated I q := fun A B hAB _ _ _ => (hAB (Subsingleton.elim A B)).elim
  have hgoods' (i : I.Agent) : goods i = I.forcedGoods (Q.weights q) i :=
    (hgoods i).trans (forced_same_of_one_block I Q q hpos i).symm
  have hEq : (fun B => (Q.recover I goods B : ℝ)) = q :=
    funext (recover_greatest I Q hQ hp hcol hq hsep hgoods')
  rw [hEq]
  exact hq

end EF1FPO.FixedAgents.BlockData
