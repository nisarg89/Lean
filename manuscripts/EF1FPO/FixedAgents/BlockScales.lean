import EF1FPO.Core.Weights

/-! Block constraints on uncontested-feasible weights and their removal by merging. -/

set_option autoImplicit false

open scoped BigOperators

namespace EF1FPO.FixedAgents

/-- Each agent's block label and positive rational coefficient are kept as separate fields
so the solver can perform arithmetic on the coefficients without carrying proofs. -/
structure BlockData (R : Type) (n k : ℕ) where
  block : Fin n → Fin k
  coeff : Fin n → R

/-- Each agent has a positive-valued good whose other valuations vanish. -/
def HasPrivateGoods (I : Instance) : Prop :=
  ∀ i : I.Agent, ∃ g : I.Good, 0 < I.v i g ∧
    ∀ j : I.Agent, j ≠ i → I.v j g = 0

/-- Every prepared good has a positive valuation in some row. -/
def PositiveColumns (I : Instance) : Prop :=
  ∀ g : I.Good, ∃ i : I.Agent, 0 < I.v i g

namespace BlockData

variable {n k : ℕ}

def members {R : Type} (P : BlockData R n k) (B : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => P.block i = B)

private theorem mem_members {R : Type} {P : BlockData R n k} {B : Fin k} {i : Fin n} :
    i ∈ P.members B ↔ P.block i = B :=
  ⟨fun hi => (Finset.mem_filter.mp hi).2,
    fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

structure Valid (P : BlockData ℚ n k) : Prop where
  coeff_pos : ∀ i, 0 < P.coeff i
  normalized : ∀ B, ∑ i ∈ P.members B, P.coeff i = 1

theorem Valid.members_nonempty {P : BlockData ℚ n k} (hP : P.Valid) (B : Fin k) :
    (P.members B).Nonempty := by
  by_contra hn
  have hempty : P.members B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  simpa [hempty] using hP.normalized B

def weights (P : BlockData ℚ n k) (s : Fin k → ℝ) : Fin n → ℝ :=
  fun i => (P.coeff i : ℝ) * s (P.block i)

def Feasible (I : Instance) (P : BlockData ℚ I.n k) (s : Fin k → ℝ) : Prop :=
  (∀ B, 0 ≤ s B) ∧ I.ForcedFeasible (P.weights s)

def IsGreatestScale (I : Instance) (P : BlockData ℚ I.n k) (q : Fin k → ℝ) : Prop :=
  IsGreatest {s | P.Feasible I s} q

def IsGreatestSlice (I : Instance) (P : BlockData ℚ I.n k) (A B : Fin k) (ρ : ℝ)
    (h : Fin k → ℝ) : Prop :=
  IsGreatest {s | P.Feasible I s ∧ s A = ρ * s B} h

def singletonBlocks (n : ℕ) : BlockData ℚ n n where
  block := id
  coeff := fun _ => 1

variable {I : Instance} {P : BlockData ℚ I.n k}

theorem singletonBlocks_valid (n : ℕ) : (singletonBlocks n).Valid := by
  constructor
  · intro i
    norm_num [singletonBlocks]
  · intro B
    have hsingle : (singletonBlocks n).members B = {B} := by
      ext i
      simp only [mem_members, singletonBlocks, id_eq, Finset.mem_singleton]
    rw [hsingle]
    simp [singletonBlocks]

theorem singletonBlocks_greatest_weights (w : I.Weights)
    (hw : (singletonBlocks I.n).IsGreatestScale I w) (hwpos : I.Positive w)
    (hcap : w ≤ I.cap) : I.IsGreatestFeasible I.cap w := by
  have hid : ∀ a : I.Weights, (singletonBlocks I.n).weights a = a := by
    intro a
    ext i
    simp [weights, singletonBlocks]
  refine ⟨⟨hwpos, hcap, ?_⟩, ?_⟩
  · have hforced := hw.1.2
    simpa only [hid] using hforced
  · intro a ha
    refine hw.2 ⟨fun i => (ha.1 i).le, ?_⟩
    simpa only [hid] using ha.2.2

theorem weights_positive (hP : P.Valid) {s : Fin k → ℝ} (hs : ∀ B, 0 < s B) :
    I.Positive (P.weights s) := by
  intro i
  exact mul_pos (by exact_mod_cast hP.coeff_pos i) (hs _)

theorem forced_spend_eq (w : I.Weights) (i : I.Agent) :
    I.bundlePrice w (I.forcedGoods w i) = w i * I.utility i (I.forcedGoods w i) := by
  change (∑ g ∈ I.forcedGoods w i, I.price w g) =
    w i * ∑ g ∈ I.forcedGoods w i, I.value i g
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  have hstrict : ∀ j, j ≠ i → I.bid w j g < I.bid w i g := by
    simpa [Instance.forcedGoods] using hg
  exact ((I.highest_bidder_iff_bid_eq_price w i g).mp (fun j => by
    by_cases h : j = i
    · simp [h]
    · exact (hstrict j h).le)).symm

theorem private_good_forced (hp : HasPrivateGoods I) {w : I.Weights}
    (i : I.Agent) (hw : 0 < w i) :
    ∃ g ∈ I.forcedGoods w i, 0 < I.v i g := by
  obtain ⟨g, hg, hprivate⟩ := hp i
  refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hg⟩
  intro j hj
  simp only [Instance.bid, Instance.value, hprivate j hj, Rat.cast_zero, mul_zero]
  exact mul_pos hw (by exact_mod_cast hg)

theorem feasible_sup (hP : P.Valid) {s t : Fin k → ℝ} (hs : P.Feasible I s)
    (ht : P.Feasible I t) : P.Feasible I (s ⊔ t) := by
  classical
  have hcoeff (i : I.Agent) : 0 ≤ (P.coeff i : ℝ) := by exact_mod_cast (hP.coeff_pos i).le
  have hw_nonneg (u : Fin k → ℝ) (hu : ∀ B, 0 ≤ u B) (i : I.Agent) :
      0 ≤ P.weights u i := mul_nonneg (hcoeff i) (hu _)
  have hw_mono {u v : Fin k → ℝ} (huv : u ≤ v) :
      P.weights u ≤ P.weights v := fun i =>
    mul_le_mul_of_nonneg_left (huv _) (hcoeff i)
  refine ⟨fun B => (hs.1 B).trans ((le_sup_left : s ≤ s ⊔ t) B), fun i => ?_⟩
  let y := s ⊔ t
  have compare {u : Fin k → ℝ} (hu : P.Feasible I u) (huy : u ≤ y)
      (hei : y (P.block i) = u (P.block i)) :
      I.bundlePrice (P.weights y) (I.forcedGoods (P.weights y) i) ≤ 1 := by
    have he : P.weights y i = P.weights u i := by dsimp [weights]; rw [hei]
    rw [forced_spend_eq, he]
    have hsub : I.forcedGoods (P.weights y) i ⊆ I.forcedGoods (P.weights u) i := by
      intro g hg
      have hstrict : ∀ j, j ≠ i → I.bid (P.weights y) j g < I.bid (P.weights y) i g := by
        simpa [Instance.forcedGoods] using hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have hb : I.bid (P.weights u) j g ≤ I.bid (P.weights y) j g :=
        mul_le_mul_of_nonneg_right (hw_mono huy j) (by exact_mod_cast I.nonneg j g)
      simpa only [Instance.bid, he] using hb.trans_lt (hstrict j hj)
    have hcost := hu.2 i
    rw [forced_spend_eq] at hcost
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => by exact_mod_cast I.nonneg i g))
      (hw_nonneg u hu.1 i)).trans hcost
  rcases le_total (s (P.block i)) (t (P.block i)) with h | h
  · exact compare ht le_sup_right (max_eq_right h)
  · exact compare hs le_sup_left (max_eq_left h)

theorem feasible_scale_down (hP : P.Valid) {s : Fin k → ℝ} (hs : P.Feasible I s)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    P.Feasible I (fun B => c * s B) := by
  classical
  let t : Fin k → ℝ := fun B => c * s B
  have hb (i : I.Agent) (g : I.Good) :
      I.bid (P.weights t) i g = c * I.bid (P.weights s) i g := by
    simp only [t, weights, Instance.bid]
    ring
  have he (i : I.Agent) : I.forcedGoods (P.weights t) i = I.forcedGoods (P.weights s) i := by
    ext g
    simp [Instance.forcedGoods, hb, mul_lt_mul_iff_of_pos_left hc]
  refine ⟨fun B => mul_nonneg hc.le (hs.1 B), fun i => ?_⟩
  change I.bundlePrice (P.weights t) (I.forcedGoods (P.weights t) i) ≤ 1
  rw [forced_spend_eq, he]
  have hw : P.weights t i = c * P.weights s i := by simp [weights, t, mul_left_comm]
  rw [hw, mul_assoc, ← forced_spend_eq]
  exact (mul_le_mul_of_nonneg_left (hs.2 i) hc.le).trans (by simpa using hc₁)

theorem feasible_positive (hP : P.Valid) :
    ∃ s, P.Feasible I s ∧ ∀ B, 0 < s B := by
  let row : I.Agent → ℝ := fun i => (P.coeff i : ℝ) * I.utility i Finset.univ
  have hrow (i : I.Agent) : 0 ≤ row i :=
    mul_nonneg (by exact_mod_cast (hP.coeff_pos i).le)
      (Finset.sum_nonneg (fun g _ => by exact_mod_cast I.nonneg i g))
  let b := 1 + ∑ i, row i
  have hsum : 0 ≤ ∑ i : I.Agent, row i :=
    Finset.sum_nonneg (fun i _ => hrow i)
  have hb : 0 < b := by
    dsimp [b]
    linarith
  refine ⟨fun _ => b⁻¹, ⟨fun _ => (inv_pos.mpr hb).le, fun i => ?_⟩, fun _ => inv_pos.mpr hb⟩
  rw [forced_spend_eq]
  have hi := Finset.single_le_sum (f := row) (fun j _ => hrow j) (Finset.mem_univ i)
  have hu : I.utility i (I.forcedGoods (P.weights (fun _ => b⁻¹)) i) ≤
      I.utility i Finset.univ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun g _ _ => by exact_mod_cast I.nonneg i g)
  have hbound : (P.coeff i : ℝ) *
      I.utility i (I.forcedGoods (P.weights (fun _ => b⁻¹)) i) ≤ b := by
    apply (mul_le_mul_of_nonneg_left hu (by exact_mod_cast (hP.coeff_pos i).le)).trans
    dsimp [b]
    linarith
  calc
    _ = b⁻¹ * ((P.coeff i : ℝ) *
        I.utility i (I.forcedGoods (P.weights (fun _ => b⁻¹)) i)) := by
          unfold weights
          ring
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hb.le)
    _ = 1 := inv_mul_cancel₀ hb.ne'

theorem greatestScale_exists (hP : P.Valid) (hp : HasPrivateGoods I) :
    ∃ q, P.IsGreatestScale I q := by
  classical
  obtain ⟨a, ha, _⟩ := P.feasible_positive (I := I) hP
  have hcoord (B : Fin k) : ∃ u : ℝ, ∀ s, P.Feasible I s → s B ≤ u := by
    obtain ⟨i, hi⟩ := hP.members_nonempty B
    have hib : P.block i = B := (Finset.mem_filter.mp hi).2
    obtain ⟨g, hg, hprivate⟩ := hp i
    let d := (P.coeff i : ℝ) * I.value i g
    have hd : 0 < d := mul_pos (by exact_mod_cast hP.coeff_pos i) (by exact_mod_cast hg)
    refine ⟨1 / d, fun s hs => ?_⟩
    by_cases hpos : 0 < s B
    · have hwi : 0 < P.weights s i := by
        dsimp [weights]
        rw [hib]
        exact mul_pos (by exact_mod_cast hP.coeff_pos i) hpos
      have hforced : g ∈ I.forcedGoods (P.weights s) i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
        simp only [Instance.bid, Instance.value, hprivate j hj, Rat.cast_zero, mul_zero]
        exact mul_pos hwi (by exact_mod_cast hg)
      have hsum : I.value i g ≤ I.utility i (I.forcedGoods (P.weights s) i) :=
        Finset.single_le_sum (fun f _ => by exact_mod_cast I.nonneg i f) hforced
      have hcost := hs.2 i
      rw [forced_spend_eq] at hcost
      apply (le_div_iff₀ hd).mpr
      calc
        s B * d = P.weights s i * I.value i g := by
          simp only [d, weights, hib]
          ring
        _ ≤ 1 := (mul_le_mul_of_nonneg_left hsum hwi.le).trans hcost
    · exact (le_of_not_gt hpos).trans (div_nonneg zero_le_one hd.le)
  choose u hu using hcoord
  have hcontinuous : Continuous P.weights :=
    continuous_pi (fun i => continuous_const.mul (continuous_apply (P.block i)))
  have hclosed : IsClosed {s | P.Feasible I s} := by
    have heq : {s | P.Feasible I s} =
        {s : Fin k → ℝ | ∀ B, 0 ≤ s B} ∩
          P.weights ⁻¹' {w | (∀ i, 0 ≤ w i) ∧ I.ForcedFeasible w} := by
      ext s
      constructor
      · intro hs
        exact ⟨hs.1, fun i => mul_nonneg (by exact_mod_cast (hP.coeff_pos i).le) (hs.1 _), hs.2⟩
      · rintro ⟨hnn, _, hforced⟩
        exact ⟨hnn, hforced⟩
    have hnonneg : IsClosed {s : Fin k → ℝ | ∀ B, 0 ≤ s B} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun B => isClosed_le continuous_const (continuous_apply B))
    rw [heq]
    exact hnonneg.inter (I.isClosed_nonneg_forcedFeasible.preimage hcontinuous)
  have heq : {s | P.Feasible I s} = Set.Icc (fun _ => 0) u ∩ {s | P.Feasible I s} := by
    ext s
    exact ⟨fun hs => ⟨⟨hs.1, fun B => hu B s hs⟩, hs⟩, fun hs => hs.2⟩
  have hcompact : IsCompact {s | P.Feasible I s} := by
    rw [heq]
    exact isCompact_Icc.inter_right hclosed
  let total (s : Fin k → ℝ) := ∑ B, s B
  have htotal : Continuous total := continuous_finsetSum _ (fun B _ => continuous_apply B)
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn ⟨a, ha⟩ htotal.continuousOn
  refine ⟨q, hq, fun s hs => ?_⟩
  by_contra hsq
  have hsup := P.feasible_sup hP hq hs
  have hqmax : q ≤ q ⊔ s := le_sup_left
  have hstrict : ∃ B, q B < (q ⊔ s) B := by
    by_contra! hc
    have := le_antisymm hqmax (show q ⊔ s ≤ q from hc)
    exact hsq (le_sup_right.trans this.ge)
  obtain ⟨B, hB⟩ := hstrict
  have hlt : total q < total (q ⊔ s) :=
    Finset.sum_lt_sum (fun D _ => hqmax D) ⟨B, Finset.mem_univ _, hB⟩
  exact (not_le_of_gt hlt) (isMaxOn_iff.mp hmax _ hsup)

theorem greatestScale_positive (hP : P.Valid) {q : Fin k → ℝ}
    (hq : P.IsGreatestScale I q) : ∀ B, 0 < q B := by
  obtain ⟨s, hs, hpos⟩ := P.feasible_positive (I := I) hP
  exact fun B => (hpos B).trans_le ((hq.2 hs) B)

/-- Delete the label B, shifting each larger label down by one. -/
def eraseBlock (B C : Fin (k + 2)) (h : C ≠ B) : Fin (k + 1) :=
  if hlt : C < B then C.castPred (Fin.ne_of_lt (hlt.trans_le (Fin.le_last B)))
  else C.pred (Fin.ne_zero_of_lt (lt_of_le_of_ne (le_of_not_gt hlt) h.symm))

def mergeBlock (A B : Fin (k + 2)) (hAB : A ≠ B) (C : Fin (k + 2)) : Fin (k + 1) :=
  if h : C = B then eraseBlock B A hAB else eraseBlock B C h

def mergeFactor {R : Type} [Field R] (A B : Fin (k + 2)) (ρ : R) (C : Fin (k + 2)) : R :=
  if C = A then ρ / (1 + ρ) else if C = B then 1 / (1 + ρ) else 1

def merge {R : Type} [Field R] (P : BlockData R n (k + 2)) (A B : Fin (k + 2))
    (hAB : A ≠ B) (ρ : R) : BlockData R n (k + 1) where
  block i := mergeBlock A B hAB (P.block i)
  coeff i := mergeFactor A B ρ (P.block i) * P.coeff i

def expand {R : Type} [Field R] (A B : Fin (k + 2)) (hAB : A ≠ B) (ρ : R)
    (t : Fin (k + 1) → R) : Fin (k + 2) → R :=
  fun C => mergeFactor A B ρ C * t (mergeBlock A B hAB C)

private theorem succAbove_eraseBlock (B C : Fin (k + 2)) (h : C ≠ B) :
    B.succAbove (eraseBlock B C h) = C := by
  by_cases hlt : C < B
  · simpa only [eraseBlock, dite_eq_left hlt] using Fin.succAbove_castPred_of_lt B C hlt
  · have hgt : B < C := lt_of_le_of_ne (le_of_not_gt hlt) h.symm
    simpa only [eraseBlock, dite_eq_right hlt] using Fin.succAbove_pred_of_lt B C hgt

private theorem eraseBlock_succAbove (B : Fin (k + 2)) (D : Fin (k + 1)) :
    eraseBlock B (B.succAbove D) (Fin.succAbove_ne B D) = D :=
  Fin.succAbove_right_injective (succAbove_eraseBlock B _ _)

private theorem mergeBlock_spec (A B : Fin (k + 2)) (hAB : A ≠ B)
    (C : Fin (k + 2)) : B.succAbove (mergeBlock A B hAB C) = if C = B then A else C := by
  by_cases h : C = B
  · simp only [mergeBlock, dite_eq_left h, ite_eq_left h, succAbove_eraseBlock]
  · simp only [mergeBlock, dite_eq_right h, ite_eq_right h, succAbove_eraseBlock]

private theorem mergeBlock_B (A B : Fin (k + 2)) (hAB : A ≠ B) :
    mergeBlock A B hAB B = mergeBlock A B hAB A := by
  simp [mergeBlock, hAB]

private theorem mergeBlock_succAbove (A B : Fin (k + 2)) (hAB : A ≠ B) (D : Fin (k + 1)) :
    mergeBlock A B hAB (B.succAbove D) = D := by
  simp [mergeBlock, eraseBlock_succAbove]

private theorem mergeFactor_pos {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Fin (k + 2)) {ρ : R} (hρ : 0 < ρ) (C : Fin (k + 2)) : 0 < mergeFactor A B ρ C := by
  have hdenom : 0 < 1 + ρ := add_pos zero_lt_one hρ
  unfold mergeFactor
  split_ifs
  · exact div_pos hρ hdenom
  · exact div_pos zero_lt_one hdenom
  · exact zero_lt_one

theorem cast_expand (A B : Fin (k + 2)) (hAB : A ≠ B) (ρ : ℚ) (t : Fin (k + 1) → ℚ) :
    (fun C => ((expand (R := ℚ) A B hAB ρ t C : ℚ) : ℝ)) =
      expand A B hAB (ρ : ℝ) (fun C => (t C : ℝ)) := by
  funext C
  simp only [expand, Rat.cast_mul, mergeFactor]
  split_ifs <;> norm_cast

theorem merge_valid {Q : BlockData ℚ n (k + 2)} (hQ : Q.Valid)
    (A B : Fin (k + 2)) (hAB : A ≠ B) {ρ : ℚ} (hρ : 0 < ρ) :
    (Q.merge A B hAB ρ).Valid := by
  refine ⟨fun i => mul_pos (mergeFactor_pos A B hρ _) (hQ.coeff_pos i), fun D => ?_⟩
  let E := mergeBlock A B hAB A
  have hEA : B.succAbove E = A := by simp [E, mergeBlock_spec, hAB]
  have hsum (C : Fin (k + 2)) :
      ∑ i ∈ Q.members C, (Q.merge A B hAB ρ).coeff i = mergeFactor A B ρ C := by
    calc
      _ = ∑ i ∈ Q.members C, mergeFactor A B ρ C * Q.coeff i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hc := (Finset.mem_filter.mp hi).2
        simp [merge, hc]
      _ = mergeFactor A B ρ C := by rw [← Finset.mul_sum, hQ.normalized C, mul_one]
  by_cases hDE : D = E
  · subst D
    have hm : (Q.merge A B hAB ρ).members E = Q.members A ∪ Q.members B := by
      ext i
      simp only [mem_members, Finset.mem_union]
      change mergeBlock A B hAB (Q.block i) = E ↔ Q.block i = A ∨ Q.block i = B
      rw [← Fin.succAbove_right_inj (p := B), mergeBlock_spec, hEA]
      by_cases hi : Q.block i = B
      · simp [hi]
      · simp [hi]
    have hd : Disjoint (Q.members A) (Q.members B) := Finset.disjoint_left.mpr (by
      intro i ha hb
      exact hAB (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2))
    rw [hm, Finset.sum_union hd, hsum A, hsum B]
    have hA : mergeFactor A B ρ A = ρ / (1 + ρ) := by simp [mergeFactor]
    have hB : mergeFactor A B ρ B = 1 / (1 + ρ) := by simp [mergeFactor, hAB.symm]
    rw [hA, hB]
    have hdenom : 1 + ρ ≠ 0 := (add_pos zero_lt_one hρ).ne'
    rw [← add_div, add_comm ρ 1, div_self hdenom]
  · let C := B.succAbove D
    have hCB : C ≠ B := Fin.succAbove_ne _ _
    have hCA : C ≠ A := fun h => hDE (Fin.succAbove_right_injective (h.trans hEA.symm))
    have hm : (Q.merge A B hAB ρ).members D = Q.members C := by
      ext i
      simp only [mem_members]
      change mergeBlock A B hAB (Q.block i) = D ↔ Q.block i = C
      rw [← Fin.succAbove_right_inj (p := B), mergeBlock_spec]
      change (if Q.block i = B then A else Q.block i) = C ↔ Q.block i = C
      by_cases hi : Q.block i = B
      · simp [hi, hCB.symm, hCA.symm]
      · simp [hi]
    rw [hm, hsum C]
    simp [mergeFactor, hCA, hCB]

theorem merge_weights {Q : BlockData ℚ n (k + 2)} (A B : Fin (k + 2)) (hAB : A ≠ B)
    (ρ : ℚ) (t : Fin (k + 1) → ℝ) :
    (Q.merge A B hAB ρ).weights t = Q.weights (expand A B hAB (ρ : ℝ) t) := by
  funext i
  simp only [weights, merge, expand, Rat.cast_mul]
  have hf : (↑(mergeFactor A B ρ (Q.block i)) : ℝ) =
      mergeFactor A B (ρ : ℝ) (Q.block i) := by
    simp only [mergeFactor]
    split_ifs <;> norm_cast
  rw [hf]
  ring

theorem expand_greatest_slice {Q : BlockData ℚ I.n (k + 2)} (A B : Fin (k + 2))
    (hAB : A ≠ B) {ρ : ℚ} (hρ : 0 < ρ) {t : Fin (k + 1) → ℝ}
    (ht : (Q.merge A B hAB ρ).IsGreatestScale I t) :
    Q.IsGreatestSlice I A B (ρ : ℝ) (expand A B hAB (ρ : ℝ) t) := by
  let c : ℝ := (ρ : ℝ)
  have hc : 0 < c := by
    change 0 < (ρ : ℝ)
    exact_mod_cast hρ
  have hdenom : 1 + c ≠ 0 := (add_pos zero_lt_one hc).ne'
  let E := mergeBlock A B hAB A
  have hEA : B.succAbove E = A := by simp [E, mergeBlock_spec, hAB]
  have hnon (C : Fin (k + 2)) : 0 ≤ mergeFactor A B c C :=
    (mergeFactor_pos A B hc C).le
  refine ⟨⟨⟨fun C => mul_nonneg (hnon C) (ht.1.1 _), ?_⟩, ?_⟩, ?_⟩
  · rw [← merge_weights]
    exact ht.1.2
  · change expand A B hAB c t A = c * expand A B hAB c t B
    simp [expand, mergeFactor, hAB.symm, mergeBlock_B, div_eq_mul_inv, mul_assoc]
  · intro s hs
    change Q.Feasible I s ∧ s A = c * s B at hs
    let z : Fin (k + 1) → ℝ := fun D =>
      if D = E then s A + s B else s (B.succAbove D)
    have hnonz (D : Fin (k + 1)) : 0 ≤ z D := by
      by_cases h : D = E
      · simpa [z, h] using add_nonneg (hs.1.1 A) (hs.1.1 B)
      · simpa [z, h] using hs.1.1 (B.succAbove D)
    have hexp : expand A B hAB c z = s := by
      funext C
      by_cases hCA : C = A
      · subst C
        simp [expand, mergeFactor, z, E, hs.2]
        field_simp [hdenom] <;> ring
      · by_cases hCB : C = B
        · subst C
          simp [expand, mergeFactor, hAB.symm, mergeBlock_B, z, E, hs.2]
          field_simp [hdenom] <;> ring
        · have hCE : mergeBlock A B hAB C ≠ E := by
            intro he
            exact hCA (by
              have hh := congrArg B.succAbove he
              simpa [mergeBlock_spec, hCB, hEA] using hh)
          simp [expand, mergeFactor, hCA, hCB, z, hCE, mergeBlock_spec]
    have hz : (Q.merge A B hAB ρ).Feasible I z := by
      refine ⟨hnonz, ?_⟩
      rw [merge_weights, hexp]
      exact hs.1.2
    rw [← hexp]
    exact fun C => mul_le_mul_of_nonneg_left ((ht.2 hz) _) (hnon C)

end BlockData

end EF1FPO.FixedAgents
