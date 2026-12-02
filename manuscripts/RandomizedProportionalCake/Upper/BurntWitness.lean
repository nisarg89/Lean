import RandomizedProportionalCake.Upper.TrialTest
import RandomizedProportionalCake.Upper.Thresholds

/-!
# Deterministic burnt witness from retained suggestions

The mass table is used only in the comparison proof. Every utilized entry
must be an authenticated, capped candidate in the observed-only test. Zero
cost is a valid measured coefficient and does not require division by cost.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.BurntWitness

open FairDivision.Cake

open Rounding TrialTest
open Parameters (RoundParameters)
open Thresholds (MassTable)
open scoped BigOperators

abbrev Lists (k b : ℕ) := Fin b → Finset (Fin k)

def burntWork {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (j : Fin b) : ℝ :=
  1/(8*(k : ℝ)*(M.mean j+p.s k))

def listCap {k b : ℕ} (p : RoundParameters) (a : ℝ) (listed : Lists k b) (j : Fin b) : ℝ :=
  a*(listed j).card/(2*p.γ)

def burntCap {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (a : ℝ)
    (listed : Lists k b) (j : Fin b) : ℝ := max (listCap p a listed j) (2*M.mean j)

def integerCaps {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (a : ℝ)
    (listed : Lists k b) : Caps b := fun j => ⌈(k : ℝ)*burntCap p M a listed j⌉₊

def shiftGain {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (d : Fin b → ℝ) (i : Fin k) (j : Fin b) : ℝ :=
  (k : ℝ) * ((d j - M.mass i j) * burntWork p M j)

def leftoverWork {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (ret : Lists k b) (j : Fin b) : ℝ := p.γ - ∑ _i ∈ ret j, burntWork p M j

def listWork {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (listed ret : Lists k b) (j : Fin b) : ℝ := leftoverWork p M ret j / (listed j).card

def comparisonWork {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (listed ret : Lists k b) (j : Fin b) (i : Fin k) : ℝ :=
  (if i ∈ listed j then listWork p M listed ret j else 0) +
  (if i ∈ ret j then burntWork p M j else 0)

/-- The measured-data projection of the comparator's list, eligibility, and
retained-gain hypotheses. The quantile rank itself is not used here. -/
structure Conditions {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (a : ℝ)
    (o : Observed k b) (listed ret : Lists k b) (θ d ref : Fin b → ℝ) : Prop where
  list_nonempty : ∀ j, (listed j).Nonempty
  list_read : ∀ j i, i ∈ listed j → o.read i = some (j,M.mass i j)
  ret_read : ∀ j i, i ∈ ret j → o.read i = some (j,M.mass i j)
  disjoint : ∀ j, Disjoint (listed j) (ret j)
  threshold_le_mean : ∀ j, θ j ≤ 2*M.mean j
  baseline : ∀ j, max (ref j) (θ j) ≤ d j ∧
    ∀ i ∈ listed j, M.mass i j ≤ min (listCap p a listed j) (d j)
  eligible : ∀ j i, i ∈ ret j → M.mass i j < θ j
  retained_work : ∀ j, (∑ _i ∈ ret j, burntWork p M j) ≤ p.γ/2
  retained_gain : (k : ℝ)*p.γ*((∑ j, d j)-1) ≤ ∑ j, ∑ i ∈ ret j, shiftGain p M d i j

private theorem mean_nonneg {k b : ℕ} (M : MassTable k b) (j : Fin b) : 0 ≤ M.mean j :=
  div_nonneg (Finset.sum_nonneg fun i _ => M.nonneg i j) (by positivity)

private theorem s_pos {k : ℕ} {p : RoundParameters} (hp : p.Valid) (hk : 0 < k) : 0 < p.s k :=
  div_pos (Parameters.ell_pos hp) (by exact_mod_cast hk)

private theorem work_pos {k b : ℕ} {p : RoundParameters} (hp : p.Valid) (hk : 0 < k)
    (M : MassTable k b) (j : Fin b) : 0 < burntWork p M j := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm := mean_nonneg M j
  have hs := s_pos hp hk
  unfold burntWork
  positivity

private theorem cap_le_integer {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (a : ℝ) (listed : Lists k b) (hk : 0 < k) (j : Fin b) :
    burntCap p M a listed j ≤ (integerCaps p M a listed j : ℝ) / k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  apply (le_div_iff₀ hkR).2
  simpa only [integerCaps, mul_comm] using Nat.le_ceil ((k : ℝ)*burntCap p M a listed j)

private theorem card_pos_real {k : ℕ} {L : Finset (Fin k)} (hne : L.Nonempty) :
    0 < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne

private theorem sum_mask_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ) : (∑ i, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

private theorem mul_mask (P : Prop) [Decidable P] (e x : ℝ) :
    e * (if P then x else 0) = if P then e*x else 0 := by
  by_cases h : P <;> simp [h]

private theorem member_and_cellCoeff {k b : ℕ} {o : Observed k b} {R : Caps b}
    {i : Fin k} {j : Fin b} {v : ℝ} (hr : o.read i = some (j,v))
    (hc : v ≤ (R j : ℝ)/k) :
    i ∈ members (burntCandidates o R) j ∧ cellCoeff (burntCandidates o R) j i = v := by
  have he := (burnt_candidate_iff o R i j v).mpr ⟨hr,hc⟩
  have hm : i ∈ members (burntCandidates o R) j := by simp [group, he]
  exact ⟨hm, by simp only [cellCoeff, ite_eq_left hm, coeff, he, Option.map_some, Option.getD_some]⟩

/-- A recorded zero is a real candidate, not a noncandidate filler slot. -/
theorem measured_zero_candidate {k b : ℕ} {o : Observed k b} {R : Caps b}
    {i : Fin k} {j : Fin b} (hr : o.read i = some (j,0)) :
    i ∈ members (burntCandidates o R) j ∧ cellCoeff (burntCandidates o R) j i = 0 :=
  member_and_cellCoeff hr (by positivity)

/-- Every reached comparison cell fills exactly the target, including when
its retained suggestions use all the leftover-work allowance. -/
theorem comparison_cell_fill {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (listed ret : Lists k b) (j : Fin b) (hne : (listed j).Nonempty) :
    (∑ i, comparisonWork p M listed ret j i) = p.γ := by
  have hn := card_pos_real hne
  simp only [comparisonWork, Finset.sum_add_distrib, sum_mask_univ, Finset.sum_const, nsmul_eq_mul]
  have hl : ((listed j).card : ℝ)*listWork p M listed ret j = leftoverWork p M ret j := by
    unfold listWork
    field_simp [hn.ne']
  rw [hl]
  simp [leftoverWork]

private theorem weights_lower_product {k : ℕ} (w : Amounts k) (a : ℝ)
    (hw : WeightsValid w a) : 1 ≤ 2*a*(k : ℝ) := by
  calc
    _ = ∑ i, w i := hw.2.1.symm
    _ ≤ ∑ _i : Fin k, 2*a := Finset.sum_le_sum fun i _ => (hw.2.2 i).2
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The production work offer fits the half-weight box even at zero cost. -/
theorem retained_cost_cap {k b : ℕ} {p : RoundParameters} (hp : p.Valid) (hk : 0 < k)
    (M : MassTable k b) (w : Amounts k) (a : ℝ) (hw : WeightsValid w a)
    (i : Fin k) (j : Fin b) (hm : M.mass i j ≤ 2*M.mean j) :
    M.mass i j * burntWork p M j ≤ w i/2 := by
  have hs := s_pos hp hk
  have hμ := mean_nonneg M j
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < 8*(k : ℝ)*(M.mean j+p.s k) := by positivity
  have hweight := weights_lower_product w a hw
  have hmul : M.mass i j ≤ (a/2)*(8*(k : ℝ)*(M.mean j+p.s k)) := by
    calc
      _ ≤ 2*M.mean j := hm
      _ = 1*(2*M.mean j) := by ring
      _ ≤ (2*a*(k : ℝ))*(2*M.mean j) := mul_le_mul_of_nonneg_right hweight (by positivity)
      _ ≤ (2*a*(k : ℝ))*(2*(M.mean j+p.s k)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by have := hw.1; positivity)
      _ = _ := by ring
  unfold burntWork
  rw [← mul_div_assoc, mul_one]
  exact ((div_le_iff₀ hden).2 hmul).trans
    (div_le_div_of_nonneg_right (hw.2.2 i).1 (by norm_num))

/-- If cost already exhausts the total amount, the test's top-up is the identity. -/
theorem topUp_of_exhausted {k : ℕ} (u x : Amounts k) (Γ : ℝ)
    (hx : ∀ i, x i ≤ u i) (hfill : (∑ i, x i) = Γ) : CellOptimization.topUp u x Γ = x := by
  let v : Amounts k := fun i => u i - x i
  have hv (i : Fin k) : 0 ≤ v i := sub_nonneg.mpr (hx i)
  funext i
  change x i + greedy v (Γ - ∑ j, x j) i = x i
  rw [hfill, sub_self, CellOptimization.greedy_eq_cap_remaining v hv]
  have hp : 0 ≤ prefixSum v i.val := by
    rw [← prefixSum_zero v]
    exact prefixSum_mono v hv (Nat.zero_le _)
  rw [zero_sub, max_eq_left (neg_nonpos.mpr hp), min_eq_right (hv i), add_zero]

section Comparison

variable {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k) (a : ℝ)
variable (o : Observed k b) (listed ret : Lists k b) (θ d ref : Fin b → ℝ)
variable (c : Conditions p M a o listed ret θ d ref)

local notation "R" => (integerCaps p M a listed)
local notation "r" => (burntCandidates o R)
local notation "Q" => (burntWork p M)
local notation "β" => (leftoverWork p M ret)
local notation "L" => (listWork p M listed ret)
local notation "Y" => (comparisonWork p M listed ret)

include c in
private theorem leftover_bounds (hp : p.Valid) (hk : 0 < k) (j : Fin b) :
    0 ≤ β j ∧ β j ≤ p.γ := by
  have hs : 0 ≤ ∑ _i ∈ ret j, Q j := Finset.sum_nonneg fun _ _ => (work_pos hp hk M j).le
  have ht := c.retained_work j
  have hγ := hp.gamma_pos
  unfold leftoverWork
  constructor <;> linarith

include c in
private theorem listWork_bounds (hp : p.Valid) (hk : 0 < k) (j : Fin b) :
    0 ≤ L j ∧ L j ≤ p.γ / (listed j).card := by
  have hb := leftover_bounds p M a o listed ret θ d ref c hp hk j
  have hn := card_pos_real (c.list_nonempty j)
  exact ⟨div_nonneg hb.1 hn.le, div_le_div_of_nonneg_right hb.2 hn.le⟩

include c in
private theorem list_cost_cap (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a)
    (j : Fin b) (i : Fin k) (hi : i ∈ listed j) : M.mass i j * L j ≤ w i/2 := by
  have hb := listWork_bounds p M a o listed ret θ d ref c hp hk j
  have hγ := hp.gamma_pos
  have hn := card_pos_real (c.list_nonempty j)
  have ha := hw.1
  have hc : 0 ≤ listCap p a listed j := by unfold listCap; positivity
  have hmass := ((c.baseline j).2 i hi).trans (min_le_left _ _)
  calc
    _ ≤ listCap p a listed j * (p.γ/(listed j).card) := mul_le_mul hmass hb.2 hb.1 hc
    _ = a/2 := by unfold listCap; field_simp [hγ.ne', hn.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (hw.2.2 i).1 (by norm_num)

include c in
private theorem listed_measured (hk : 0 < k) {j : Fin b} {i : Fin k} (hi : i ∈ listed j) :
    i ∈ members r j ∧ cellCoeff r j i = M.mass i j := by
  apply member_and_cellCoeff (c.list_read j i hi)
  exact ((c.baseline j).2 i hi).trans ((min_le_left _ _).trans
    ((le_max_left _ _).trans (cap_le_integer p M a listed hk j)))

include c in
private theorem retained_le_mean {j : Fin b} {i : Fin k} (hi : i ∈ ret j) :
    M.mass i j ≤ 2 * M.mean j := ((c.eligible j i hi).trans_le (c.threshold_le_mean j)).le

include c in
private theorem retained_measured (hk : 0 < k) {j : Fin b} {i : Fin k} (hi : i ∈ ret j) :
    i ∈ members r j ∧ cellCoeff r j i = M.mass i j := by
  apply member_and_cellCoeff (c.ret_read j i hi)
  exact (retained_le_mean p M a o listed ret θ d ref c hi).trans
    ((le_max_right _ _).trans (cap_le_integer p M a listed hk j))

include c in
private theorem comparison_feasible (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a)
    (j : Fin b) : CellOptimization.WorkFeasible (cellCap r (fun i => w i/2) j) (cellCoeff r j) p.γ (Y j) := by
  refine ⟨fun i => ?_, comparison_cell_fill p M listed ret j (c.list_nonempty j)⟩
  by_cases hl : i ∈ listed j
  · have hr : i ∉ ret j := fun h => Finset.disjoint_left.mp (c.disjoint j) hl h
    obtain ⟨hm,he⟩ := listed_measured p M a o listed ret θ d ref c hk hl
    simpa only [comparisonWork, ite_eq_left hl, ite_eq_right hr, add_zero, he, cellCap,
      ite_eq_left hm] using
        ⟨(listWork_bounds p M a o listed ret θ d ref c hp hk j).1,
          list_cost_cap p M w a o listed ret θ d ref c hp hk hw j i hl⟩
  · by_cases hr : i ∈ ret j
    · obtain ⟨hm,he⟩ := retained_measured p M a o listed ret θ d ref c hk hr
      simpa only [comparisonWork, ite_eq_right hl, ite_eq_left hr, zero_add, he, cellCap,
        ite_eq_left hm] using
          ⟨(work_pos hp hk M j).le, retained_cost_cap hp hk M w a hw i j
            (retained_le_mean p M a o listed ret θ d ref c hr)⟩
    · have hw₀ : 0 ≤ w i := hw.1.le.trans (hw.2.2 i).1
      simp only [comparisonWork, ite_eq_right hl, ite_eq_right hr, add_zero, mul_zero,
        le_refl, true_and, cellCap]
      split
      · positivity
      · exact le_rfl

include c in
private theorem comparison_cell_cost_le (hp : p.Valid) (hk : 0 < k) (j : Fin b) :
    (∑ i, cellCoeff r j i * Y j i) ≤ p.γ*d j - ∑ i ∈ ret j, (d j - M.mass i j) * Q j := by
  have hn := card_pos_real (c.list_nonempty j)
  have hlcost : (∑ i ∈ listed j, cellCoeff r j i * L j) ≤ ∑ _i ∈ listed j, d j * L j := by
    apply Finset.sum_le_sum
    intro i hi
    rw [(listed_measured p M a o listed ret θ d ref c hk hi).2]
    exact mul_le_mul_of_nonneg_right (((c.baseline j).2 i hi).trans (min_le_right _ _))
      (listWork_bounds p M a o listed ret θ d ref c hp hk j).1
  have hretcost : (∑ i ∈ ret j, cellCoeff r j i * Q j) = ∑ i ∈ ret j, M.mass i j * Q j := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(retained_measured p M a o listed ret θ d ref c hk hi).2]
  have hconst : (∑ _i ∈ listed j, d j * L j) = β j * d j := by
    simp only [Finset.sum_const, nsmul_eq_mul, listWork]
    field_simp [hn.ne']
  calc
    _ = (∑ i ∈ listed j, cellCoeff r j i * L j) + ∑ i ∈ ret j, cellCoeff r j i * Q j := by
      simp only [comparisonWork, mul_add, mul_mask, Finset.sum_add_distrib, sum_mask_univ]
    _ ≤ (∑ _i ∈ listed j, d j * L j) + ∑ i ∈ ret j, M.mass i j * Q j :=
      add_le_add hlcost hretcost.le
    _ = _ := by
      rw [hconst]
      simp only [leftoverWork, Finset.sum_sub_distrib, sub_mul, ← Finset.mul_sum]
      ring

/-- Relative savings over the list baselines absorb the total-cost excess. -/
theorem comparison_cost_le (hp : p.Valid) (hk : 0 < k)
    (conditions : Conditions p M a o listed ret θ d ref) :
    (∑ j, ∑ i, cellCoeff r j i * Y j i) ≤ p.γ := by
  let gain (j : Fin b) := ∑ i ∈ ret j, (d j - M.mass i j) * Q j
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hg : p.γ*((∑ j, d j)-1) ≤ ∑ j, gain j := by
    apply (mul_le_mul_iff_of_pos_left hkR).mp
    simpa only [shiftGain, ← Finset.mul_sum, mul_assoc, gain] using conditions.retained_gain
  calc
    _ ≤ ∑ j, (p.γ*d j - gain j) := Finset.sum_le_sum fun j _ =>
      comparison_cell_cost_le p M a o listed ret θ d ref conditions hp hk j
    _ = p.γ*(∑ j, d j) - ∑ j, gain j := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := by nlinarith

/-- The comparison matrix is a `TrialTest` witness at the rounded-up caps.
The cubic budget is a separate supplied estimate, as in the round contract. -/
theorem burnt_witness_from_retained (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a)
    (conditions : Conditions p M a o listed ret θ d ref) :
    TrialTest.BurntWitness r (fun i => w i / 2) p.γ Y :=
  ⟨comparison_feasible p M w a o listed ret θ d ref conditions hp hk hw,
    comparison_cost_le p M a o listed ret θ d ref hp hk conditions⟩

/-- Run the observed-only cap scan: the returned payload has exact total
settlement, even when the comparison cost already used the full allowance. -/
theorem burnt_test_accepts_from_retained (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a)
    (hR : CubicBudget p.C₀ k R) (conditions : Conditions p M a o listed ret θ d ref) :
    ∃ A, burntTest p w o = some A ∧ BurntValid p w o A := by
  have htest := burnt_test (b := b) p w a hp hw
  have hsome := htest.2 o R hR Y
    (burnt_witness_from_retained p M w a o listed ret θ d ref hp hk hw conditions)
  cases h : burntTest p w o with
  | none => simp [h] at hsome
  | some A => exact ⟨A,rfl,htest.1 o A h⟩

end Comparison

end RandomizedProportionalCake.Upper.BurntWitness
