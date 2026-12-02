import RandomizedProportionalCake.Upper.TrialTest
import RandomizedProportionalCake.Upper.Thresholds

/-!
# Deterministic goods witness from retained suggestions

The full mass table is used only to prove that a measured comparison witness
exists. The fixed-cap test neither reads that table nor uses the witness's
construction. Agreement is required only for the listed and retained entries.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.GoodsWitness

open FairDivision.Cake

open Rounding TrialTest
open Parameters (RoundParameters δ)
open Thresholds (MassTable)
open scoped BigOperators

abbrev Lists (k b : ℕ) := Fin b → Finset (Fin k)

def goodsCap {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (j : Fin b) : ℝ :=
  2*(M.mean j + p.s k)/δ

def cappedGoods {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (i : Fin k)
    (j : Fin b) : ℝ := min (M.mass i j) (goodsCap p M j)

def goodsAmount {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k)
    (i : Fin k) (j : Fin b) : ℝ := w i * M.mass i j / (2*(M.mass i j+p.s k))

def goodsCharge {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k)
    (i : Fin k) (j : Fin b) : ℝ := goodsAmount p M w i j / cappedGoods p M i j

def shiftGain {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k)
    (d : Fin b → ℝ) (i : Fin k) (j : Fin b) : ℝ :=
  (k : ℝ) * (goodsAmount p M w i j - d j * goodsCharge p M w i j)

def integerCaps {k b : ℕ} (p : RoundParameters) (M : MassTable k b) : Caps b :=
  fun j => ⌈(k : ℝ) * goodsCap p M j⌉₊

def leftoverCharge {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k)
    (ret : Lists k b) (j : Fin b) : ℝ := p.γ - ∑ i ∈ ret j, goodsCharge p M w i j

def listAmount {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k)
    (listed ret : Lists k b) (d : Fin b → ℝ) (j : Fin b) : ℝ :=
  leftoverCharge p M w ret j * d j / ((listed j).card : ℝ)

def comparisonAmounts {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k)
    (listed ret : Lists k b) (d : Fin b → ℝ) (j : Fin b) (i : Fin k) : ℝ :=
  (if i ∈ listed j then listAmount p M w listed ret d j else 0) +
  (if i ∈ ret j then goodsAmount p M w i j else 0)

/-- This is the projection of valid comparator observations and their agreement
into the one-entry-per-agent representation of `TrialTest`. The threshold's
rank law is not needed here: its only uses are the baseline and eligibility. -/
structure Conditions {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (w : Amounts k) (a : ℝ) (o : Observed k b) (listed ret : Lists k b)
    (θ d ref : Fin b → ℝ) : Prop where
  list_nonempty : ∀ j, (listed j).Nonempty
  list_read : ∀ j i, i ∈ listed j → o.read i = some (j,M.mass i j)
  ret_read : ∀ j i, i ∈ ret j → o.read i = some (j,M.mass i j)
  disjoint : ∀ j, Disjoint (listed j) (ret j)
  baseline : ∀ j, 0 ≤ d j ∧ d j ≤ min (ref j) (θ j) ∧
    ∀ i ∈ listed j, d j ≤ cappedGoods p M i j
  size : ∀ j, 2*p.γ*ref j/a ≤ ((listed j).card : ℝ)
  eligible : ∀ j i, i ∈ ret j → θ j < M.mass i j
  retained_charge : ∀ j, (∑ i ∈ ret j, goodsCharge p M w i j) ≤ p.γ/2
  retained_gain : (k : ℝ)*p.γ*(1-∑ j, d j) ≤ ∑ j, ∑ i ∈ ret j, shiftGain p M w d i j

private theorem s_pos {k : ℕ} {p : RoundParameters} (hp : p.Valid) (hk : 0 < k) : 0 < p.s k :=
  div_pos (Parameters.ell_pos hp) (by exact_mod_cast hk)

private theorem offer_box {k b : ℕ} {p : RoundParameters} (hp : p.Valid) (hk : 0 < k)
    (M : MassTable k b) (w : Amounts k) (hw : ∀ i, 0 ≤ w i) (i : Fin k) (j : Fin b) :
    0 ≤ goodsAmount p M w i j ∧ goodsAmount p M w i j ≤ w i / 2 := by
  have hs := s_pos hp hk
  have hv := M.nonneg i j
  have hd : 0 < 2*(M.mass i j+p.s k) := by positivity
  refine ⟨div_nonneg (mul_nonneg (hw i) hv) hd.le, ?_⟩
  apply (div_le_iff₀ hd).2
  nlinarith [mul_nonneg (hw i) hs.le]

private theorem cap_pos {k b : ℕ} {p : RoundParameters} (hp : p.Valid) (hk : 0 < k)
    (M : MassTable k b) (j : Fin b) : 0 < goodsCap p M j := by
  have hm : 0 ≤ M.mean j := div_nonneg (Finset.sum_nonneg fun i _ => M.nonneg i j) (by positivity)
  have hs := s_pos hp hk
  have hδ : 0 < δ := by norm_num [δ, Parameters.K]
  unfold goodsCap
  positivity

private theorem cap_le_integer {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (hk : 0 < k) (j : Fin b) : goodsCap p M j ≤ (integerCaps p M j : ℝ) / k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  apply (le_div_iff₀ hkR).2
  simpa only [integerCaps, mul_comm] using (Nat.le_ceil ((k : ℝ)*goodsCap p M j))

private theorem masked_div (P : Prop) [Decidable P] (x e : ℝ) :
    (if P then x else 0) / e = if P then x/e else 0 := by
  by_cases h : P <;> simp [h]

private theorem sum_mask_le {ι : Type*} [DecidableEq ι] (A B : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ A, i ∈ B → f i ≤ g i) (hg : ∀ i ∈ B, 0 ≤ g i) :
    (∑ i ∈ A, if i ∈ B then f i else 0) ≤ ∑ i ∈ B, g i := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ i ∈ A.filter (· ∈ B), g i :=
      Finset.sum_le_sum fun i hi => h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun i hi _ => hg i hi)

private theorem sum_mask_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ) : (∑ i, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- An authenticated, disjoint per-cell matrix gives the observed-only witness
via the same packing used by the test. -/
theorem witness_of_measured_cells {k b : ℕ} (r : Roster k b) (u : Amounts k) (Γ : ℝ)
    (y : Fin b → Amounts k) (hu : ∀ i, 0 ≤ u i) (hs : Supported r y)
    (hb : ∀ j, Box u (y j)) (hfill : Γ ≤ ∑ j, ∑ i, y j i)
    (hcharge : ∀ j, (∑ i ∈ members r j, y j i / coeff r i) ≤ Γ) :
    TrialTest.GoodsWitness r u Γ (pack y) := by
  have hon (i : Fin k) (j : Fin b) (hm : i ∈ members r j) : pack y i = y j i := by
    unfold pack
    apply Finset.sum_eq_single j
    · intro l _ hl
      apply hs l i
      intro hm'
      exact hl (Option.some.inj ((mem_members.mp hm').symm.trans (mem_members.mp hm)))
    · simp
  have hoff (i : Fin k) (hn : group r i = none) : pack y i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact hs j i (by simp [hn])
  refine ⟨?_, ?_, hoff, ?_⟩
  · intro i
    cases h : group r i with
    | none => rw [hoff i h]; exact ⟨le_rfl,hu i⟩
    | some j => rw [hon i j (mem_members.mpr h)]; exact hb j i
  · unfold pack
    rw [Finset.sum_comm]
    exact hfill
  · intro j
    have he : (∑ i ∈ members r j, pack y i / coeff r i) =
        ∑ i ∈ members r j, y j i / coeff r i :=
      Finset.sum_congr rfl (fun i hi => by rw [hon i j hi])
    exact he.le.trans (hcharge j)

private theorem card_pos_real {k : ℕ} {L : Finset (Fin k)} (hne : L.Nonempty) :
    0 < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne

/-- Each cell settles `β*d` on its list and the full retained amounts. -/
theorem comparison_cell_total {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (w : Amounts k) (listed ret : Lists k b) (d : Fin b → ℝ) (j : Fin b)
    (hne : (listed j).Nonempty) :
    (∑ i, comparisonAmounts p M w listed ret d j i) =
      leftoverCharge p M w ret j * d j + ∑ i ∈ ret j, goodsAmount p M w i j := by
  have hn := card_pos_real hne
  simp only [comparisonAmounts, Finset.sum_add_distrib, sum_mask_univ,
    Finset.sum_const, nsmul_eq_mul, listAmount]
  field_simp [hn.ne']

/-- The sum of per-cell settlements is at least the target when retained gain
covers the baseline shortfall. -/
theorem comparison_total_ge {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (w : Amounts k) (listed ret : Lists k b) (d : Fin b → ℝ) (hk : 0 < k)
    (hne : ∀ j, (listed j).Nonempty)
    (hg : (k : ℝ)*p.γ*(1-∑ j, d j) ≤ ∑ j, ∑ i ∈ ret j, shiftGain p M w d i j) :
    p.γ ≤ ∑ j, ∑ i, comparisonAmounts p M w listed ret d j i := by
  let gain (j : Fin b) := ∑ i ∈ ret j, (goodsAmount p M w i j - d j * goodsCharge p M w i j)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsumGain : p.γ*(1-∑ j, d j) ≤ ∑ j, gain j := by
    apply (mul_le_mul_iff_of_pos_left hkR).mp
    simpa only [shiftGain, ← Finset.mul_sum, mul_assoc, gain] using hg
  have hc (j : Fin b) : leftoverCharge p M w ret j * d j +
      (∑ i ∈ ret j, goodsAmount p M w i j) = p.γ*d j + gain j := by
    simp only [leftoverCharge, gain, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  calc
    _ ≤ p.γ*(∑ j, d j) + ∑ j, gain j := by nlinarith
    _ = ∑ j, (p.γ*d j + gain j) := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl (fun j _ =>
      (hc j).symm.trans (comparison_cell_total p M w listed ret d j (hne j)).symm)

private theorem measured_member {k b : ℕ} {o : Observed k b} {R : Caps b} {i : Fin k}
    {j : Fin b} {v : ℝ} (hr : o.read i = some (j,v)) (hv : 0 < v) :
    i ∈ members (goodsCandidates o R) j := by
  have he := (goods_candidate_iff o R i j (min v ((R j : ℝ)/k))).mpr ⟨v,hr,hv,rfl⟩
  simp [group, he]

private theorem measured_coeff {k b : ℕ} {o : Observed k b} {R : Caps b} {i : Fin k}
    {j : Fin b} {v : ℝ} (hr : o.read i = some (j,v))
    (hi : i ∈ members (goodsCandidates o R) j) :
    coeff (goodsCandidates o R) i = min v ((R j : ℝ)/k) := by
  obtain ⟨⟨j',e⟩, he, hj⟩ := Option.map_eq_some_iff.mp (mem_members.mp hi)
  change j' = j at hj
  subst j'
  obtain ⟨v',hv',_,hex⟩ := (goods_candidate_iff o R i j e).mp he
  have hv : v = v' := congrArg Prod.snd (Option.some.inj (hr.symm.trans hv'))
  simpa [coeff, he, hv] using hex

section Comparison

variable {k b : ℕ} (p : RoundParameters) (M : MassTable k b) (w : Amounts k) (a : ℝ)
variable (o : Observed k b) (listed ret : Lists k b) (θ d ref : Fin b → ℝ)
variable (c : Conditions p M w a o listed ret θ d ref)

local notation "R" => (integerCaps p M)
local notation "r" => (goodsCandidates o R)
local notation "β" => (leftoverCharge p M w ret)
local notation "A" => (goodsAmount p M w)
local notation "Q" => (goodsCharge p M w)
local notation "Y" => (comparisonAmounts p M w listed ret d)

include c in
private theorem eligible_pos {j : Fin b} {i : Fin k} (hi : i ∈ ret j) : 0 < M.mass i j :=
  ((c.baseline j).1.trans ((c.baseline j).2.1.trans (min_le_right _ _))).trans_lt (c.eligible j i hi)

private theorem charge_nonneg (hp : p.Valid) (hk : 0 < k) (hw : ∀ i, 0 ≤ w i)
    (j : Fin b) (i : Fin k) : 0 ≤ Q i j :=
  div_nonneg (offer_box hp hk M w hw i j).1 (le_min (M.nonneg i j) (cap_pos hp hk M j).le)

include c in
private theorem leftover_box (hp : p.Valid) (hk : 0 < k) (hw : ∀ i, 0 ≤ w i) (j : Fin b) :
    0 ≤ β j ∧ β j ≤ p.γ := by
  have hn := Finset.sum_nonneg (s := ret j) (fun i _ => charge_nonneg p M w hp hk hw j i)
  have hγ := hp.gamma_pos
  have hlimit := c.retained_charge j
  unfold leftoverCharge
  constructor <;> linarith

include c in
private theorem list_box (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a) (j : Fin b) :
    0 ≤ listAmount p M w listed ret d j ∧ listAmount p M w listed ret d j ≤ a/2 := by
  have hbet := leftover_box p M w a o listed ret θ d ref c hp hk
    (fun i => hw.1.le.trans (hw.2.2 i).1) j
  have hn := card_pos_real (c.list_nonempty j)
  have hd := (c.baseline j).1
  refine ⟨div_nonneg (mul_nonneg hbet.1 hd) hn.le, ?_⟩
  apply (div_le_iff₀ hn).2
  have hsz := (div_le_iff₀ hw.1).mp (c.size j)
  calc
    _ ≤ p.γ * ref j := mul_le_mul hbet.2 ((c.baseline j).2.1.trans (min_le_left _ _))
      hd hp.gamma_pos.le
    _ ≤ _ := by nlinarith

include c in
private theorem comparison_box (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a)
    (j : Fin b) : Box (fun i => w i / 2) (Y j) := by
  intro i
  have hwi : 0 ≤ w i := hw.1.le.trans (hw.2.2 i).1
  by_cases hl : i ∈ listed j
  · have hr : i ∉ ret j := fun hi => Finset.disjoint_left.mp (c.disjoint j) hl hi
    have h := list_box p M w a o listed ret θ d ref c hp hk hw j
    simpa only [comparisonAmounts, ite_eq_left hl, ite_eq_right hr, add_zero] using
      ⟨h.1, h.2.trans (div_le_div_of_nonneg_right (hw.2.2 i).1 (by norm_num))⟩
  · by_cases hr : i ∈ ret j
    · simpa only [comparisonAmounts, ite_eq_right hl, ite_eq_left hr, zero_add] using
        offer_box hp hk M w (fun i => hw.1.le.trans (hw.2.2 i).1) i j
    · simpa [comparisonAmounts, hl, hr] using (div_nonneg hwi (by norm_num : (0 : ℝ) ≤ 2))

include c in
private theorem comparison_supported : Supported r Y := by
  intro j i hi
  have hr : i ∉ ret j := fun h => hi (measured_member (c.ret_read j i h)
    (eligible_pos p M w a o listed ret θ d ref c h))
  by_cases hl : i ∈ listed j
  · have hz : d j = 0 := by
      apply le_antisymm _ (c.baseline j).1
      by_contra! hpos
      have hm : 0 < M.mass i j := hpos.trans_le
        ((c.baseline j).2.2 i hl |>.trans (min_le_left _ _))
      exact hi (measured_member (c.list_read j i hl) hm)
    simp [comparisonAmounts, hl, hr, listAmount, hz]
  · simp [comparisonAmounts, hl, hr]


include c in
private theorem comparison_charge (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a)
    (hR : CubicBudget p.C₀ k R) (j : Fin b) :
    (∑ i ∈ members r j, Y j i / coeff r i) ≤ p.γ := by
  have hw₀ (i : Fin k) : 0 ≤ w i := hw.1.le.trans (hw.2.2 i).1
  have hβ := (leftover_box p M w a o listed ret θ d ref c hp hk hw₀ j).1
  have hn := card_pos_real (c.list_nonempty j)
  have hcoeff (i : Fin k) (hi : i ∈ members r j) : 0 < coeff r i := by
    have h := goods_coeff_pos o R hR hk j i
    simpa only [cellCoeff, ite_eq_left hi] using h
  have hsafe (i : Fin k) (hi : i ∈ members r j) (hr : o.read i = some (j,M.mass i j)) :
      cappedGoods p M i j ≤ coeff r i := by
    rw [measured_coeff hr hi]
    exact min_le_min_left _ (cap_le_integer p M hk j)
  have hlistTerm (i : Fin k) (hi : i ∈ members r j) (hl : i ∈ listed j) :
      listAmount p M w listed ret d j / coeff r i ≤ β j / (listed j).card := by
    apply (div_le_iff₀ (hcoeff i hi)).2
    calc
      _ = β j / (listed j).card * d j := by unfold listAmount; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (((c.baseline j).2.2 i hl).trans (hsafe i hi (c.list_read j i hl)))
        (div_nonneg hβ hn.le)
  have hretTerm (i : Fin k) (hi : i ∈ members r j) (hr : i ∈ ret j) :
      A i j / coeff r i ≤ Q i j := by
    have hmass := eligible_pos p M w a o listed ret θ d ref c hr
    have hcap : 0 < cappedGoods p M i j := lt_min hmass (cap_pos hp hk M j)
    exact div_le_div_of_nonneg_left (offer_box hp hk M w hw₀ i j).1 hcap
      (hsafe i hi (c.ret_read j i hr))
  have hlistSum : (∑ i ∈ members r j,
      if i ∈ listed j then listAmount p M w listed ret d j / coeff r i else 0) ≤ β j := by
    calc
      _ ≤ ∑ _i ∈ listed j, β j / (listed j).card :=
        sum_mask_le _ _ _ _ hlistTerm (fun _ _ => div_nonneg hβ hn.le)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [hn.ne']
  have hretSum : (∑ i ∈ members r j, if i ∈ ret j then A i j / coeff r i else 0) ≤
      ∑ i ∈ ret j, Q i j :=
    sum_mask_le _ _ _ _ hretTerm (fun i _ => charge_nonneg p M w hp hk hw₀ j i)
  calc
    _ = (∑ i ∈ members r j,
          if i ∈ listed j then listAmount p M w listed ret d j / coeff r i else 0) +
        ∑ i ∈ members r j, if i ∈ ret j then A i j / coeff r i else 0 := by
      simp only [comparisonAmounts, add_div, masked_div, Finset.sum_add_distrib]
    _ ≤ β j + ∑ i ∈ ret j, Q i j := add_le_add hlistSum hretSum
    _ = _ := by unfold leftoverCharge; ring

/-- The analytical construction yields a witness at the rounded-up safe caps.
The test still chooses independently from its finite measured cap scan. -/
theorem goods_witness_from_retained (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a)
    (hR : CubicBudget p.C₀ k R) (conditions : Conditions p M w a o listed ret θ d ref) :
    TrialTest.GoodsWitness r (fun i => w i/2) p.γ (pack Y) := by
  have hu (i : Fin k) : 0 ≤ w i/2 := by have := hw.1.le.trans (hw.2.2 i).1; positivity
  exact witness_of_measured_cells r _ p.γ Y hu
    (comparison_supported p M w a o listed ret θ d ref conditions)
    (comparison_box p M w a o listed ret θ d ref conditions hp hk hw)
    (comparison_total_ge p M w listed ret d hk conditions.list_nonempty conditions.retained_gain)
    (comparison_charge p M w a o listed ret θ d ref conditions hp hk hw hR)

/-- Adapter from retained-gain inequalities to the actual pure goods test. -/
theorem goods_test_accepts_from_retained (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a)
    (hR : CubicBudget p.C₀ k R) (conditions : Conditions p M w a o listed ret θ d ref) :
    (goodsTest p w o).isSome = true :=
  (goods_test p w a hp hw).2 o R hR _
    (goods_witness_from_retained p M w a o listed ret θ d ref hp hk hw hR conditions)

end Comparison

end RandomizedProportionalCake.Upper.GoodsWitness
