import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Linarith

/-! Pure finite prefix calculations for rounding settlements. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Rounding

open scoped BigOperators

abbrev Amounts (m : ℕ) := Fin m → ℝ

def Capacitated {m : ℕ} (w x : Amounts m) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ w i / 2

def extend {m : ℕ} (x : Amounts m) (j : ℕ) : ℝ :=
  if h : j < m then x ⟨j, h⟩ else 0

def prefixSum {m : ℕ} (x : Amounts m) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, extend x j

theorem prefixSum_eq_sum_ite {m : ℕ} (x : Amounts m) (t : ℕ) (ht : t ≤ m) :
    prefixSum x t = ∑ i : Fin m, if i.val < t then x i else 0 := by
  rw [Finset.sum_fin_eq_sum_range, prefixSum]
  calc
    _ = ∑ j ∈ Finset.range t, if j < t then extend x j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (Finset.mem_range.mp hj)]
    _ = ∑ j ∈ Finset.range m, if j < t then extend x j else 0 := by
      apply Finset.sum_subset (Finset.range_mono ht)
      intro j _ hj
      exact ite_eq_right (fun h => hj (Finset.mem_range.mpr h))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [extend, dite_eq_left (Finset.mem_range.mp hj)]

@[simp] theorem prefixSum_zero {m : ℕ} (x : Amounts m) : prefixSum x 0 = 0 := by
  simp [prefixSum]

@[simp] theorem prefixSum_total {m : ℕ} (x : Amounts m) : prefixSum x m = ∑ i, x i := by
  simp [prefixSum_eq_sum_ite x m le_rfl]

theorem prefixSum_succ {m : ℕ} (x : Amounts m) {t : ℕ} (ht : t < m) :
    prefixSum x (t + 1) = prefixSum x t + x ⟨t, ht⟩ := by
  rw [prefixSum, Finset.sum_range_succ]
  simp only [prefixSum, extend, dite_eq_left ht]

theorem prefixSum_le_prefixSum {m : ℕ} {x y : Amounts m} (h : ∀ i, x i ≤ y i) (t : ℕ) :
    prefixSum x t ≤ prefixSum y t := by
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j < m
  · simpa only [extend, dite_eq_left hj] using h ⟨j, hj⟩
  · simp only [extend, dite_eq_right hj, le_refl]

def partials {m : ℕ} (w x : Amounts m) : Finset (Fin m) :=
  Finset.univ.filter fun i => 0 < x i ∧ x i < w i

def Rounded {m : ℕ} (a : ℝ) (w x y : Amounts m) : Prop :=
  (∀ i, 0 ≤ y i ∧ y i ≤ w i) ∧ (∑ i, y i) = (∑ i, x i) ∧
  (∀ t ≤ m, prefixSum x t ≤ prefixSum y t) ∧ (partials w y).card ≤ 6 ∧
  (∀ i ∈ partials w y, y i ≤ 5 * w i / 8) ∧
  ((a / 8 ≤ ∑ i, x i) → ∀ i, 0 < y i → a / 8 ≤ y i) ∧
  ((∑ i, x i) < a / 8 → (Finset.univ.filter fun i => 0 < y i).card ≤ 1)

private theorem prefixSum_sub {m : ℕ} (x y : Amounts m) (t : ℕ) :
    prefixSum (fun i => y i - x i) t = prefixSum y t - prefixSum x t := by
  rw [prefixSum, prefixSum, prefixSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < m <;> simp [extend, hj]

private theorem dot_sub_eq_parts {m : ℕ} (x y c : Amounts m)
    (ht : (∑ i, y i) = ∑ i, x i) :
    (∑ i, c i * y i) - (∑ i, c i * x i) =
      -(∑ j ∈ Finset.range (m - 1),
        (extend c (j + 1) - extend c j) * (prefixSum y (j + 1) - prefixSum x (j + 1))) := by
  let d : Amounts m := fun i => y i - x i
  have hd : prefixSum d m = 0 := by
    rw [prefixSum_sub, prefixSum_total, prefixSum_total, ht, sub_self]
  have hl : (∑ j ∈ Finset.range m, extend c j * extend d j) = ∑ i, c i * d i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [extend, i.isLt]
  have hb := Finset.sum_range_by_parts (extend c) (extend d) m
  simp only [smul_eq_mul] at hb
  change (∑ j ∈ Finset.range m, extend c j * extend d j) =
    extend c (m - 1) * prefixSum d m -
      ∑ j ∈ Finset.range (m - 1), (extend c (j + 1) - extend c j) * prefixSum d (j + 1) at hb
  rw [hl, hd, mul_zero, zero_sub] at hb
  simp_rw [d, prefixSum_sub] at hb
  simpa only [mul_sub, Finset.sum_sub_distrib] using hb

theorem dot_of_prefix {m : ℕ} (x y c : Amounts m)
    (ht : (∑ i, y i) = ∑ i, x i) (hp : ∀ t ≤ m, prefixSum x t ≤ prefixSum y t) :
    (Monotone c → (∑ i, c i * y i) ≤ ∑ i, c i * x i) ∧
    (Antitone c → (∑ i, c i * x i) ≤ ∑ i, c i * y i) := by
  have he := dot_sub_eq_parts x y c ht
  constructor
  · intro hc
    apply sub_nonpos.mp
    rw [he, neg_nonpos]
    apply Finset.sum_nonneg
    intro j hj
    have h₁ : j + 1 < m := by have := Finset.mem_range.mp hj; omega
    have h₀ : j < m := by omega
    have hh : c ⟨j, h₀⟩ ≤ c ⟨j + 1, h₁⟩ := hc (show j ≤ j + 1 by omega)
    exact mul_nonneg
      (by simpa only [extend, dite_eq_left h₀, dite_eq_left h₁] using sub_nonneg.mpr hh)
      (sub_nonneg.mpr (hp _ (Nat.le_of_lt h₁)))
  · intro hc
    apply sub_nonneg.mp
    rw [he, neg_nonneg]
    apply Finset.sum_nonpos
    intro j hj
    have h₁ : j + 1 < m := by have := Finset.mem_range.mp hj; omega
    have h₀ : j < m := by omega
    have hh : c ⟨j + 1, h₁⟩ ≤ c ⟨j, h₀⟩ := hc (show j ≤ j + 1 by omega)
    exact mul_nonpos_of_nonpos_of_nonneg
      (by simpa only [extend, dite_eq_left h₀, dite_eq_left h₁] using sub_nonpos.mpr hh)
      (sub_nonneg.mpr (hp _ (Nat.le_of_lt h₁)))

theorem round_group_dot {m : ℕ} {a : ℝ} {w x y : Amounts m} (h : Rounded a w x y)
    (c : Amounts m) :
    (Monotone c → (∑ i, c i * y i) ≤ ∑ i, c i * x i) ∧
    (Antitone c → (∑ i, c i * x i) ≤ ∑ i, c i * y i) :=
  dot_of_prefix x y c h.2.1 h.2.2.1

/-- Greedy fill up to `X`, with all decisions expressed using two finite prefix sums. -/
def greedy {m : ℕ} (v : Amounts m) (X : ℝ) (i : Fin m) : ℝ :=
  min X (prefixSum v (i.val + 1)) - min X (prefixSum v i.val)

theorem prefixSum_greedy {m : ℕ} (v : Amounts m) {X : ℝ} (hX : 0 ≤ X) (t : ℕ)
    (ht : t ≤ m) : prefixSum (greedy v X) t = min X (prefixSum v t) := by
  induction t with
  | zero => simp [min_eq_right hX]
  | succ t ih =>
    have htm : t < m := by omega
    rw [prefixSum_succ _ htm, ih (Nat.le_of_lt htm)]
    simp only [greedy]
    abel

theorem greedy_bounds {m : ℕ} (v : Amounts m) (X : ℝ) (hv : ∀ i, 0 ≤ v i) (i : Fin m) :
    0 ≤ greedy v X i ∧ greedy v X i ≤ v i := by
  rw [greedy, prefixSum_succ v i.isLt]
  let p := prefixSum v i.val
  change 0 ≤ min X (p + v i) - min X p ∧ min X (p + v i) - min X p ≤ v i
  constructor
  · exact sub_nonneg.mpr (min_le_min_left X (le_add_of_nonneg_right (hv i)))
  · by_cases hp : X ≤ p
    · rw [min_eq_left hp, min_eq_left (hp.trans (le_add_of_nonneg_right (hv i))), sub_self]
      exact hv i
    · rw [min_eq_right (le_of_not_ge hp)]
      linarith [min_le_right X (p + v i)]

/-- An agent gets a full cap exactly when her whole weight prefix still fits before the reserve. -/
def firstCaps {m : ℕ} (a : ℝ) (w : Amounts m) (X : ℝ) (i : Fin m) : ℝ :=
  if prefixSum w (i.val + 1) ≤ X - a / 8 then w i else w i / 2

def firstAssignment {m : ℕ} (a : ℝ) (w x : Amounts m) : Amounts m :=
  greedy (firstCaps a w (∑ i, x i)) (∑ i, x i)

theorem firstAssignment_spec {m : ℕ} (a : ℝ) (w x : Amounts m)
    (hx : Capacitated w x) :
    let y := firstAssignment a w x
    (∀ i, 0 ≤ y i ∧ y i ≤ w i) ∧ (∑ i, y i) = (∑ i, x i) ∧
      ∀ t ≤ m, prefixSum x t ≤ prefixSum y t := by
  let X := ∑ i, x i
  let v := firstCaps a w X
  change (∀ i, 0 ≤ greedy v X i ∧ greedy v X i ≤ w i) ∧
    (∑ i, greedy v X i) = X ∧ ∀ t ≤ m, prefixSum x t ≤ prefixSum (greedy v X) t
  have hX : 0 ≤ X := Finset.sum_nonneg (fun i _ => (hx i).1)
  have hv : ∀ i, x i ≤ v i ∧ v i ≤ w i := by
    intro i
    have hi := hx i
    change x i ≤ firstCaps a w X i ∧ firstCaps a w X i ≤ w i
    unfold firstCaps
    split <;> constructor <;> linarith [hi.1, hi.2]
  have hprefix := prefixSum_greedy v hX
  refine ⟨fun i => ?_, ?_, fun t ht => ?_⟩
  · have h := greedy_bounds v X (fun j => (hx j).1.trans (hv j).1) i
    exact ⟨h.1, h.2.trans (hv i).2⟩
  · rw [← prefixSum_total, hprefix _ le_rfl, min_eq_left]
    simpa [X] using prefixSum_le_prefixSum (fun i => (hv i).1) m
  · rw [hprefix t ht]
    apply le_min _ (prefixSum_le_prefixSum (fun i => (hv i).1) t)
    rw [prefixSum_eq_sum_ite x t ht]
    exact Finset.sum_le_sum (fun i _ => by split <;> simp [(hx i).1])

/-- Below the reserve threshold, put the entire amount at the first index. -/
def smallAssignment {m : ℕ} (x : Amounts m) : Amounts m :=
  fun i => if i.val = 0 then ∑ j, x j else 0

theorem smallAssignment_spec {m : ℕ} (a : ℝ) (w x : Amounts m)
    (ha : 0 < a) (hw : ∀ i, a ≤ w i) (hx : Capacitated w x)
    (hsmall : (∑ i, x i) < a / 8) : Rounded a w x (smallAssignment x) := by
  cases m with
  | zero => simp [Rounded, partials, prefixSum, extend]
  | succ m =>
    let y := smallAssignment x
    let X := ∑ i, x i
    have hX : 0 ≤ X := Finset.sum_nonneg (fun i _ => (hx i).1)
    have hy : ∀ i : Fin (m + 1), 0 ≤ y i ∧ y i ≤ 5 * w i / 8 := by
      intro i
      have hi := hw i
      change 0 ≤ (if i.val = 0 then X else 0) ∧ (if i.val = 0 then X else 0) ≤ 5 * w i / 8
      split <;> constructor <;> linarith
    have hs : (Finset.univ.filter fun i : Fin (m + 1) => 0 < y i).card ≤ 1 := by
      have hsub : Finset.univ.filter (fun i : Fin (m + 1) => 0 < y i) ⊆ {0} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        change 0 < (if i.val = 0 then X else 0) at hi
        by_cases hz : i.val = 0
        · simpa only [Finset.mem_singleton] using (Fin.ext hz : i = 0)
        · simp [hz] at hi
      simpa using Finset.card_le_card hsub
    have hprefix : ∀ t ≤ m + 1, 0 < t → prefixSum y t = X := by
      intro t ht ht0
      rw [prefixSum_eq_sum_ite _ _ ht, Fin.sum_univ_succ]
      simp [y, smallAssignment, ht0, X]
    refine ⟨fun i => ⟨(hy i).1, ?_⟩, ?_, ?_, ?_, fun i _ => (hy i).2, ?_, fun _ => hs⟩
    · linarith [(hy i).2, hw i]
    · rw [← prefixSum_total, hprefix _ le_rfl (by omega)]
    · intro t ht
      by_cases ht0 : 0 < t
      · rw [hprefix t ht ht0, prefixSum_eq_sum_ite _ _ ht]
        exact Finset.sum_le_sum (fun i _ => by split <;> simp [(hx i).1])
      · have : t = 0 := by omega
        simp [this]
    · have hsub : partials w y ⊆ Finset.univ.filter (fun i => 0 < y i) := by
        intro i hi
        simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
      exact (Finset.card_le_card hsub).trans (hs.trans (by decide))
    · intro hlarge
      exact (not_le_of_gt hsmall hlarge).elim

private theorem prefixSum_add {m : ℕ} (x y : Amounts m) (t : ℕ) :
    prefixSum (fun i => x i + y i) t = prefixSum x t + prefixSum y t := by
  rw [prefixSum, prefixSum, prefixSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < m <;> simp [extend, hj]

private theorem prefixSum_single {m : ℕ} (i : Fin m) (r : ℝ) (t : ℕ) (ht : t ≤ m) :
    prefixSum (fun j => if j = i then r else 0) t = if i.val < t then r else 0 := by
  rw [prefixSum_eq_sum_ite _ _ ht]
  calc
    _ = ∑ j : Fin m, if j = i then (if i.val < t then r else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    _ = _ := by simp

/-- Relocate an entire entry to a designated earlier index. -/
def transfer {m : ℕ} (y : Amounts m) (u v i : Fin m) : ℝ :=
  y i + (if i = u then y v else 0) - (if i = v then y v else 0)

theorem prefixSum_transfer {m : ℕ} (y : Amounts m) {u v : Fin m} (huv : u ≤ v)
    (hv : 0 ≤ y v) (t : ℕ) (ht : t ≤ m) :
    prefixSum y t ≤ prefixSum (transfer y u v) t := by
  unfold transfer
  rw [prefixSum_sub, prefixSum_add, prefixSum_single u _ _ ht, prefixSum_single v _ _ ht]
  by_cases h₁ : v.val < t
  · have h₂ : u.val < t := lt_of_le_of_lt huv h₁
    simp [h₁, h₂]
  · simp only [ite_eq_right h₁, sub_zero]
    split <;> linarith

theorem transfer_total {m : ℕ} (y : Amounts m) (u v : Fin m) :
    (∑ i, transfer y u v i) = ∑ i, y i := by
  rw [← prefixSum_total (transfer y u v), ← prefixSum_total y]
  unfold transfer
  rw [prefixSum_sub, prefixSum_add, prefixSum_single u _ _ le_rfl, prefixSum_single v _ _ le_rfl]
  simp [u.isLt, v.isLt]

theorem tinyTail_transfer {m : ℕ} (a : ℝ) (w y : Amounts m) {u v : Fin m}
    (_ha : 0 < a) (hw : a ≤ w u) (huv : u < v) (hu : y u = w u / 2)
    (hv : 0 < y v ∧ y v < a / 8) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ w i) :
    let z := transfer y u v
    (∀ i, 0 ≤ z i ∧ z i ≤ w i) ∧ (∑ i, z i) = (∑ i, y i) ∧
    (∀ t ≤ m, prefixSum y t ≤ prefixSum z t) ∧
    a / 8 ≤ z u ∧ z u ≤ 5 * w u / 8 ∧ z v = 0 ∧
    (∀ i, i ≠ u → i ≠ v → z i = y i) ∧ partials w z ⊆ partials w y := by
  have hzu : transfer y u v u = w u / 2 + y v := by simp [transfer, hu, huv.ne]
  have hzv : transfer y u v v = 0 := by simp [transfer, huv.ne.symm]
  have hfixed : ∀ i, i ≠ u → i ≠ v → transfer y u v i = y i := by
    intro i hiu hiv
    simp [transfer, hiu, hiv]
  refine ⟨fun i => ?_, transfer_total y u v, fun t ht => prefixSum_transfer y huv.le hv.1.le t ht,
    ?_, ?_, hzv, hfixed, ?_⟩
  · by_cases hiu : i = u
    · subst i
      rw [hzu]
      constructor <;> linarith [hv.1, hv.2]
    · by_cases hiv : i = v
      · subst i
        rw [hzv]
        exact ⟨le_rfl, (hy v).1.trans (hy v).2⟩
      · rw [hfixed i hiu hiv]
        exact hy i
  · rw [hzu]
    linarith [hv.1]
  · rw [hzu]
    linarith [hv.2]
  · intro i hi
    simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hiu : i = u
    · subst i
      rw [hu]
      constructor <;> linarith [_ha.trans_le hw]
    · by_cases hiv : i = v
      · subst i
        rw [hzv] at hi
        exact (lt_irrefl _ hi.1).elim
      · rwa [hfixed i hiu hiv] at hi

theorem prefixSum_mono {m : ℕ} (v : Amounts m) (hv : ∀ i, 0 ≤ v i) :
    Monotone (prefixSum v) := by
  intro t s hts
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hts)
  intro j _ _
  by_cases hj : j < m
  · simpa [extend, hj] using hv ⟨j, hj⟩
  · simp [extend, hj]

theorem greedy_eq_cap_of_prefix_le {m : ℕ} (v : Amounts m) (X : ℝ) (i : Fin m)
    (hv : ∀ j, 0 ≤ v j) (h : prefixSum v (i.val + 1) ≤ X) : greedy v X i = v i := by
  have h₀ : prefixSum v i.val ≤ X :=
    (prefixSum_mono v hv (Nat.le_succ _)).trans h
  rw [greedy, min_eq_right h, min_eq_right h₀, prefixSum_succ v i.isLt, add_sub_cancel_left]

theorem firstAssignment_eq_full {m : ℕ} {a : ℝ} (w x : Amounts m) (i : Fin m)
    (ha : 0 ≤ a) (hw : ∀ j, 0 ≤ w j)
    (h : prefixSum w (i.val + 1) ≤ (∑ j, x j) - a / 8) :
    firstAssignment a w x i = w i := by
  let X := ∑ j, x j
  let v := firstCaps a w X
  have hv : ∀ j, 0 ≤ v j := by
    intro j
    change 0 ≤ firstCaps a w X j
    unfold firstCaps
    split <;> linarith [hw j]
  have hvw : ∀ j, v j ≤ w j := by
    intro j
    change firstCaps a w X j ≤ w j
    unfold firstCaps
    split <;> linarith [hw j]
  have hprefix : prefixSum v (i.val + 1) ≤ X := by
    have hle := prefixSum_le_prefixSum hvw (i.val + 1)
    change prefixSum w (i.val + 1) ≤ X - a / 8 at h
    linarith
  change greedy v X i = w i
  rw [greedy_eq_cap_of_prefix_le v X i hv hprefix]
  simp [v, firstCaps, X, h]

theorem firstAssignment_le_half_of_prefix_gt {m : ℕ} (a : ℝ) (w x : Amounts m)
    (i : Fin m) (hw : ∀ j, 0 ≤ w j) (h : (∑ j, x j) - a / 8 < prefixSum w (i.val + 1)) :
    firstAssignment a w x i ≤ w i / 2 := by
  let X := ∑ j, x j
  let v := firstCaps a w X
  have hv : ∀ j, 0 ≤ v j := by
    intro j
    change 0 ≤ firstCaps a w X j
    unfold firstCaps
    split <;> linarith [hw j]
  have hb := (greedy_bounds v X hv i).2
  simpa [v, firstCaps, X, not_le_of_gt h, firstAssignment] using hb

section Large

variable {m : ℕ} (a : ℝ) (w x : Amounts m)

local notation "X" => (∑ j, x j)
local notation "v" => (firstCaps a w X)
local notation "y" => (firstAssignment a w x)

private theorem half_le_caps (hw : ∀ i, 0 ≤ w i) (i : Fin m) : w i / 2 ≤ v i := by
  unfold firstCaps
  split <;> linarith [hw i]

private theorem caps_le_weight (hw : ∀ i, 0 ≤ w i) (i : Fin m) : v i ≤ w i := by
  unfold firstCaps
  split <;> linarith [hw i]

private theorem caps_nonneg (hw : ∀ i, 0 ≤ w i) (i : Fin m) : 0 ≤ v i := by
  have := half_le_caps a w x hw i
  linarith [hw i]

private theorem prefix_lt_limit_of_pos (hw : ∀ i, 0 ≤ w i) {i : Fin m}
    (hi : 0 < y i) : prefixSum v i.val < X := by
  by_contra! h
  have h' : X ≤ prefixSum v (i.val + 1) :=
    h.trans (prefixSum_mono v (caps_nonneg a w x hw) (Nat.le_succ _))
  change 0 < greedy v X i at hi
  rw [greedy, min_eq_left h, min_eq_left h', sub_self] at hi
  exact (lt_irrefl _ hi).elim

private theorem saturated_of_pos_later (hw : ∀ i, 0 ≤ w i) {i j : Fin m}
    (hij : i < j) (hj : 0 < y j) : y i = v i := by
  have hij' : i.val + 1 ≤ j.val := hij
  have h := (prefixSum_mono v (caps_nonneg a w x hw) hij').trans_lt
    (prefix_lt_limit_of_pos a w x hw hj)
  exact greedy_eq_cap_of_prefix_le v X i (caps_nonneg a w x hw) h.le

private theorem cap_eq_half_at_partial (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    {i : Fin m} (hi : y i < w i) : v i = w i / 2 := by
  have h : ¬ prefixSum w (i.val + 1) ≤ X - a / 8 := fun hp =>
    (ne_of_lt hi) (firstAssignment_eq_full w x i ha hw hp)
  simp [firstCaps, h]

private theorem first_partial_prop (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    {i : Fin m} (hi : i ∈ partials w y) : 0 < y i ∧ y i ≤ w i / 2 := by
  have h : 0 < y i ∧ y i < w i := by simpa [partials] using hi
  have hb := (greedy_bounds v X (caps_nonneg a w x hw) i).2
  exact ⟨h.1, hb.trans (cap_eq_half_at_partial a w x ha hw h.2).le⟩

/-- Before the least partial index, every entry is a full weight. -/
private theorem before_first_partial (ha : 0 < a) (hw : ∀ i, a ≤ w i)
    {j : Fin m} (hj : j ∈ partials w y) (hmin : ∀ i ∈ partials w y, j ≤ i)
    {i : Fin m} (hij : i < j) : y i = w i := by
  have hw₀ : ∀ i, 0 ≤ w i := fun i => ha.le.trans (hw i)
  have hj' := (first_partial_prop a w x ha.le hw₀ hj).1
  have hs := saturated_of_pos_later a w x hw₀ hij hj'
  by_cases hc : prefixSum w (i.val + 1) ≤ X - a / 8
  · exact firstAssignment_eq_full w x i ha.le hw₀ hc
  · have hs' : y i = w i / 2 := by simpa [firstCaps, hc] using hs
    have hi₀ : 0 < w i := ha.trans_le (hw i)
    have hm : i ∈ partials w y := by
      simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and, hs']
      constructor <;> linarith
    exact (not_le_of_gt hij (hmin i hm)).elim


theorem firstAssignment_partial_count (ha : 0 < a)
    (hw : ∀ i, a ≤ w i ∧ w i ≤ 2 * a) (hx : Capacitated w x) :
    (partials w y).card ≤ 5 := by
  have hw₀ : ∀ i, 0 ≤ w i := fun i => ha.le.trans (hw i).1
  have hy := firstAssignment_spec a w x hx
  let S := partials w y
  change S.card ≤ 5
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    let k := S.max' hS
    let T := S.erase k
    have hj : j ∈ S := Finset.min'_mem S hS
    have hk : k ∈ S := Finset.max'_mem S hS
    have hjmin : ∀ i ∈ S, j ≤ i := fun i hi => Finset.min'_le S i hi
    have hjlt : y j < w j := (show 0 < y j ∧ y j < w j by simpa [S, partials] using hj).2
    have hkpos := (first_partial_prop a w x ha.le hw₀ hk).1
    have hpref : prefixSum y j.val = prefixSum w j.val := by
      rw [prefixSum_eq_sum_ite y _ j.isLt.le, prefixSum_eq_sum_ite w _ j.isLt.le]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < j.val
      · simp only [ite_eq_left hi]
        exact before_first_partial a w x ha (fun i => (hw i).1) hj hjmin hi
      · simp only [ite_eq_right hi]
    have hhead : X - a / 8 < prefixSum w (j.val + 1) := by
      exact lt_of_not_ge (fun h => (ne_of_lt hjlt) (firstAssignment_eq_full w x j ha.le hw₀ h))
    rw [prefixSum_succ w j.isLt] at hhead
    have hrem : X - prefixSum y j.val < 17 * a / 8 := by
      rw [hpref]
      linarith [(hw j).2]
    let U := Finset.univ.filter (fun i : Fin m => j ≤ i)
    have hTU : T ⊆ U := by
      intro i hi
      have his : i ∈ S := (Finset.mem_erase.mp hi).2
      simp [U, hjmin i his]
    have hsplit : prefixSum y j.val + (∑ i ∈ U, y i) = X := by
      rw [prefixSum_eq_sum_ite y _ j.isLt.le]
      simp only [U, Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← hy.2.1]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < j.val
      · have hni : ¬ j ≤ i := not_le_of_gt hi
        simp [hi, hni]
      · have hji : j ≤ i := le_of_not_gt hi
        simp [hi, hji]
    have hupper : (∑ i ∈ T, y i) < 17 * a / 8 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hTU (fun i _ _ => (hy.1 i).1)
      linarith
    have hlower : (T.card : ℝ) * (a / 2) ≤ ∑ i ∈ T, y i := by
      calc
        _ = ∑ _i ∈ T, a / 2 := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have hmem := Finset.mem_erase.mp hi
          have hik : i < k := lt_of_le_of_ne (Finset.le_max' S i hmem.2) hmem.1
          rw [saturated_of_pos_later a w x hw₀ hik hkpos]
          exact (div_le_div_of_nonneg_right (hw i).1 (by norm_num)).trans
            (half_le_caps a w x hw₀ i)
    have hcard : T.card ≤ 4 := by
      by_contra! hn
      have hc : (5 : ℝ) ≤ T.card := by exact_mod_cast (show 5 ≤ T.card by omega)
      have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ a / 2 by linarith)
      linarith [hupper]
    have heq : T.card + 1 = S.card := Finset.card_erase_add_one hk
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private theorem tiny_is_unsaturated (ha : 0 < a) (hw : ∀ i, a ≤ w i)
    {i : Fin m} (hi : y i < a / 8) : y i < v i := by
  have h := half_le_caps a w x (fun j => ha.le.trans (hw j)) i
  linarith [hw i]

theorem tiny_is_last_positive (ha : 0 < a) (hw : ∀ i, a ≤ w i)
    {i j : Fin m} (hi : y i < a / 8) (hj : 0 < y j) : j ≤ i := by
  exact le_of_not_gt (fun hij => (ne_of_lt (tiny_is_unsaturated a w x ha hw hi))
    (saturated_of_pos_later a w x (fun l => ha.le.trans (hw l)) hij hj))

/-- Saturates at zero on the first index, so the definition is total. -/
def previous {m : ℕ} (i : Fin m) : Fin m := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩

theorem tiny_donor (ha : 0 < a) (hw : ∀ i, a ≤ w i) (hlarge : a / 8 ≤ X)
    {i : Fin m} (hi : 0 < y i ∧ y i < a / 8) :
    previous i < i ∧ y (previous i) = w (previous i) / 2 := by
  have hw₀ : ∀ j, 0 ≤ w j := fun j => ha.le.trans (hw j)
  have h₀ := prefix_lt_limit_of_pos a w x hw₀ hi.1
  have h₁ : X < prefixSum v (i.val + 1) := by
    exact lt_of_not_ge (fun h => (ne_of_lt (tiny_is_unsaturated a w x ha hw hi.2))
      (greedy_eq_cap_of_prefix_le v X i (caps_nonneg a w x hw₀) h))
  have hamount : y i = X - prefixSum v i.val := by
    change greedy v X i = _
    rw [greedy, min_eq_left h₁.le, min_eq_right h₀.le]
  have hprev : X - a / 8 < prefixSum w i.val := by
    have hp := prefixSum_le_prefixSum (caps_le_weight a w x hw₀) i.val
    linarith [hi.2]
  have hip : 0 < i.val := by
    by_contra! hn
    have hz : i.val = 0 := by omega
    rw [hz, prefixSum_zero] at hprev
    linarith
  have hpval : (previous i).val + 1 = i.val := by simp only [previous]; omega
  have hpi : previous i < i := by change i.val - 1 < i.val; omega
  refine ⟨hpi, ?_⟩
  rw [saturated_of_pos_later a w x hw₀ hpi hi.1, firstCaps, hpval,
    ite_eq_right (not_le_of_gt hprev)]

end Large

/-- All positive entries below the reserve threshold (at most one after greedy fill). -/
def tinyEntries {m : ℕ} (a : ℝ) (y : Amounts m) : Finset (Fin m) :=
  Finset.univ.filter fun i => 0 < y i ∧ y i < a / 8

/-- A finite-choice assignment: find the least tiny entry, if any, and transfer
it to its predecessor. Below the reserve threshold use the first agent alone. -/
def roundAssignment {m : ℕ} (a : ℝ) (w x : Amounts m) : Amounts m :=
  if (∑ i, x i) < a / 8 then smallAssignment x else
    let y := firstAssignment a w x
    let T := tinyEntries a y
    if h : T.Nonempty then
      let i := T.min' h
      transfer y (previous i) i
    else y

private theorem partial_cap_of_initial {m : ℕ} (a : ℝ) (w x : Amounts m)
    (ha : 0 < a) (hw : ∀ i, a ≤ w i) {i : Fin m}
    (hi : i ∈ partials w (firstAssignment a w x)) : firstAssignment a w x i ≤ 5 * w i / 8 := by
  have hwi : 0 ≤ w i := ha.le.trans (hw i)
  have hhalf := (first_partial_prop a w x ha.le (fun i => ha.le.trans (hw i)) hi).2
  linarith

theorem roundAssignment_spec {m : ℕ} (a : ℝ) (w x : Amounts m) (ha : 0 < a)
    (hw : ∀ i, a ≤ w i ∧ w i ≤ 2 * a) (hx : Capacitated w x) :
    Rounded a w x (roundAssignment a w x) := by
  by_cases hsmall : (∑ i, x i) < a / 8
  · rw [roundAssignment, ite_eq_left hsmall]
    exact smallAssignment_spec a w x ha (fun i => (hw i).1) hx hsmall
  · rw [roundAssignment, ite_eq_right hsmall]
    let y := firstAssignment a w x
    let T := tinyEntries a y
    change Rounded a w x (if h : T.Nonempty then transfer y (previous (T.min' h)) (T.min' h) else y)
    have hy := firstAssignment_spec a w x hx
    have hcount : (partials w y).card ≤ 6 :=
      (firstAssignment_partial_count a w x ha hw hx).trans (by decide)
    have hcap (i : Fin m) (hi : i ∈ partials w y) : y i ≤ 5 * w i / 8 :=
      partial_cap_of_initial a w x ha (fun j => (hw j).1) hi
    by_cases hT : T.Nonempty
    · rw [dite_eq_left hT]
      let t := T.min' hT
      let u := previous t
      let z := transfer y u t
      change Rounded a w x z
      have ht : 0 < y t ∧ y t < a / 8 := by
        have hm : t ∈ T := Finset.min'_mem T hT
        simpa [T, tinyEntries] using hm
      have hdon : u < t ∧ y u = w u / 2 :=
        tiny_donor a w x ha (fun j => (hw j).1) (le_of_not_gt hsmall) ht
      rcases tinyTail_transfer a w y (u := u) (v := t) ha (hw u).1 hdon.1 hdon.2 ht hy.1 with
        ⟨hzbox, hztotal, hzprefix, hzmin, hzcap, hzero, hfixed, hsubset⟩
      have hdistinct (i : Fin m) (hne : i ≠ t) (hpos : 0 < y i) : a / 8 ≤ y i := by
        by_contra! hlt
        apply hne
        exact le_antisymm
          (tiny_is_last_positive a w x ha (fun j => (hw j).1) ht.2 hpos)
          (tiny_is_last_positive a w x ha (fun j => (hw j).1) hlt ht.1)
      refine ⟨hzbox, hztotal.trans hy.2.1, ?_, (Finset.card_le_card hsubset).trans hcount,
        ?_, ?_, fun he => (hsmall he).elim⟩
      · intro n hn
        exact (hy.2.2 n hn).trans (hzprefix n hn)
      · intro i hi
        by_cases hu : i = u
        · simpa only [hu] using hzcap
        · have ht' : i ≠ t := by
            intro he
            subst i
            have hpos : 0 < z t := (show 0 < z t ∧ z t < w t by simpa [partials] using hi).1
            exact (lt_irrefl _ (hzero ▸ hpos))
          have hz : z i = y i := hfixed i hu ht'
          rw [hz]
          exact hcap i (hsubset hi)
      · intro _ i hi
        by_cases hu : i = u
        · simpa only [hu] using hzmin
        · have ht' : i ≠ t := by
            intro he
            subst i
            exact (lt_irrefl _ (hzero ▸ hi))
          have hz : z i = y i := hfixed i hu ht'
          rw [hz] at hi ⊢
          exact hdistinct i ht' hi
    · rw [dite_eq_right hT]
      refine ⟨hy.1, hy.2.1, hy.2.2, hcount, hcap, ?_, fun he => (hsmall he).elim⟩
      intro _ i hi
      by_contra! hlt
      exact hT ⟨i, by simp [T, tinyEntries, hi, hlt]⟩

theorem round_group {m : ℕ} (a : ℝ) (w x : Amounts m) (ha : 0 < a)
    (hw : ∀ i, a ≤ w i ∧ w i ≤ 2 * a) (hx : Capacitated w x) : ∃ y, Rounded a w x y :=
  ⟨roundAssignment a w x, roundAssignment_spec a w x ha hw hx⟩

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

private theorem measurable_total {x : Ω → Amounts m} (hx : Measurable x) :
    Measurable fun p => ∑ i, x p i :=
  Finset.measurable_sum _ fun _ _ => hx.eval

private theorem measurable_prefixSum {x : Ω → Amounts m} (hx : Measurable x) (n : ℕ) :
    Measurable fun p => prefixSum (x p) n := by
  apply Finset.measurable_sum
  intro j _
  by_cases hj : j < m
  · simpa only [extend, dite_eq_left hj] using (hx.eval (a := ⟨j, hj⟩))
  · simp only [extend, dite_eq_right hj]
    exact measurable_const

private theorem measurable_firstCaps {a X : Ω → ℝ} {w : Ω → Amounts m}
    (ha : Measurable a) (hw : Measurable w) (hX : Measurable X) :
    Measurable fun p => firstCaps (a p) (w p) (X p) := by
  apply Measurable.of_eval
  intro i
  have hwi : Measurable fun p => w p i := hw.eval
  exact Measurable.ite
    (measurableSet_le (measurable_prefixSum hw (i.val + 1)) (hX.sub (ha.div_const 8)))
    hwi (hwi.div_const 2)

private theorem measurable_greedy {v : Ω → Amounts m} {X : Ω → ℝ}
    (hv : Measurable v) (hX : Measurable X) :
    Measurable fun p => greedy (v p) (X p) := by
  apply Measurable.of_eval
  intro i
  exact (hX.min (measurable_prefixSum hv (i.val + 1))).sub
    (hX.min (measurable_prefixSum hv i.val))

private theorem measurable_firstAssignment {a : Ω → ℝ} {w x : Ω → Amounts m}
    (ha : Measurable a) (hw : Measurable w) (hx : Measurable x) :
    Measurable fun p => firstAssignment (a p) (w p) (x p) :=
  measurable_greedy (measurable_firstCaps ha hw (measurable_total hx)) (measurable_total hx)

private theorem measurable_smallAssignment {x : Ω → Amounts m} (hx : Measurable x) :
    Measurable fun p => smallAssignment (x p) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.fun_ite_const (p := i.val = 0) (measurable_total hx) measurable_const

private theorem measurable_transfer {y : Ω → Amounts m} (hy : Measurable y) (u v : Fin m) :
    Measurable fun p => transfer (y p) u v := by
  apply Measurable.of_eval
  intro i
  exact ((hy.eval (a := i)).add
    (Measurable.fun_ite_const (p := i = u) (hy.eval (a := v)) measurable_const)).sub
    (Measurable.fun_ite_const (p := i = v) (hy.eval (a := v)) measurable_const)

private theorem measurableSet_tinyEntries_eq {a : Ω → ℝ} {y : Ω → Amounts m}
    (ha : Measurable a) (hy : Measurable y) (T : Finset (Fin m)) :
    MeasurableSet {p | tinyEntries (a p) (y p) = T} := by
  let B (i : Fin m) : Set Ω := {p | 0 < y p i ∧ y p i < a p / 8}
  have hB (i : Fin m) : MeasurableSet (B i) :=
    (measurableSet_lt measurable_const hy.eval).inter (measurableSet_lt hy.eval (ha.div_const 8))
  have hmem (p : Ω) (i : Fin m) : i ∈ tinyEntries (a p) (y p) ↔ p ∈ B i := by
    simp [tinyEntries, B]
  have heq : {p | tinyEntries (a p) (y p) = T} =
      ⋂ i : Fin m, if i ∈ T then B i else (B i)ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, hmem]
    constructor
    · intro h i
      by_cases hi : i ∈ T
      · simpa [hi] using (h i).mpr hi
      · simpa [hi] using fun hp => hi ((h i).mp hp)
    · intro h i
      by_cases hi : i ∈ T
      · simpa [hi] using h i
      · simpa [hi] using h i
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  split
  · exact hB i
  · exact (hB i).compl

private theorem measurable_select {ι β : Type*} [Countable ι] [MeasurableSpace β]
    (tag : Ω → ι) (branch : ι → Ω → β)
    (htag : ∀ j, MeasurableSet {p | tag p = j}) (hbranch : ∀ j, Measurable (branch j)) :
    Measurable fun p => branch (tag p) p := by
  intro s hs
  have heq : (fun p => branch (tag p) p) ⁻¹' s =
      ⋃ j, {p | tag p = j} ∩ (branch j) ⁻¹' s := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨tag p, rfl, hp⟩
    · rintro ⟨j, hj, hp⟩
      rwa [hj]
  rw [heq]
  exact MeasurableSet.iUnion fun j => (htag j).inter (hbranch j hs)

private theorem measurable_roundAssignment_apply {a : Ω → ℝ} {w x : Ω → Amounts m}
    (ha : Measurable a) (hw : Measurable w) (hx : Measurable x) :
    Measurable fun p => roundAssignment (a p) (w p) (x p) := by
  let y := fun p => firstAssignment (a p) (w p) (x p)
  have hy : Measurable y := measurable_firstAssignment ha hw hx
  have hsmall := measurableSet_lt (measurable_total hx) (ha.div_const 8)
  apply Measurable.ite hsmall (measurable_smallAssignment hx)
  let branch (T : Finset (Fin m)) (p : Ω) :=
    if h : T.Nonempty then transfer (y p) (previous (T.min' h)) (T.min' h) else y p
  change Measurable (fun p => branch (tinyEntries (a p) (y p)) p)
  apply measurable_select _ _ (measurableSet_tinyEntries_eq ha hy)
  intro T
  by_cases h : T.Nonempty
  · simpa only [branch, dite_eq_left h] using measurable_transfer hy (previous (T.min' h)) (T.min' h)
  · simpa only [branch, dite_eq_right h] using hy

end Measurable

/-- Joint measurability at fixed arity, including inputs outside the rounding hypotheses. -/
theorem measurable_roundAssignment (m : ℕ) :
    Measurable (fun p : ℝ × Amounts m × Amounts m => roundAssignment p.1 p.2.1 p.2.2) :=
  measurable_roundAssignment_apply measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)

end FairDivision.Cake.Rounding
