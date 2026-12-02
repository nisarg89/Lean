import FairDivision.Cake.Allocation.Rounding
import Mathlib.Tactic.Ring

/-! Finite greedy optimization on one already ordered candidate list. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.CellOptimization

open Rounding
open scoped BigOperators

/-- Greedy spends its budget unless it exhausts the available capacity. -/
theorem greedy_total_eq_min {m : ℕ} (cap : Amounts m) {T : ℝ} (hT : 0 ≤ T) :
    (∑ i, greedy cap T i) = min T (∑ i, cap i) := by
  simpa only [prefixSum_total] using prefixSum_greedy cap hT m le_rfl

/-- The fixed-fill greedy assignment dominates every feasible prefix. -/
theorem greedy_prefix_optimal {m : ℕ} (cap x c : Amounts m) (T : ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ cap i) (hfill : (∑ i, x i) = T) :
    let y := greedy cap T
    (∀ i, 0 ≤ y i ∧ y i ≤ cap i) ∧ (∑ i, y i) = T ∧
    (∀ t ≤ m, prefixSum x t ≤ prefixSum y t) ∧
    (Monotone c → (∑ i, c i * y i) ≤ ∑ i, c i * x i) ∧
    (Antitone c → (∑ i, c i * x i) ≤ ∑ i, c i * y i) := by
  have hT : 0 ≤ T := hfill ▸ Finset.sum_nonneg (fun i _ => (hx i).1)
  have hcap : ∀ i, 0 ≤ cap i := fun i => (hx i).1.trans (hx i).2
  have hTcap : T ≤ ∑ i, cap i := hfill ▸ Finset.sum_le_sum (fun i _ => (hx i).2)
  have htotal : (∑ i, greedy cap T i) = T :=
    (greedy_total_eq_min cap hT).trans (min_eq_left hTcap)
  have hprefix (t : ℕ) (ht : t ≤ m) : prefixSum x t ≤ prefixSum (greedy cap T) t := by
    rw [prefixSum_greedy cap hT t ht]
    have hbound : prefixSum x t ≤ T := by
      simpa only [prefixSum_total, hfill] using prefixSum_mono x (fun i => (hx i).1) ht
    exact le_min hbound (prefixSum_le_prefixSum (fun i => (hx i).2) t)
  exact ⟨greedy_bounds cap T hcap, htotal, hprefix,
    dot_of_prefix x (greedy cap T) c (htotal.trans hfill.symm) hprefix⟩

/-- The coordinate form used by a sequential greedy implementation. -/
theorem greedy_eq_cap_remaining {m : ℕ} (cap : Amounts m) (hcap : ∀ i, 0 ≤ cap i)
    (T : ℝ) (i : Fin m) :
    greedy cap T i = min (cap i) (max 0 (T - prefixSum cap i.val)) := by
  rw [greedy, prefixSum_succ cap i.isLt]
  let p := prefixSum cap i.val
  change min T (p+cap i) - min T p = min (cap i) (max 0 (T-p))
  by_cases hp : T ≤ p
  · have he := hp.trans (le_add_of_nonneg_right (hcap i))
    rw [min_eq_left he, min_eq_left hp, sub_self, max_eq_left (sub_nonpos.mpr hp),
      min_eq_right (hcap i)]
  · have hp' : p ≤ T := le_of_not_ge hp
    rw [min_eq_right hp', max_eq_right (sub_nonneg.mpr hp')]
    by_cases h : p+cap i ≤ T
    · rw [min_eq_right h, min_eq_left (by linarith : cap i ≤ T-p)]
      ring
    · rw [min_eq_left (le_of_not_ge h), min_eq_right (by linarith : T-p ≤ cap i)]

theorem greedy_mono_fill {m : ℕ} (cap : Amounts m) (hcap : ∀ i, 0 ≤ cap i) (i : Fin m) :
    Monotone (fun T => greedy cap T i) := by
  intro T U h
  change greedy cap T i ≤ greedy cap U i
  rw [greedy_eq_cap_remaining cap hcap T i, greedy_eq_cap_remaining cap hcap U i]
  exact min_le_min_left _ (max_le_max le_rfl (sub_le_sub_right h _))

section Goods

/-- Charge capacity `u/e` is zero at a zero-value entry. The admissible
comparison assignments below also give such entries zero amount. -/
def goodsAmounts {m : ℕ} (u e : Amounts m) (Γ : ℝ) : Amounts m :=
  fun i => e i * greedy (fun j => u j / e j) Γ i

private theorem mul_div_cancel_nonzero (e z : ℝ) (he : e ≠ 0) : e * (z/e) = z := by
  rw [mul_comm, div_mul_cancel₀ _ he]

theorem goods_amounts_feasible {m : ℕ} (u e : Amounts m) (Γ : ℝ)
    (hΓ : 0 ≤ Γ) (hu : ∀ i, 0 ≤ u i) (he : ∀ i, 0 ≤ e i) :
    let y := goodsAmounts u e Γ
    (∀ i, 0 ≤ y i ∧ y i ≤ u i) ∧
    (∀ i, e i = 0 → y i = 0) ∧ (∑ i, y i / e i) ≤ Γ := by
  let cap : Amounts m := fun j => u j / e j
  let q := greedy cap Γ
  have hcap (i : Fin m) : 0 ≤ cap i := div_nonneg (hu i) (he i)
  have hq := greedy_bounds cap Γ hcap
  refine ⟨fun i => ⟨mul_nonneg (he i) (hq i).1, ?_⟩, ?_, ?_⟩
  · change e i * q i ≤ u i
    by_cases hz : e i = 0
    · simpa [hz] using hu i
    · calc
        _ ≤ e i * cap i := mul_le_mul_of_nonneg_left (hq i).2 (he i)
        _ = _ := mul_div_cancel_nonzero _ _ hz
  · intro i hz
    simp [goodsAmounts, hz]
  · calc
      (∑ i, goodsAmounts u e Γ i / e i) ≤ ∑ i, q i := by
        apply Finset.sum_le_sum
        intro i _
        change e i * q i / e i ≤ q i
        by_cases hz : e i = 0
        · simpa [hz] using (hq i).1
        · rw [mul_comm, mul_div_cancel_right₀ _ hz]
      _ ≤ Γ := (greedy_total_eq_min cap hΓ).le.trans (min_le_left _ _)

/-- With descending recorded values, greedy maximizes the total amount even
against a comparison assignment that spends strictly less charge. -/
theorem goods_cell_optimal {m : ℕ} (u e x : Amounts m) (Γ : ℝ)
    (he : ∀ i, 0 ≤ e i) (horder : Antitone e)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ u i) (hzero : ∀ i, e i = 0 → x i = 0)
    (hcharge : (∑ i, x i / e i) ≤ Γ) :
    (∑ i, x i) ≤ ∑ i, goodsAmounts u e Γ i := by
  let cap : Amounts m := fun i => u i / e i
  let q : Amounts m := fun i => x i / e i
  let T := ∑ i, q i
  have hcap (i : Fin m) : 0 ≤ cap i := div_nonneg ((hx i).1.trans (hx i).2) (he i)
  have hq (i : Fin m) : 0 ≤ q i ∧ q i ≤ cap i :=
    ⟨div_nonneg (hx i).1 (he i), div_le_div_of_nonneg_right (hx i).2 (he i)⟩
  have hopt := greedy_prefix_optimal cap q e T hq rfl
  calc
    _ = ∑ i, e i * q i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz : e i = 0
      · simp [hz, hzero i hz]
      · exact (mul_div_cancel_nonzero _ _ hz).symm
    _ ≤ ∑ i, e i * greedy cap T i := hopt.2.2.2.2 horder
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (greedy_mono_fill cap hcap i hcharge) (he i)

end Goods

section Burnt

/-- A zero-cost candidate can cover the entire target; it is not assigned
`u/0 = 0` work capacity. -/
def burntWorkCaps {m : ℕ} (u c : Amounts m) (Γ : ℝ) : Amounts m :=
  fun i => if c i = 0 then Γ else u i / c i

def burntWork {m : ℕ} (u c : Amounts m) (Γ : ℝ) : Amounts m :=
  greedy (burntWorkCaps u c Γ) Γ

def WorkFeasible {m : ℕ} (u c : Amounts m) (Γ : ℝ) (x : Amounts m) : Prop :=
  (∀ i, 0 ≤ x i ∧ c i * x i ≤ u i) ∧ (∑ i, x i) = Γ

/-- With ascending recorded costs, greedily filling work attains the target
whenever it is feasible and minimizes total cost. -/
theorem burnt_cell_optimal {m : ℕ} (u c x : Amounts m) (Γ : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, 0 ≤ c i) (horder : Monotone c)
    (hx : WorkFeasible u c Γ x) :
    WorkFeasible u c Γ (burntWork u c Γ) ∧
      (∑ i, c i * burntWork u c Γ i) ≤ ∑ i, c i * x i := by
  let cap := burntWorkCaps u c Γ
  have hbox (i : Fin m) : 0 ≤ x i ∧ x i ≤ cap i := by
    refine ⟨(hx.1 i).1, ?_⟩
    change x i ≤ if c i = 0 then Γ else u i / c i
    by_cases hz : c i = 0
    · rw [ite_eq_left hz, ← hx.2]
      exact Finset.single_le_sum (fun j _ => (hx.1 j).1) (Finset.mem_univ i)
    · rw [ite_eq_right hz]
      exact (le_div_iff₀ (lt_of_le_of_ne (hc i) (Ne.symm hz))).2 (by simpa [mul_comm] using (hx.1 i).2)
  have hopt := greedy_prefix_optimal cap x c Γ hbox hx.2
  refine ⟨⟨fun i => ⟨(hopt.1 i).1, ?_⟩, hopt.2.1⟩, hopt.2.2.2.1 horder⟩
  by_cases hz : c i = 0
  · simpa [hz] using hu i
  · have hcap : burntWork u c Γ i ≤ u i / c i := by
      simpa only [burntWork, cap, burntWorkCaps, ite_eq_right hz] using (hopt.1 i).2
    have hh := (le_div_iff₀ (lt_of_le_of_ne (hc i) (Ne.symm hz))).mp hcap
    simpa [mul_comm] using hh

theorem burnt_zero_cost {m : ℕ} (u c : Amounts m) (Γ : ℝ) (j : Fin m)
    (hΓ : 0 ≤ Γ) (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, 0 ≤ c i) (horder : Monotone c)
    (hj : c j = 0) :
    WorkFeasible u c Γ (burntWork u c Γ) ∧ (∑ i, c i * burntWork u c Γ i) = 0 := by
  let x : Amounts m := fun i => if i = j then Γ else 0
  have hprod (i : Fin m) : c i * x i = 0 := by
    by_cases hi : i = j <;> simp [x, hi, hj]
  have hx : WorkFeasible u c Γ x := by
    refine ⟨fun i => ⟨?_, (hprod i).trans_le (hu i)⟩, by simp [x]⟩
    change 0 ≤ if i = j then Γ else 0
    by_cases hi : i = j <;> simp [hi, hΓ]
  obtain ⟨hfeas, hmin⟩ := burnt_cell_optimal u c x Γ hu hc horder hx
  refine ⟨hfeas, le_antisymm ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hfeas.1 i).1)⟩
  simpa [hprod] using hmin

end Burnt

/-- Reverse-order trimming is greedy prefix fill with the old amounts as caps.
It cannot increase the charge on any sublist. -/
theorem trim_amounts {m : ℕ} (x e : Amounts m) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, 0 ≤ x i) (he : ∀ i, 0 ≤ e i) (hfill : Γ ≤ ∑ i, x i) :
    let y := greedy x Γ
    (∀ i, 0 ≤ y i ∧ y i ≤ x i) ∧ (∑ i, y i) = Γ ∧
      ∀ s : Finset (Fin m), (∑ i ∈ s, y i / e i) ≤ ∑ i ∈ s, x i / e i := by
  have hb := greedy_bounds x Γ hx
  refine ⟨hb, (greedy_total_eq_min x hΓ).trans (min_eq_left hfill), fun s => ?_⟩
  exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (hb i).2 (he i)

/-- Forward-order top-up fills the residual capacities without decreasing any entry. -/
def topUp {m : ℕ} (u x : Amounts m) (Γ : ℝ) : Amounts m :=
  fun i => x i + greedy (fun j => u j - x j) (Γ - ∑ j, x j) i

theorem topUp_spec {m : ℕ} (u x : Amounts m) (Γ : ℝ)
    (hx : ∀ i, x i ≤ u i) (hlo : (∑ i, x i) ≤ Γ) (hhi : Γ ≤ ∑ i, u i) :
    (∀ i, x i ≤ topUp u x Γ i ∧ topUp u x Γ i ≤ u i) ∧ (∑ i, topUp u x Γ i) = Γ := by
  let cap : Amounts m := fun j => u j - x j
  let T := Γ - ∑ j, x j
  have hcap (i : Fin m) : 0 ≤ cap i := sub_nonneg.mpr (hx i)
  have hT : 0 ≤ T := sub_nonneg.mpr hlo
  have hfill : T ≤ ∑ i, cap i := by
    simp only [T, cap, Finset.sum_sub_distrib]
    exact sub_le_sub_right hhi _
  have hb := greedy_bounds cap T hcap
  refine ⟨fun i => ?_, ?_⟩
  · change x i ≤ x i + greedy cap T i ∧ x i + greedy cap T i ≤ u i
    have hi := hb i
    change 0 ≤ greedy cap T i ∧ greedy cap T i ≤ u i - x i at hi
    constructor <;> linarith [hi.1, hi.2]
  · have htot := (greedy_total_eq_min cap hT).trans (min_eq_left hfill)
    change (∑ i : Fin m, (x i + greedy cap T i)) = Γ
    rw [Finset.sum_add_distrib, htot]
    unfold T
    ring

end FairDivision.Cake.CellOptimization
