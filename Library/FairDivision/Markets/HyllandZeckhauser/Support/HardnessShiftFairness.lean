import FairDivision.Markets.Matching.HardnessMatchingBasics

/-!
# Shifting the robust matching market to goods and chores

The manuscript shifts each unit-mass source bundle by a constant. The next
lemmas prove the quantitative passage from multiplicative goods or chores
fairness to additive envy in the source market. Efficiency invariance is in
`HardnessMatchingBasics`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The two positive value levels used in the divisible-goods reduction. -/
def goodsShift {A : ℕ} (w : Fin A → Fin A → ℝ) : Fin A → Fin A → ℝ :=
  fun i g => w i g + 1

/-- The nonnegative cost table used in the divisible-chores reduction. -/
def choresCost {A : ℕ} (w : Fin A → Fin A → ℝ) : Fin A → Fin A → ℝ :=
  fun i g => 2 - w i g

/-- Multiplicative envy-freeness of the shifted goods. -/
def GoodsApproxEF {A : ℕ} (ε : ℝ)
    (w x : Fin A → Fin A → ℝ) : Prop :=
  ∀ i j : Fin A,
    crossValue (goodsShift w) x i j ≤
      (1 + ε) * crossValue (goodsShift w) x i i

/-- Multiplicative envy-freeness of the shifted chores, expressed with
nonnegative costs. -/
def ChoresApproxEF {A : ℕ} (ε : ℝ)
    (w x : Fin A → Fin A → ℝ) : Prop :=
  ∀ i j : Fin A,
    crossValue (choresCost w) x i i ≤
      (1 + ε) * crossValue (choresCost w) x i j

/-- Source values in `[0,1]` give every unit-mass fractional bundle value
in `[0,1]`. -/
theorem crossValue_unit_interval {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x) (i j : Fin A) :
    0 ≤ crossValue w x i j ∧ crossValue w x i j ≤ 1 := by
  constructor
  · unfold crossValue
    exact Finset.sum_nonneg (fun g _ => mul_nonneg (hx.1 j g) (hw i g).1)
  · unfold crossValue
    calc
      (∑ g : Fin A, x j g * w i g) ≤ ∑ g : Fin A, x j g := by
        apply Finset.sum_le_sum
        intro g _
        nlinarith [mul_nonneg (hx.1 j g) (sub_nonneg.mpr (hw i g).2)]
      _ = 1 := hx.2.1 j

/-- For any unit-mass bundle, shifted goods have value `1+w`. -/
theorem crossValue_goodsShift {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (hrow : ∀ j, ∑ g : Fin A, x j g = 1) (i j : Fin A) :
    crossValue (goodsShift w) x i j = 1 + crossValue w x i j := by
  unfold goodsShift
  rw [crossValue_add_const w x i j 1 (hrow j)]
  ring

/-- For any unit-mass bundle, shifted chores cost `2-w`. -/
theorem crossValue_choresCost {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (hrow : ∀ j, ∑ g : Fin A, x j g = 1) (i j : Fin A) :
    crossValue (choresCost w) x i j = 2 - crossValue w x i j := by
  unfold choresCost crossValue
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hrow j]
  ring

/-- Approximate EF of shifted goods implies the manuscript's additive envy
bound `2ε` for the source utility table. -/
theorem additiveEF_of_goodsApproxEF {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x)
    (hfair : GoodsApproxEF ε w x) :
    AdditiveEF (2 * ε) w x := by
  intro i j
  have hbound := (crossValue_unit_interval w x hw hx i i).2
  have h := hfair i j
  rw [crossValue_goodsShift w x hx.2.1 i j,
    crossValue_goodsShift w x hx.2.1 i i] at h
  have herr : 0 ≤ ε * (1 - crossValue w x i i) :=
    mul_nonneg hε (sub_nonneg.mpr hbound)
  nlinarith

/-- Approximate EF of shifted chores gives the same source envy bound. -/
theorem additiveEF_of_choresApproxEF {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x)
    (hfair : ChoresApproxEF ε w x) :
    AdditiveEF (2 * ε) w x := by
  intro i j
  have hnonneg := (crossValue_unit_interval w x hw hx i j).1
  have h := hfair i j
  rw [crossValue_choresCost w x hx.2.1 i i,
    crossValue_choresCost w x hx.2.1 i j] at h
  have herr : 0 ≤ ε * crossValue w x i j := mul_nonneg hε hnonneg
  nlinarith

end FairDivision.FE.Hardness
