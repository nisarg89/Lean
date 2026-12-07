import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local threshold-game gadgets for Pure-Circuit

This isolates the real inequalities behind DFHM24 Theorem 4.23. The PURIFY
path has four auxiliary vertices: `a`, `b`, an unlabeled intermediate vertex
called `d` here, and `c`. The directed edges are `u→a→b→d→w`, `u→c`, and
`b→c→v`. Figure 2, rather than the extracted PDF text, is decisive for the
unlabeled `d` vertex. No graph encoding or polynomial-time claim occurs here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The threshold condition at a vertex with a specified incoming sum. -/
def thresholdStep (κ input output : ℝ) : Prop :=
  (1 / 2 + κ < input → output ≤ κ) ∧
  (input < 1 / 2 - κ → 1 - κ ≤ output)

/-- A value in the open undecided interval. -/
def thresholdGarbage (κ x : ℝ) : Prop :=
  κ < x ∧ x < 1 - κ

theorem thresholdStep_high_of_low {κ x y : ℝ}
    (hκ : κ < 1 / 6) (h : thresholdStep κ x y) (hx : x ≤ κ) :
    1 - κ ≤ y := by
  apply h.2
  linarith

theorem thresholdStep_low_of_high {κ x y : ℝ}
    (hκ : κ < 1 / 6) (h : thresholdStep κ x y)
    (hx : 1 - κ ≤ x) : y ≤ κ := by
  apply h.1
  linarith

theorem thresholdStep_band_of_garbage {κ x y : ℝ}
    (h : thresholdStep κ x y) (hy : thresholdGarbage κ y) :
    1 / 2 - κ ≤ x ∧ x ≤ 1 / 2 + κ := by
  constructor
  · by_contra hx
    have hx' : x < 1 / 2 - κ := lt_of_not_ge hx
    have := h.2 hx'
    exact (not_lt_of_ge this) hy.2
  · by_contra hx
    have hx' : 1 / 2 + κ < x := lt_of_not_ge hx
    have := h.1 hx'
    exact (not_lt_of_ge this) hy.1

theorem thresholdStep_nor_high_of_lows {κ x y z : ℝ}
    (hκ : κ < 1 / 6) (h : thresholdStep κ (x + y) z)
    (hx : x ≤ κ) (hy : y ≤ κ) :
    1 - κ ≤ z := by
  apply h.2
  linarith

theorem thresholdStep_nor_low_of_high_left {κ x y z : ℝ}
    (hκ : κ < 1 / 6) (h : thresholdStep κ (x + y) z)
    (hx : 1 - κ ≤ x) (hy : 0 ≤ y) :
    z ≤ κ := by
  apply h.1
  linarith

theorem thresholdStep_nor_low_of_high_right {κ x y z : ℝ}
    (hκ : κ < 1 / 6) (h : thresholdStep κ (x + y) z)
    (hx : 0 ≤ x) (hy : 1 - κ ≤ y) :
    z ≤ κ := by
  apply h.1
  linarith

/-- The exact six vertex conditions induced by the four-auxiliary PURIFY
figure. The final conclusion is stronger than the required one-pure-output
condition: if `w` is undecided, `v` must encode `one`. -/
theorem thresholdPurify_sound {κ u a b d w c v : ℝ}
    (hκ : κ < 1 / 6)
    (hua : thresholdStep κ u a)
    (hab : thresholdStep κ a b)
    (hbd : thresholdStep κ b d)
    (hdw : thresholdStep κ d w)
    (hubc : thresholdStep κ (u + b) c)
    (hcv : thresholdStep κ c v) :
    (u ≤ κ → v ≤ κ ∧ w ≤ κ) ∧
    (1 - κ ≤ u → 1 - κ ≤ v ∧ 1 - κ ≤ w) ∧
    (thresholdGarbage κ w → 1 - κ ≤ v) := by
  constructor
  · intro hu
    have ha := thresholdStep_high_of_low hκ hua hu
    have hb := thresholdStep_low_of_high hκ hab ha
    have hd := thresholdStep_high_of_low hκ hbd hb
    have hw := thresholdStep_low_of_high hκ hdw hd
    have hc := thresholdStep_nor_high_of_lows hκ hubc hu hb
    have hv := thresholdStep_low_of_high hκ hcv hc
    exact ⟨hv, hw⟩
  constructor
  · intro hu
    have ha := thresholdStep_low_of_high hκ hua hu
    have hb := thresholdStep_high_of_low hκ hab ha
    have hd := thresholdStep_low_of_high hκ hbd hb
    have hw := thresholdStep_high_of_low hκ hdw hd
    have hsum : 1 / 2 + κ < u + b := by linarith
    have hc := hubc.1 hsum
    have hv := thresholdStep_high_of_low hκ hcv hc
    exact ⟨hv, hw⟩
  · intro hw
    have hdBand := thresholdStep_band_of_garbage hdw hw
    have hdGarbage : thresholdGarbage κ d := by
      change κ < d ∧ d < 1 - κ
      constructor <;> linarith
    have hbBand := thresholdStep_band_of_garbage hbd hdGarbage
    have hbGarbage : thresholdGarbage κ b := by
      change κ < b ∧ b < 1 - κ
      constructor <;> linarith
    have haBand := thresholdStep_band_of_garbage hab hbGarbage
    have haGarbage : thresholdGarbage κ a := by
      change κ < a ∧ a < 1 - κ
      constructor <;> linarith
    have huBand := thresholdStep_band_of_garbage hua haGarbage
    have hsum : 1 / 2 + κ < u + b := by linarith
    have hc := hubc.1 hsum
    exact thresholdStep_high_of_low hκ hcv hc

/-- Every vertex of an isolated directed cycle can take value `1/2`.
This supplies a rational value for unused fixed-size gadget slots. -/
theorem thresholdStep_midpoint (κ : ℝ) (hκ : 0 ≤ κ) :
    thresholdStep κ (1 / 2) (1 / 2) := by
  constructor
  · intro h
    exfalso
    linarith
  · intro h
    exfalso
    linarith

/-- The fixed FE source tolerance lies below the DFHM24 gadget threshold. -/
theorem thresholdTolerance_real_lt_one_sixth :
    ((thresholdTolerance : ℚ) : ℝ) < 1 / 6 := by
  norm_num [thresholdTolerance]

end FairDivision.FE.Hardness
