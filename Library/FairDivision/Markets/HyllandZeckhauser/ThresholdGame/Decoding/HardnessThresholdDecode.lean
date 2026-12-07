import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGateSoundness

/-!
# Decode a threshold-graph solution into a Pure-Circuit solution

This module handles the local real-valued implications. A later module will
obtain each `thresholdStep` premise from the exact incoming neighborhoods of
the concrete graph and then apply these gate lemmas pointwise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Values below the low threshold decode to `zero`, values above the high
threshold decode to `one`, and the remaining band decodes to `garbage`. -/
noncomputable def thresholdDecode (κ x : ℝ) : PureValue :=
  if x ≤ κ then .zero else if 1 - κ ≤ x then .one else .garbage

theorem thresholdDecode_eq_zero_iff (κ x : ℝ) :
    thresholdDecode κ x = .zero ↔ x ≤ κ := by
  by_cases hlow : x ≤ κ
  · simp [thresholdDecode, hlow]
  · by_cases hhigh : 1 - κ ≤ x
    · simp [thresholdDecode, hlow, hhigh]
    · simp [thresholdDecode, hlow, hhigh]

theorem thresholdDecode_eq_one_iff (κ x : ℝ) :
    thresholdDecode κ x = .one ↔ κ < x ∧ 1 - κ ≤ x := by
  constructor
  · intro hx
    by_cases hlow : x ≤ κ
    · simp [thresholdDecode, hlow] at hx
    · by_cases hhigh : 1 - κ ≤ x
      · exact ⟨lt_of_not_ge hlow, hhigh⟩
      · simp [thresholdDecode, hlow, hhigh] at hx
  · rintro ⟨hlow, hhigh⟩
    have hnot : ¬ x ≤ κ := not_le.mpr hlow
    simp [thresholdDecode, hnot, hhigh]

theorem thresholdDecode_eq_garbage_iff (κ x : ℝ) :
    thresholdDecode κ x = .garbage ↔ thresholdGarbage κ x := by
  constructor
  · intro hx
    by_cases hlow : x ≤ κ
    · simp [thresholdDecode, hlow] at hx
    · by_cases hhigh : 1 - κ ≤ x
      · simp [thresholdDecode, hlow, hhigh] at hx
      · exact ⟨lt_of_not_ge hlow, lt_of_not_ge hhigh⟩
  · intro hx
    change κ < x ∧ x < 1 - κ at hx
    have hlow : ¬ x ≤ κ := not_le.mpr hx.1
    have hhigh : ¬ 1 - κ ≤ x := not_le.mpr hx.2
    simp [thresholdDecode, hlow, hhigh]

theorem thresholdDecode_one_of_high {κ x : ℝ}
    (hκ : κ < 1 / 6) (hx : 1 - κ ≤ x) :
    thresholdDecode κ x = .one := by
  apply (thresholdDecode_eq_one_iff κ x).2
  constructor <;> linarith

/-- A one-input threshold step implements the Pure-Circuit NOT gate. -/
theorem thresholdDecode_not_sound {κ u v : ℝ}
    (hκ : κ < 1 / 6) (hstep : thresholdStep κ u v) :
    (thresholdDecode κ u = .zero → thresholdDecode κ v = .one) ∧
    (thresholdDecode κ u = .one → thresholdDecode κ v = .zero) := by
  constructor
  · intro hu
    have huLow : u ≤ κ := (thresholdDecode_eq_zero_iff κ u).1 hu
    exact thresholdDecode_one_of_high hκ
      (thresholdStep_high_of_low hκ hstep huLow)
  · intro hu
    have huHigh : 1 - κ ≤ u :=
      ((thresholdDecode_eq_one_iff κ u).1 hu).2
    exact (thresholdDecode_eq_zero_iff κ v).2
      (thresholdStep_low_of_high hκ hstep huHigh)

/-- A two-input threshold step implements robust Pure-Circuit NOR. -/
theorem thresholdDecode_nor_sound {κ u v w : ℝ}
    (hκ : κ < 1 / 6) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hstep : thresholdStep κ (u + v) w) :
    (thresholdDecode κ u = .zero →
      thresholdDecode κ v = .zero → thresholdDecode κ w = .one) ∧
    (thresholdDecode κ u = .one ∨ thresholdDecode κ v = .one →
      thresholdDecode κ w = .zero) := by
  constructor
  · intro huZero hvZero
    have huLow : u ≤ κ := (thresholdDecode_eq_zero_iff κ u).1 huZero
    have hvLow : v ≤ κ := (thresholdDecode_eq_zero_iff κ v).1 hvZero
    exact thresholdDecode_one_of_high hκ
      (thresholdStep_nor_high_of_lows hκ hstep huLow hvLow)
  · intro hOne
    apply (thresholdDecode_eq_zero_iff κ w).2
    rcases hOne with huOne | hvOne
    · have huHigh : 1 - κ ≤ u :=
        ((thresholdDecode_eq_one_iff κ u).1 huOne).2
      exact thresholdStep_nor_low_of_high_left hκ hstep huHigh hv
    · have hvHigh : 1 - κ ≤ v :=
        ((thresholdDecode_eq_one_iff κ v).1 hvOne).2
      exact thresholdStep_nor_low_of_high_right hκ hstep hu hvHigh

/-- The four-auxiliary threshold path implements Pure-Circuit PURIFY. -/
theorem thresholdDecode_purify_sound {κ u a b d w c v : ℝ}
    (hκ : κ < 1 / 6)
    (hua : thresholdStep κ u a)
    (hab : thresholdStep κ a b)
    (hbd : thresholdStep κ b d)
    (hdw : thresholdStep κ d w)
    (hubc : thresholdStep κ (u + b) c)
    (hcv : thresholdStep κ c v) :
    ((thresholdDecode κ v).IsPure ∨ (thresholdDecode κ w).IsPure) ∧
    (thresholdDecode κ u = .zero →
      thresholdDecode κ v = .zero ∧ thresholdDecode κ w = .zero) ∧
    (thresholdDecode κ u = .one →
      thresholdDecode κ v = .one ∧ thresholdDecode κ w = .one) := by
  have hs := thresholdPurify_sound hκ hua hab hbd hdw hubc hcv
  refine ⟨?_, ?_, ?_⟩
  · cases hw : thresholdDecode κ w with
    | zero => exact Or.inr (Or.inl rfl)
    | one => exact Or.inr (Or.inr rfl)
    | garbage =>
        have hwGarbage : thresholdGarbage κ w :=
          (thresholdDecode_eq_garbage_iff κ w).1 hw
        exact Or.inl (Or.inr
          (thresholdDecode_one_of_high hκ (hs.2.2 hwGarbage)))
  · intro hu
    have huLow : u ≤ κ := (thresholdDecode_eq_zero_iff κ u).1 hu
    obtain ⟨hvLow, hwLow⟩ := hs.1 huLow
    exact ⟨(thresholdDecode_eq_zero_iff κ v).2 hvLow,
      (thresholdDecode_eq_zero_iff κ w).2 hwLow⟩
  · intro hu
    have huHigh : 1 - κ ≤ u :=
      ((thresholdDecode_eq_one_iff κ u).1 hu).2
    obtain ⟨hvHigh, hwHigh⟩ := hs.2.1 huHigh
    exact ⟨thresholdDecode_one_of_high hκ hvHigh,
      thresholdDecode_one_of_high hκ hwHigh⟩

end FairDivision.FE.Hardness
