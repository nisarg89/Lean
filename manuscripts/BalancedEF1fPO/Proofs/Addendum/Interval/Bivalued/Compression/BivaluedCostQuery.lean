import ArithmeticPrograms.RAM.RationalHeight

/-! Bounded-height scalar comparisons for signed normalized two-level rows. -/
set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedCostQuery

open EF1FPO.V5RamSize

def effectiveGap (low high : ℚ) : ℚ := if low < high then high - low else 1

def left (x X y Y k : ℚ) : ℚ := (x + k * effectiveGap x X) * effectiveGap y Y

def right (x X y : ℚ) : ℚ := y * effectiveGap x X

theorem comparison (x X y Y k : ℚ) :
    (left x X y Y k ≤ right x X y ↔ x / effectiveGap x X + k ≤ y / effectiveGap y Y) ∧
    (left x X y Y k < right x X y ↔ x / effectiveGap x X + k < y / effectiveGap y Y) := by
  have pos (a b : ℚ) : 0 < effectiveGap a b := by
    unfold effectiveGap
    split <;> linarith
  have h := pos x X
  have j := pos y Y
  have combine : x / effectiveGap x X + k = (x + k * effectiveGap x X) / effectiveGap x X := by
    field_simp
  rw [combine, div_le_div_iff₀ h j, div_lt_div_iff₀ h j]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem heights {H : ℕ} {x X y Y k : ℚ} (hx : Height H x) (hX : Height H X)
    (hy : Height H y) (hY : Height H Y) (hk : Height H k) :
    let d := effectiveGap x X
    let e := effectiveGap y Y
    let B := 8 * (H + 1)
    Height B d ∧ Height B e ∧ Height B (k * d) ∧ Height B (x + k*d) ∧
      Height B (left x X y Y k) ∧ Height B (right x X y) := by
  have gapHeight {a b : ℚ} (ha : Height H a) (hb : Height H b) :
      Height (H + H + 1) (effectiveGap a b) := by
    unfold effectiveGap
    split
    · exact hb.sub ha
    · exact (show Height 0 1 by unfold Height; decide).mono (Nat.zero_le _)
  have hd := gapHeight hx hX
  have he := gapHeight hy hY
  have hm := hk.mul hd
  have ha := hx.add hm
  exact ⟨hd.mono (by omega), he.mono (by omega), hm.mono (by omega), ha.mono (by omega),
    (ha.mul he).mono (by omega), (hy.mul hd).mono (by omega)⟩

end FairDivision.FE.MixedManna.Interval.BivaluedCostQuery
