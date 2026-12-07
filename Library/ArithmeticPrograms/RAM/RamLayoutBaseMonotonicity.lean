import Lax109476Proofs.RamTransfer

/-!
# Monotone value bases for an existing RAM layout

This is the common layout argument used by literal-frame and numerical
program adapters. The selected-minor producer keeps its original theorem
name as a compatibility alias to this single proof.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RamLayoutBaseMonotonicity

/-- A smaller numerical base fits whenever the power-of-two base fits. -/
theorem fits_of_base_le_pow
    (L : Lax808846Proofs.Compile.Layout)
    (B v w : ℕ)
    (hOne : 1 < B) (hv : 0 < v)
    (hB : B ≤ 2 ^ v)
    (hw : v + Lax109476Proofs.RamTransfer.layoutAllowance L ≤ w) :
    L.FitsWords B w := by
  have hWide := Lax109476Proofs.RamTransfer.layout_fits
    (L := L) hv hw
  have hSpan : L.span B ≤ L.span (2 ^ v) := by
    dsimp [Lax808846Proofs.Compile.Layout.span]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left L.arrays.length hB) _
  exact ⟨hOne, hB.trans hWide.bound,
    hSpan.trans hWide.span⟩

end FairDivision.Optimization.RamLayoutBaseMonotonicity
