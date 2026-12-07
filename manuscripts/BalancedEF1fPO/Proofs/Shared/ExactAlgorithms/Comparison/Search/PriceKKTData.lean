import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PriceKKT
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerPaddedKKTInputHeight

/-! The original tight-row LP, its fixed coordinate ordering, and mask-independent encoding length. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PriceKKTData
open Lax759944.BinaryWordEncoding Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476Proofs.RationalArithmeticBounds

def program {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (mask : SpernerQPRow n m → Bool) :=
  paddedKKTNonnegativeLP (spernerQPPaddedKKTRowFinEquiv n m) (spernerQPPaddedKKTSplitFinEquiv n m)
    (spernerQPQuadratic lam) (PriceKKT.linear lo hi) spernerQPRowCoefficient (PriceKKT.rhs v rho M w) mask

def bitCap (n m H : ℕ) :=
  let R := spernerQPPaddedKKTRowCount n m
  let S := spernerQPPaddedKKTSplitCount n m
  R+S+2+(R*S+R+S)*(4+2*(4*H^6).size)

theorem encoded_size {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (H : ℕ) (hH : 1 ≤ H) (hn : n ≤ H) (hm : m ≤ H) (hlo : Height lo H) (hhi : Height hi H)
    (hv : ∀ i g, Height (v i g) H) (hr : Height rho H) (hM : Height M H) (hl : Height lam H)
    (hw : ∀ i, Height (w i) H) (mask : SpernerQPRow n m → Bool) :
    bitSize (encodeProgram (program v lo hi rho M lam w mask)) ≤ bitCap n m H := by
  let B := 4*H^6
  obtain ⟨hB,hHB,_⟩ := spernerQPKKTConcreteHeight_base H hH
  obtain ⟨hQ,hA,_,hb⟩ := spernerQPConcrete_components_height v rho M lam w H hn hm hv hr hM hl hw
  have hc (j : SpernerQPVar n m) : Height (PriceKKT.linear lo hi j) B := by
    cases j with
    | xi i => exact height_mono _ hlo hHB
    | price g => exact height_mono 1 (by unfold Height; decide : Height 1 1) hB
    | positiveXi i =>
      have hs := height_sub hi lo H H hhi hlo
      have hh : 2*H*H ≤ B := by
        have hp : H^2 ≤ H^6 := Nat.pow_le_pow_right hH (by decide)
        dsimp [B]; nlinarith
      exact height_mono _ (by simpa [PriceKKT.linear] using hs) hh
  apply Lax109476Proofs.RecoveryArithmeticBounds.program_height_size (program v lo hi rho M lam w mask) B
  · intro i j
    exact height_neg _ _ (paddedKKTSplitMatrix_height _ _ mask B hB hQ hA
      ((spernerQPPaddedKKTRowFinEquiv n m).symm i) ((spernerQPPaddedKKTSplitFinEquiv n m).symm j))
  · intro i
    exact height_neg _ _ (paddedKKTRhs_height _ _ mask B hB hc hb ((spernerQPPaddedKKTRowFinEquiv n m).symm i))
  · intro j
    exact height_mono 0 height_zero hB

end FairDivision.FE.MixedManna.Interval.PriceKKTData
