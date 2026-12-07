import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderMeaning
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryPointBits
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelCircuitEval

/-!
# Parallel unary decoders for all grid coordinates

One copy of the polynomial coordinate decoder is placed at each of the
`N` unary coordinate blocks. The actual finite product gate table emits
exactly the flattened least-significant-bit-first point word expected
by the succinct StrongSperner circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The actual finite Boolean circuit for all `N` unary blocks. -/
def parallelUnaryDecoder
    (N M : ℕ) (hM : 2 ≤ M) :
    FairDivision.FE.BoolCircuit
      (N * M) (N * Nat.size M)
      (N * unaryDecoderGates M) :=
  parallelBoolCircuit N (unaryDecoderCircuit M hM)

/-- All backward references stay within the same coordinate block. -/
theorem parallelUnaryDecoder_wellScoped
    (N M : ℕ) (hM : 2 ≤ M) :
    (parallelUnaryDecoder N M hM).WellScoped := by
  exact parallelBoolCircuit_wellScoped
    (unaryDecoderCircuit M hM)
    (unaryDecoderCircuit_wellScoped M hM)

/-- Every output bit of the finite parallel decoder is the precise
binary field bit of the point represented by the unary input word. -/
theorem parallelUnaryDecoder_eval
    {N M : ℕ} (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool)
    (address : Fin (N * Nat.size M)) :
    (parallelUnaryDecoder N M hM).eval bits address =
      unaryBooleanPointInput hM bits address := by
  obtain ⟨⟨i, bit⟩, hAddress⟩ :=
    (finProdFinEquiv : (Fin N × Fin (Nat.size M)) ≃
      Fin (N * Nat.size M)).surjective address
  subst address
  change (parallelBoolCircuit N (unaryDecoderCircuit M hM)).eval bits
    (finProdFinEquiv (i, bit)) = _
  rw [parallelBoolCircuit_eval
    (unaryDecoderCircuit M hM)
    (unaryDecoderCircuit_wellScoped M hM) bits i bit]
  rw [unaryDecoderCircuit_eval]
  simp only [unaryBooleanPointInput, strongSpernerCircuitPointInput,
    Equiv.symm_apply_apply, unaryBooleanPoint]

/-- The gate count is linear in the number of coordinates and
quadratic, up to the binary field width, in the unary side length. -/
theorem parallelUnaryDecoder_gate_count
    (N M : ℕ) (hM : 2 ≤ M) :
    N * unaryDecoderGates M =
      N * (M + 2 * (M + 1) * (M + 1) +
        2 * (M + 1) + Nat.size M * (M + 1)) := by
  rw [unaryDecoderGates_formula]

end FairDivision.FE.Hardness
