import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperNumericSetupRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterInputWireNumeric
import Mathlib.Tactic

/-!
# Fixed physical scalar setup for the boundary-corrected label block

These registers feed the decoder copy, original-gate append, four-gate
boundary correction, and copied Boolean block. The command uses only
parsed public dimensions and the previously computed exact decoder
gate count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedLabelScalarSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

private def v (s : String) : Expr := .var s
private def c (n : ℕ) : Expr := .lit n

def setupCorrectedLabelScalars : Com :=
  .seq (.assign "unary.rawBase"
      (.mul (v "source.N")
        (v "unary.decoderGateCount")))
    (.seq (.assign "unary.boundary.rawGateBase"
        (.add (v "unary.rawBase")
          (v "source.gates")))
      (.seq (.assign "sorter.rawGateBase"
          (v "unary.boundary.rawGateBase"))
        (.seq (.assign "unary.fourN"
            (.mul (c 4) (v "source.N")))
          (.seq (.assign "sorter.correctedGates"
              (.add
                (v "unary.boundary.rawGateBase")
                (v "unary.fourN")))
            (.seq (.assign "unary.original.count"
                (v "source.gates"))
              (.seq (.assign "parallel.copy.count"
                  (v "source.N"))
                (.seq (.assign "label.input.count"
                    (v "source.M"))
                  (.seq (.assign
                      "unary.boundary.coordinate.limit"
                      (v "source.N"))
                    (.seq (.assign
                        "unary.boundary.slot.limit"
                        (c 4))
                      (.seq (.assign "unary.twiceM"
                          (.mul (c 2) (v "source.M")))
                        (.seq (.assign
                            "parallel.inputOffset" (c 0))
                          (.assign
                            "parallel.gateOffset"
                            (v "unary.rawBase")))))))))))))

/-- The arithmetic bounds are precisely the values that the
bounded-word RAM semantics checks. -/
theorem setupCorrectedLabelScalars_spec
    (B N M gates : ℕ)
    (hB : 4 < B)
    (hNB : N < B) (hMB : M < B)
    (hGatesB : gates < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hRawBase : N * unaryDecoderGates M < B)
    (hBoundaryBase :
      N * unaryDecoderGates M + gates < B)
    (hFourN : 4 * N < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + 4 * N < B)
    (hTwiceM : 2 * M < B) :
    Spec B
      (fun σ =>
        σ.vars "source.N" = N ∧
        σ.vars "source.M" = M ∧
        σ.vars "source.gates" = gates ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M)
      setupCorrectedLabelScalars
      (fun _ τ =>
        τ.vars "unary.rawBase" =
          N * unaryDecoderGates M ∧
        τ.vars "unary.boundary.rawGateBase" =
          N * unaryDecoderGates M + gates ∧
        τ.vars "sorter.rawGateBase" =
          N * unaryDecoderGates M + gates ∧
        τ.vars "sorter.correctedGates" =
          N * unaryDecoderGates M + gates + N * 4 ∧
        τ.vars "unary.original.count" = gates ∧
        τ.vars "parallel.copy.count" = N ∧
        τ.vars "label.input.count" = M ∧
        τ.vars "unary.boundary.coordinate.limit" = N ∧
        τ.vars "unary.boundary.slot.limit" = 4 ∧
        τ.vars "unary.twiceM" = 2 * M ∧
        τ.vars "parallel.inputOffset" = 0 ∧
        τ.vars "parallel.gateOffset" =
          N * unaryDecoderGates M)
      36 := by
  intro σ ⟨hNσ, hMσ, hGσ, hDσ⟩
  dsimp [setupCorrectedLabelScalars, v, c, Expr.add, Expr.mul]
  run_vcg
  all_goals
    simp_all [v, c, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm,
      Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] <;> omega

end StrongSpernerCorrectedLabelScalarSetupRAM
end FairDivision.FE.Hardness
