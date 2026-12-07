import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelToPreliminaryRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapPipelineRAM
import Mathlib.Tactic

/-!
# Fixed free-root constants and the copied input-map handoff

The manuscript's constant-zero and constant-one wires are the fixed
old-wire addresses 10 and 11. The copied unary input map already
writes exactly the addresses expected by the preliminary Boolean
block because the block embedding retains old wires in place.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPreliminaryConstantsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerParallelToPreliminaryRAM
open StrongSpernerPurifyInputCellRAM
open StrongSpernerCorrectedParallelBlockRAM

/-- The old constant wires survive both finite old-wire embeddings
with their fixed addresses. -/
theorem preliminary_constant_addresses
    (N M q boolGateCount : ℕ) :
    (boolBlockWireCode
      ((12 + (N * M) * 2) + (N * M) * (q * 2))
      boolGateCount
      (.inl (purifyChainWireCode
        (12 + (N * M) * 2) N M q
        (.inl (freeRootZero N M))))).val = 10 ∧
    (boolBlockWireCode
      ((12 + (N * M) * 2) + (N * M) * (q * 2))
      boolGateCount
      (.inl (purifyChainWireCode
        (12 + (N * M) * 2) N M q
        (.inl (freeRootOne N M))))).val = 11 := by
  constructor <;>
    simp [boolBlockWireCode,
      purifyChainWireCode,
      freeRootZero, freeRootOne,
      freeRootWireCode,
      constantBaseZero, constantBaseOne,
      constantBaseWire]

/-- The physical copied-input table is definitionally the old-wire
address table required by the corrected parallel Boolean block. -/
theorem purifyInputWireWords_preliminary
    (N M q boolGateCount : ℕ) :
    purifyInputWireWords N M q =
      List.ofFn (fun a : Fin ((q + 1) * (N * M)) =>
        (boolBlockWireCode
          ((12 + (N * M) * 2) +
            (N * M) * (q * 2))
          boolGateCount
          (.inl (correctedParallelInputWire
            N M q a))).val) := by
  have hfun :
      (fun a : Fin ((q + 1) * (N * M)) =>
        let pair : Fin (q + 1) × Fin (N * M) :=
          finProdFinEquiv.symm a
        (freePurifyCopyWire
          (finProdFinEquiv.symm pair.2) pair.1).val) =
      (fun a : Fin ((q + 1) * (N * M)) =>
        (boolBlockWireCode
          ((12 + (N * M) * 2) +
            (N * M) * (q * 2))
          boolGateCount
          (.inl (correctedParallelInputWire
            N M q a))).val) := by
    funext a
    simp [correctedParallelInputWire,
      boolBlockWireCode]
  simpa [purifyInputWireWords] using
    congrArg List.ofFn hfun

/-- Two literal writes prepare the final Boolean block's fixed root
references. The finite-address lemma above gives their exact typed
meaning. -/
def setupPreliminaryConstants : Com :=
  .seq (.assign "block.zero" (.lit 10))
    (.assign "block.one" (.lit 11))

theorem setupPreliminaryConstants_spec
    (B : ℕ) (hB : 12 < B) :
    Spec B (fun _ => True)
      setupPreliminaryConstants
      (fun _ τ =>
        τ.vars "block.zero" = 10 ∧
        τ.vars "block.one" = 11)
      4 := by
  intro σ _
  dsimp [setupPreliminaryConstants]
  run_vcg
  all_goals simp [Env.setVar] <;> omega

end StrongSpernerPreliminaryConstantsRAM
end FairDivision.FE.Hardness
