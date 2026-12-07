import Lax759944Proofs.RamToTM.Polytime
import Lax759944Proofs.LegacyRamClasses
import Lax759944Proofs.TapeRamNativeLowering

/-!
Forward-only composition of the pinned Lax RAM-to-Turing simulation. The
upstream combined equivalence module also imports the reverse simulation;
this endpoint imports only the forward dependencies needed by FE.
-/

namespace Lax759944Proofs.ForwardRamToTM

/-- Every current-model polynomial-time word RAM computation has a
polynomial-time finite multi-stack Turing machine simulation. -/
theorem ramPolytime_to_turingPolytime {f : List ℕ → List ℕ}
    (hf : Lax759944.RamPolytime.RamPolytime f) :
    Lax759944.TuringPolytime.TuringPolytime f := by
  apply Lax759944Proofs.RamToTM.ramPolytime_to_turingPolytime
  exact Lax759944Proofs.LegacyRamClasses.polytime_backward_of_lowering
    Lax759944Proofs.TapeRamNativeLowering.lower
    Lax759944Proofs.TapeRamNativeLowering.runsTo hf
    Lax759944Proofs.Encoding.length_le_bitSize

end Lax759944Proofs.ForwardRamToTM
