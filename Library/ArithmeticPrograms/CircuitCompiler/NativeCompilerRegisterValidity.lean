import ArithmeticPrograms.CircuitCompiler.RationalAIGProgramValidity

/-! Application-facing names for the shared native address-validity proofs.
The actual proofs are maintained in RationalAIGProgramValidity; this facade
keeps the expression and instruction APIs alongside their constructors. -/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGMacros

open Std.Sat AIGRawBuilder AIGExpression

variable {K U : ℕ}

theorem validFraction_frame {old new : AIG (Fin K)}
    (hp : AIG.IsPrefix old.decls new.decls) (r : FractionRegister U) (hr : ValidFraction old r) :
    ValidFraction new r := RationalAIGProgram.validFraction_frame hp r hr

theorem FractionExpr.compile_valid (e : FractionExpr U) (aig : AIG (Fin K))
    (he : e.Valid aig) : ValidFraction (e.compile aig).2 (e.compile aig).1 :=
  RationalAIGProgram.fractionExpression_valid e aig he

end FairDivision.Optimization.RationalAIGMacros

namespace FairDivision.Optimization.RationalAIGInstruction

open Std.Sat AIGRawBuilder AIGExpression RationalAIGMacros RationalCircuitProgram

variable {K U inputs cells : ℕ}

theorem callStage_valid (op : Op inputs cells) (cell : Fin cells → FractionRegister U)
    (aig : AIG (Fin K)) (hc : ∀ j, ValidFraction aig (cell j)) :
    validWire (callStage op cell aig).2 (callStage op cell aig).1 :=
  RationalAIGProgram.instructionCall_valid op cell aig hc

theorem compile_valid (op : Op inputs cells) (input : Fin inputs → FractionRegister U)
    (cell : Fin cells → FractionRegister U) (aig : AIG (Fin K))
    (hi : ∀ j, ValidFraction aig (input j)) (hc : ∀ j, ValidFraction aig (cell j)) :
    ValidFraction (compile op input cell aig).2 (compile op input cell aig).1 :=
  RationalAIGProgram.instruction_valid op input cell aig hi hc

end FairDivision.Optimization.RationalAIGInstruction
