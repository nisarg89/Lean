import ArithmeticPrograms.CircuitCompiler.RationalAIGProgram
import ArithmeticPrograms.CircuitCompiler.RationalAIGBooleanCallCorrectness

/-!
# Pure address validity of native rational Program construction

These lemmas concern existing AIG addresses only. They require no rational
value invariant, raw-width semantic bound, field formula, or Program scoping:
all unused registers are initialized and every constructed gate is earlier
than its stored reference.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGProgram

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros

variable {K U inputs outputs cells : ℕ}

/-- Address validity is retained by literal graph extension. -/
theorem validFraction_frame {old new : AIG (Fin K)}
    (hp : AIG.IsPrefix old.decls new.decls) (r : FractionRegister U)
    (hr : ValidFraction old r) : ValidFraction new r :=
  ⟨hr.1.trans_le hp.size_le, fun i => (hr.2.1 i).trans_le hp.size_le,
    fun i => (hr.2.2 i).trans_le hp.size_le⟩

/-- The literal expression compiler constructs valid fraction registers,
independently of its arithmetic interpretation. -/
theorem fractionExpression_valid (e : FractionExpr U) (aig : AIG (Fin K))
    (he : e.Valid aig) : ValidFraction (e.compile aig).2 (e.compile aig).1 := by
  have h := e.compiled_eval aig (fun _ => false) he
  exact represented_valid _ _ _ _ h

/-- A real Boolean pointer call returns an actual address; every other row
returns the existing false address. -/
theorem instructionCall_valid (op : Op inputs cells) (cell : Fin cells → FractionRegister U)
    (aig : AIG (Fin K)) (hCell : ∀ j, ValidFraction aig (cell j)) :
    validWire (RationalAIGInstruction.callStage op cell aig).2
      (RationalAIGInstruction.callStage op cell aig).1 := by
  cases op <;> try exact RationalAIGBooleanCall.falseWire_valid aig
  case circuit arity gates C hScoped args =>
    let args' : Fin arity → FractionRegister U := fun j => cell (args j)
    let last := RationalAIGBooleanCall.«prefix» C args' gates aig
    have h := RationalAIGBooleanCall.prefix_valid C args' aig (fun j => hCell (args j)) gates
    have hCompile : RationalAIGBooleanCall.compile C args' aig =
        (fun j => last.1 (C.output j), last.2) := by
      simp only [RationalAIGBooleanCall.compile, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
      change (match last with | (bank, graph) => (fun j => bank (C.output j), graph)) = _
      cases last
      rfl
    change validWire (RationalAIGBooleanCall.compile C args' aig).2
      ((RationalAIGBooleanCall.compile C args' aig).1 0)
    rw [hCompile]
    exact h (C.output 0)

/-- Every actual instruction preserves the validity of its returned shared
fraction register, including the graph changes made by an internal call. -/
theorem instruction_valid (op : Op inputs cells)
    (input : Fin inputs → FractionRegister U) (cell : Fin cells → FractionRegister U)
    (aig : AIG (Fin K)) (hInput : ∀ j, ValidFraction aig (input j))
    (hCell : ∀ j, ValidFraction aig (cell j)) :
    ValidFraction (RationalAIGInstruction.compile op input cell aig).2
      (RationalAIGInstruction.compile op input cell aig).1 := by
  let call := RationalAIGInstruction.callStage op cell aig
  have hp := RationalAIGInstruction.callStage_prefix op cell aig
  have hCall := instructionCall_valid op cell aig hCell
  have hExpr := RationalAIGInstruction.expression_valid op input cell call.1 call.2
    (fun j => validFraction_frame hp _ (hInput j))
    (fun j => validFraction_frame hp _ (hCell j)) hCall
  exact fractionExpression_valid (RationalAIGInstruction.expression op input cell call.1) call.2 hExpr

/-- Every real prefix bank is valid, including untouched zero cells. -/
theorem prefix_valid (p : Program inputs outputs cells) (input : Fin inputs → FractionRegister U)
    (aig : AIG (Fin K)) (hInput : ∀ j, ValidFraction aig (input j)) (k : ℕ) :
    ∀ i, ValidFraction («prefix» p input k aig).2 ((«prefix» p input k aig).1 i) := by
  induction k with
  | zero =>
      intro i
      rw [prefix_zero_eq]
      exact fractionExpression_valid (FractionExpr.literal (encode Fraction.zero)) aig (literal_valid _ aig)
  | succ k ih =>
      let old := «prefix» p input k aig
      have hp := prefix_prefix p input k aig
      have hInput' : ∀ j, ValidFraction old.2 (input j) :=
        fun j => validFraction_frame hp _ (hInput j)
      by_cases hk : k < cells
      · let i : Fin cells := ⟨k, hk⟩
        have hNew := instruction_valid (p.code i) input old.1 old.2 hInput' ih
        have hExtend := RationalAIGInstruction.compile_prefix (p.code i) input old.1 old.2
        intro j
        rw [prefix_succ_eq p input k hk aig]
        let next := RationalAIGInstruction.compile (p.code i) input old.1 old.2
        change ValidFraction next.2 (Function.update old.1 i next.1 j)
        by_cases hji : j = i
        · rw [hji, Function.update_self]
          exact hNew
        · rw [Function.update_of_ne hji]
          exact validFraction_frame hExtend _ (ih j)
      · rw [prefix_succ_outside_eq p input k hk aig]
        exact ih

/-- The original input bank remains valid beside every actual prefix. -/
theorem prefix_inputs_valid (p : Program inputs outputs cells)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K))
    (hInput : ∀ j, ValidFraction aig (input j)) (k : ℕ) :
    ∀ j, ValidFraction («prefix» p input k aig).2 (input j) :=
  fun j => validFraction_frame (prefix_prefix p input k aig) _ (hInput j)

end FairDivision.Optimization.RationalAIGProgram
