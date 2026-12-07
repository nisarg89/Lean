import ArithmeticPrograms.CircuitCompiler.RationalAIGBooleanCall

/-! Full sequential correctness of the actual supplied Boolean-circuit call.
All old and newly generated addresses remain valid; every accepted output is
the supplied scoped circuit's ordinary Boolean evaluation. -/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGBooleanCall

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros FairDivision.FE

variable {α : Type} [Hashable α] [DecidableEq α] {w inputs outputs gates : ℕ}

/-- Every register in a native Boolean prefix points to the actual extended graph. -/
theorem prefix_valid (C : BoolCircuit inputs outputs gates)
    (input : Fin inputs → FractionRegister w) (aig : AIG α)
    (hi : ∀ j, ValidFraction aig (input j)) (k : ℕ) :
    ∀ j, validWire («prefix» C input k aig).2 ((«prefix» C input k aig).1 j) := by
  induction k with
  | zero => exact fun _ => falseWire_valid aig
  | succ k ih =>
      let old := «prefix» C input k aig
      by_cases hk : k < gates
      · let i : Fin gates := ⟨k, hk⟩
        let e := gateExpr input old.1 (C.gate i)
        let next : Wire × AIG α := e.compile old.2
        have hPrefix := prefix_prefix C input k aig
        have hInput (j : Fin inputs) : ValidFraction old.2 (input j) :=
          ⟨(hi j).1.trans_le hPrefix.size_le,
            fun l => ((hi j).2.1 l).trans_le hPrefix.size_le,
            fun l => ((hi j).2.2 l).trans_le hPrefix.size_le⟩
        have hExpr := gateExpr_valid input old.1 (C.gate i) old.2 hInput ih
        have hNew : validWire next.2 next.1 :=
          (e.compiled_eval old.2 (fun _ => false) hExpr).1
        have hStep : «prefix» C input (k + 1) aig =
            (Function.update old.1 i next.1, next.2) := by
          simp only [«prefix», dite_eq_left hk] <;> rfl
        rw [hStep]
        intro j
        change validWire next.2 (Function.update old.1 i next.1 j)
        by_cases hj : j = i
        · rw [hj, Function.update_self]
          exact hNew
        · rw [Function.update_of_ne hj]
          exact (ih j).trans_le (e.compile_prefix old.2).size_le
      · simpa only [«prefix», dite_eq_right hk] using ih

theorem prefix_correct (C : BoolCircuit inputs outputs gates) (hC : C.WellScoped)
    (input : Fin inputs → FractionRegister w) (aig : AIG α) (assign : α → Bool)
    (values : Fin inputs → Fraction)
    (hi : ∀ j, RepresentsFraction aig assign (input j) (encode (values j)))
    (hw : ∀ j, (values j).numerator < 2 ^ w) (k : ℕ) :
    (∀ j, validWire («prefix» C input k aig).2 ((«prefix» C input k aig).1 j)) ∧
    (∀ j, j.val < k → RepresentsBit («prefix» C input k aig).2 assign
      ((«prefix» C input k aig).1 j) (C.evalGate (fun t => (values t).truth) j)) := by
  induction k with
  | zero =>
      exact ⟨fun _ => falseWire_valid aig, fun j hj => False.elim (by omega)⟩
  | succ k ih =>
      let old : (Fin gates → Wire) × AIG α := «prefix» C input k aig
      have hp := prefix_prefix C input k aig
      have hInput : ∀ j, RepresentsFraction old.2 assign (input j) (encode (values j)) :=
        fun j => fraction_frame hp assign _ _ (hi j)
      by_cases hk : k < gates
      · let i : Fin gates := ⟨k, hk⟩
        let e := gateExpr input old.1 (C.gate i)
        let step : Wire × AIG α := e.compile old.2
        have hValid : e.Valid old.2 := gateExpr_valid input old.1 (C.gate i) old.2
          (fun j => represented_valid _ _ _ _ (hInput j)) ih.1
        have hEval : e.evalIn old.2 assign = C.evalGate (fun t => (values t).truth) i :=
          gateExpr_correct C hC input old.1 old.2 assign values hInput hw i ih.2
        have hStep := e.compiled_eval old.2 assign hValid
        rw [hEval] at hStep
        change RepresentsBit step.2 assign step.1 (C.evalGate (fun t => (values t).truth) i) at hStep
        have hStepPrefix := e.compile_prefix old.2
        have hPrefixStep : «prefix» C input (k + 1) aig =
            (Function.update old.1 i step.1, step.2) := by
          simp only [«prefix», dif_pos hk] <;> rfl
        rw [hPrefixStep]
        change (∀ j, validWire step.2 (Function.update old.1 i step.1 j)) ∧
          (∀ j, j.val < k + 1 → RepresentsBit step.2 assign
            (Function.update old.1 i step.1 j) _)
        constructor
        · intro j
          by_cases hj : j = i
          · subst j; simpa only [Function.update_self] using hStep.1
          · rw [Function.update_of_ne hj]
            exact (wire_frame hStepPrefix _ (ih.1 j) assign).1
        · intro j hj
          by_cases heq : j = i
          · subst j; simpa only [Function.update_self] using hStep
          · have hlt : j.val < k := by
              have hne : j.val ≠ k := fun h => heq (Fin.ext h)
              omega
            rw [Function.update_of_ne heq]
            exact bit_frame hStepPrefix assign _ _ (ih.2 j hlt)
      · constructor
        · simpa [«prefix», hk] using ih.1
        · intro j hj
          have hlt : j.val < k := by omega
          simpa [«prefix», hk] using ih.2 j hlt

theorem compile_prefix (C : BoolCircuit inputs outputs gates)
    (input : Fin inputs → FractionRegister w) (aig : AIG α) :
    AIG.IsPrefix aig.decls (compile C input aig).2.decls :=
  prefix_prefix C input gates aig

theorem compile_size (C : BoolCircuit inputs outputs gates)
    (input : Fin inputs → FractionRegister w) (aig : AIG α) :
    (compile C input aig).2.decls.size ≤
      aig.decls.size + 5 * primitiveBudget w * gates :=
  prefix_size C input gates aig

theorem compile_correct (C : BoolCircuit inputs outputs gates) (hC : C.WellScoped)
    (input : Fin inputs → FractionRegister w) (aig : AIG α) (assign : α → Bool)
    (values : Fin inputs → Fraction)
    (hi : ∀ j, RepresentsFraction aig assign (input j) (encode (values j)))
    (hw : ∀ j, (values j).numerator < 2 ^ w) (o : Fin outputs) :
    RepresentsBit (compile C input aig).2 assign ((compile C input aig).1 o)
      (C.eval (fun t => (values t).truth) o) :=
  (prefix_correct C hC input aig assign values hi hw gates).2 (C.output o) (C.output o).isLt

end FairDivision.Optimization.RationalAIGBooleanCall
