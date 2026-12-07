import ArithmeticPrograms.CircuitCompiler.RationalAIGInstruction

/-! Complete single-instruction correctness and node bounds. In particular,
Boolean-call results are constructed by their actual supplied scoped gates,
and every other instruction is a literal arithmetic macro. -/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGInstruction

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros FairDivision.FE

variable {α : Type} [Hashable α] [DecidableEq α] {w inputs cells : ℕ}

theorem callStage_prefix (op : Op inputs cells) (cell : Fin cells → FractionRegister w)
    (aig : AIG α) : AIG.IsPrefix aig.decls (callStage op cell aig).2.decls := by
  cases op <;> try exact AIGExpression.prefix_refl aig
  case circuit arity gates C hScoped args =>
    exact RationalAIGBooleanCall.compile_prefix C _ aig

theorem callStage_size (op : Op inputs cells) (cell : Fin cells → FractionRegister w)
    (aig : AIG α) :
    (callStage op cell aig).2.decls.size ≤ aig.decls.size +
      5 * primitiveBudget w * op.operationCost := by
  cases op <;> try exact Nat.le_add_right aig.decls.size _
  case circuit arity gates C hScoped args =>
    exact (RationalAIGBooleanCall.compile_size C (fun j => cell (args j)) aig).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ gates)) _)

theorem callStage_correct (op : Op inputs cells) (cell : Fin cells → FractionRegister w)
    (aig : AIG α) (assign : α → Bool) (cv : Fin cells → Fraction)
    (hc : ∀ j, RepresentsFraction aig assign (cell j) (encode (cv j)))
    (hw : ∀ j, (cv j).numerator < 2 ^ w) :
    RepresentsBit (callStage op cell aig).2 assign (callStage op cell aig).1 (CallValue op cv) := by
  cases op <;> try exact RationalAIGBooleanCall.falseWire_correct aig assign
  case circuit arity gates C hScoped args =>
    exact RationalAIGBooleanCall.compile_correct C hScoped _ aig assign
      (fun j => cv (args j)) (fun j => hc (args j)) (fun j => hw (args j)) 0

theorem compile_prefix (op : Op inputs cells) (input : Fin inputs → FractionRegister w)
    (cell : Fin cells → FractionRegister w) (aig : AIG α) :
    AIG.IsPrefix aig.decls (compile op input cell aig).2.decls := by
  let c := callStage op cell aig
  change AIG.IsPrefix aig.decls ((expression op input cell c.1).compile c.2).2.decls
  exact prefix_trans (callStage_prefix op cell aig)
    ((expression op input cell c.1).compile_prefix c.2)

theorem operationCost_pos (op : Op inputs cells) : 1 ≤ op.operationCost := by
  cases op <;> simp [Op.operationCost]

/-- Uniform bound on the actual cached constructors used by one instruction. -/
theorem compile_size (op : Op inputs cells) (input : Fin inputs → FractionRegister w)
    (cell : Fin cells → FractionRegister w) (aig : AIG α) :
    (compile op input cell aig).2.decls.size ≤ aig.decls.size +
      1024 * primitiveBudget w * op.operationCost := by
  let c := callStage op cell aig
  let e := expression op input cell c.1
  have hc := callStage_size op cell aig
  have he := e.compile_size c.2
  have hsz := expression_size op input cell c.1
  have hpos := operationCost_pos op
  change (e.compile c.2).2.decls.size ≤ _
  change c.2.decls.size ≤ _ at hc
  change e.size ≤ 1000 at hsz
  nlinarith

theorem compile_correct (op : Op inputs cells)
    (input : Fin inputs → FractionRegister w) (cell : Fin cells → FractionRegister w)
    (aig : AIG α) (assign : α → Bool)
    (iv : Fin inputs → Fraction) (cv : Fin cells → Fraction)
    (hi : ∀ j, RepresentsFraction aig assign (input j) (encode (iv j)))
    (hc : ∀ j, RepresentsFraction aig assign (cell j) (encode (cv j)))
    (hw : ∀ j, (cv j).numerator < 2 ^ w)
    (hcross : ∀ a b, (cv a).numerator * (cv b).denominator < 2 ^ w) :
    RepresentsFraction (compile op input cell aig).2 assign (compile op input cell aig).1
      (encode (op.eval iv cv)) := by
  let c := callStage op cell aig
  let e := expression op input cell c.1
  have hp := callStage_prefix op cell aig
  have hInput : ∀ j, RepresentsFraction c.2 assign (input j) (encode (iv j)) :=
    fun j => fraction_frame hp assign _ _ (hi j)
  have hCell : ∀ j, RepresentsFraction c.2 assign (cell j) (encode (cv j)) :=
    fun j => fraction_frame hp assign _ _ (hc j)
  have hCall := callStage_correct op cell aig assign cv hc hw
  have hValid := expression_valid op input cell c.1 c.2
    (fun j => represented_valid _ _ _ _ (hInput j))
    (fun j => represented_valid _ _ _ _ (hCell j)) hCall.1
  have he := e.compiled_eval c.2 assign hValid
  have hEval : e.evalIn c.2 assign = encode (op.eval iv cv) :=
    expression_correct op input cell c.1 (denoteWire c.2 assign) (wordValue c.2 assign)
      iv cv (fun j => atom_eval c.2 assign _ _ (hInput j))
      (fun j => atom_eval c.2 assign _ _ (hCell j)) hw hcross hCall.2
  rw [hEval] at he
  exact he

end FairDivision.Optimization.RationalAIGInstruction
