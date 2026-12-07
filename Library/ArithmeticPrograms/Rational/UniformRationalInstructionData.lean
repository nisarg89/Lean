import ArithmeticPrograms.Rational.UniformFractionDispatchCorrectness

/-!
# Exact operand models for uniform rational instruction metadata

This finite relation lists only the registers actually read by an instruction.
Unused operand slots remain arbitrary. The following construction agreement
connects the uniform source to the existing native instruction expression;
its local premises are discharged by actual table gathering in the FE loop.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalInstructionData

open Complexity Std.Sat AIGRawBuilder AIGExpression RationalAIGMacros RationalCircuitProgram
open UniformCompilerTemplate UniformFractionTemplate UniformNatTable

variable {K U W inputs cells : ℕ}

abbrev Word := List Bool

def tag (op : Op inputs cells) : ℕ :=
  match op with
  | .literal _ => 0 | .coordinate _ => 1 | .add _ _ => 2 | .sub _ _ => 3
  | .mul _ _ => 4 | .div _ _ => 5 | .negate _ => 6 | .maximum _ _ => 7
  | .minimum _ _ => 8 | .leq _ _ => 9 | .less _ _ => 10 | .equal _ _ => 11
  | .select _ _ _ => 12 | .circuit _ _ _ _ _ => 13

def Operands (op : Op inputs cells) (input : Fin inputs → FractionRegister U)
    (cell : Fin cells → FractionRegister U) (call : Wire) (data : Word) : Prop :=
  match op with
  | .literal q => slot data 1 = (if q.num < 0 then 1 else 0) ∧
      slot data 2 = q.num.natAbs ∧ slot data 3 = q.den
  | .coordinate j => dataRegister data 0 = input j
  | .add a b | .sub a b | .mul a b | .div a b | .maximum a b | .minimum a b |
      .leq a b | .less a b | .equal a b =>
      dataRegister data 0 = cell a ∧ dataRegister data 1 = cell b
  | .negate a => dataRegister data 0 = cell a
  | .select c a b => dataRegister data 0 = cell a ∧ dataRegister data 1 = cell b ∧
      dataRegister data 2 = cell c
  | .circuit _ _ _ _ _ => dataCall data = call

structure Models (op : Op inputs cells) (input : Fin inputs → FractionRegister U)
    (cell : Fin cells → FractionRegister U) (call : Wire) (data : Word) : Prop where
  bitWidth : wordWidth data = U
  opcode : slot data (4 + 3 * (1 + 2 * U)) = tag op
  operands : Operands op input cell call data

theorem literal_value (q : ℚ) (data : Word)
    (h : slot data 1 = (if q.num < 0 then 1 else 0) ∧
      slot data 2 = q.num.natAbs ∧ slot data 3 = q.den) :
    dataLiteral U data = RationalWordFraction.encode (Fraction.ofRat q) := by
  rcases h with ⟨hs, hn, hd⟩
  simp [dataLiteral, hs, hn, hd, RationalWordFraction.encode, Fraction.ofRat]

theorem native_expression (op : Op inputs cells) (input : Fin inputs → FractionRegister U)
    (cell : Fin cells → FractionRegister U) (call : Wire) (data : Word)
    (h : Operands op input cell call data) :
    nativeInstruction (tag op) data = RationalAIGInstruction.expression op input cell call := by
  cases op with
  | literal q =>
      simpa [nativeInstruction, tag, RationalAIGInstruction.expression] using
        congrArg FractionExpr.literal (literal_value q data h)
  | coordinate j => simp [nativeInstruction, tag, RationalAIGInstruction.expression, Operands] at h ⊢; exact congrArg FractionExpr.atom h
  | add a b | sub a b | mul a b | div a b | maximum a b | minimum a b | leq a b | less a b | equal a b =>
      rcases h with ⟨ha, hb⟩
      simp [nativeInstruction, tag, RationalAIGInstruction.expression, ha, hb]
  | negate a =>
      change dataRegister data 0 = cell a at h
      simp [nativeInstruction, tag, RationalAIGInstruction.expression, h]
  | select c a b =>
      rcases h with ⟨ha, hb, hc⟩
      simp [nativeInstruction, tag, RationalAIGInstruction.expression, ha, hb, hc]
  | circuit arity gates C hC args =>
      change dataCall data = call at h
      simp [nativeInstruction, tag, RationalAIGInstruction.expression, h]

theorem template_expression_of_nonliteral (op : Op inputs cells)
    (input : Fin inputs → FractionRegister U) (cell : Fin cells → FractionRegister U)
    (call : Wire) (data : Word) (hU : wordWidth data = U)
    (h : Operands op input cell call data) (hTag : tag op ≠ 0) :
    ((instruction (tag op)).native U data) = RationalAIGInstruction.expression op input cell call := by
  have hNative : (instruction (tag op)).native U data = nativeInstruction (tag op) data := by
    cases op
    · exact False.elim (hTag rfl)
    all_goals
      simp only [tag, instruction, nativeInstruction, native_atom _ _ hU, native_add,
        native_sub, native_mul, native_div, native_negate, native_maximum, native_minimum,
        native_ofBool, native_leq, native_less, native_equal, native_select, native_truth] <;> rfl
  exact hNative.trans (native_expression op input cell call data h)

private theorem constant_address_valid (aig : AIG (Fin K)) (b : Bool) :
    (Expr.bit (w := U) (AIG.Fanin.ofRaw b.toNat)).Valid aig := by
  refine ⟨?_, rfl⟩
  cases b <;> exact aig.hzero

/-- Every literal metadata address used by the fixed arithmetic template is
valid under precisely the native input/cell/call validity assumptions. -/
theorem Models.template_valid (op : Op inputs cells) (input : Fin inputs → FractionRegister U)
    (cell : Fin cells → FractionRegister U) (call : Wire) (data : Word)
    (h : Models op input cell call data) (aig : AIG (Fin K))
    (hi : ∀ j, ValidFraction aig (input j)) (hc : ∀ j, ValidFraction aig (cell j))
    (hCall : validWire aig call) : ((instruction (tag op)).native U data).Valid aig := by
  by_cases hTag : tag op = 0
  · cases op <;> simp only [tag] at hTag
    all_goals try omega
    rename_i q
    have hs := h.operands.1
    have hSign : slot data 1 = (decide (q.num < 0)).toNat := by
      by_cases hq : q.num < 0 <;> simp [hs, hq]
    simp only [tag, instruction, literal, FractionTemplate.native, Template.native,
      Number.literal, Number.slot, hSign, FractionExpr.Valid]
    exact ⟨constant_address_valid aig _, trivial, trivial⟩
  · rw [template_expression_of_nonliteral op input cell call data h.bitWidth h.operands hTag]
    exact RationalAIGInstruction.expression_valid op input cell call aig hi hc hCall

/-- Complete literal arithmetic source/native agreement after actual pointer
compilation. No rational semantic or arithmetic algorithm premise is used. -/
theorem compile_correct (backend : WordBackend) (hBackend : backend.Correct)
    (op : Op inputs cells) (input : Fin inputs → FractionRegister U)
    (cell : Fin cells → FractionRegister U) (call : Wire) (data : Word)
    (h : Models op input cell call data) (aig : AIG (Fin K))
    (hi : ∀ j, ValidFraction aig (input j)) (hc : ∀ j, ValidFraction aig (cell j))
    (hCall : validWire aig call)
    (hRoom : K + U + 2 * (aig.decls.size + primitiveBudget U * 1001 + 10) ≤ W) :
    UniformFractionTemplate.compileInstruction backend UniformRationalInstructionFrame.preparedOpcode
      (pair (UniformAIG.encode W aig) data) =
      UniformFractionTemplate.runCode W ((RationalAIGInstruction.expression op input cell call).compile aig) := by
  rw [UniformFractionTemplate.compileInstruction_correct backend hBackend
    UniformRationalInstructionFrame.preparedOpcode aig data
    (UniformFractionTemplate.preparedOpcode_code aig data h.bitWidth) h.bitWidth]
  · rw [h.opcode, native_expression op input cell call data h.operands]
  · rw [h.opcode]
    exact h.template_valid op input cell call data aig hi hc hCall
  · intro hLiteral
    have ht : tag op = 0 := h.opcode.symm.trans hLiteral
    cases op <;> simp only [tag] at ht
    all_goals try omega
    rename_i q
    have hs := h.operands.1
    rw [hs]
    split <;> omega
  · exact hRoom

end FairDivision.Optimization.UniformRationalInstructionData
