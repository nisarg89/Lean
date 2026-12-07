import ArithmeticPrograms.CircuitCompiler.RationalAIGMacroContracts

/-!
# Actual scoped Boolean circuit calls inside rational programs

Only input gates inspect fraction truth values. In particular an unused
input does not incur an arity-sized initialization pass. Each supplied
Boolean gate is translated once, in its original address order, into the
same actual AIG. This keeps the cost proportional to the supplied circuit's
gate count, as charged by RationalCircuitProgram.Op.operationCost.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGBooleanCall

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros FairDivision.FE

variable {α : Type} [Hashable α] [DecidableEq α] {w inputs outputs gates : ℕ}

def falseWire : Wire := .mk 0 false

theorem falseWire_valid (aig : AIG α) : validWire aig falseWire := aig.hzero

theorem falseWire_correct (aig : AIG α) (assign : α → Bool) :
    RepresentsBit aig assign falseWire false := by
  refine ⟨falseWire_valid aig, ?_⟩
  rw [denoteWire, readRef, dif_pos (falseWire_valid aig)]
  simp only [falseWire, AIG.Fanin.gate_mk, AIG.Fanin.invert_mk]
  exact AIG.denote_idx_false aig.hconst

def gateExpr (input : Fin inputs → FractionRegister w) (cell : Fin gates → Wire) :
    BoolGate inputs gates → Expr w .bit
  | .input j => (FractionExpr.atom (input j)).truth
  | .constant b => .literal b
  | .negate j => .not (.bit (cell j))
  | .conj j k => .and (.bit (cell j)) (.bit (cell k))
  | .disj j k => .or (.bit (cell j)) (.bit (cell k))
  | .exclusiveOr j k => .xor (.bit (cell j)) (.bit (cell k))

def «prefix» (C : BoolCircuit inputs outputs gates)
    (input : Fin inputs → FractionRegister w) : ℕ → Builder α (Fin gates → Wire)
  | 0 => fun aig => (fun _ => falseWire, aig)
  | k + 1 => fun aig =>
      let old := «prefix» C input k aig
      if hk : k < gates then
        let entry := (gateExpr input old.1 (C.gate ⟨k, hk⟩)).compile old.2
        (Function.update old.1 ⟨k, hk⟩ entry.1, entry.2)
      else old

def compile (C : BoolCircuit inputs outputs gates)
    (input : Fin inputs → FractionRegister w) : Builder α (Fin outputs → Wire) := do
  let cell ← «prefix» C input gates
  pure (fun j => cell (C.output j))

theorem gateExpr_size (input : Fin inputs → FractionRegister w) (cell : Fin gates → Wire)
    (g : BoolGate inputs gates) : (gateExpr input cell g).size ≤ 5 := by
  cases g <;> simp [gateExpr, FractionExpr.truth, FractionExpr.atom, Expr.size]

theorem prefix_prefix (C : BoolCircuit inputs outputs gates)
    (input : Fin inputs → FractionRegister w) (k : ℕ) (aig : AIG α) :
    AIG.IsPrefix aig.decls («prefix» C input k aig).2.decls := by
  induction k generalizing aig with
  | zero => exact AIGExpression.prefix_refl aig
  | succ k ih =>
      let old := «prefix» C input k aig
      by_cases hk : k < gates
      · simp only [«prefix», dif_pos hk]
        change AIG.IsPrefix aig.decls
          ((gateExpr input old.1 (C.gate ⟨k, hk⟩)).compile old.2).2.decls
        exact prefix_trans (ih aig) (Expr.compile_prefix _ old.2)
      · simpa [«prefix», hk] using ih aig

theorem prefix_size (C : BoolCircuit inputs outputs gates)
    (input : Fin inputs → FractionRegister w) (k : ℕ) (aig : AIG α) :
    («prefix» C input k aig).2.decls.size ≤
      aig.decls.size + 5 * primitiveBudget w * k := by
  induction k generalizing aig with
  | zero => simp [«prefix»]
  | succ k ih =>
      let old := «prefix» C input k aig
      have hold := ih aig
      by_cases hk : k < gates
      · have hs := (gateExpr input old.1 (C.gate ⟨k, hk⟩)).compile_size old.2
        have he := gateExpr_size input old.1 (C.gate ⟨k, hk⟩)
        simp only [«prefix», dif_pos hk]
        change ((gateExpr input old.1 (C.gate ⟨k, hk⟩)).compile old.2).2.decls.size ≤ _
        change old.2.decls.size ≤ _ at hold
        nlinarith
      · simpa [«prefix», hk, Nat.mul_succ] using
          hold.trans (by omega)

/-- Each actual gate's expression is valid whenever the input and retained
registers are valid. Forward references are permitted in this syntactic
lemma; semantic correctness below uses the supplied circuit scopedness. -/
theorem gateExpr_valid (input : Fin inputs → FractionRegister w) (cell : Fin gates → Wire)
    (g : BoolGate inputs gates) (aig : AIG α)
    (hi : ∀ j, ValidFraction aig (input j)) (hc : ∀ j, validWire aig (cell j)) :
    (gateExpr input cell g).Valid aig := by
  cases g with
  | input j => exact truth_valid _ _ (atom_valid aig _ (hi j))
  | constant _ => trivial
  | negate j => exact ⟨hc j, rfl⟩
  | conj j k | disj j k | exclusiveOr j k => exact ⟨⟨hc j, rfl⟩, ⟨hc k, rfl⟩⟩

/-- Gate-local semantics, with only the literal earlier-gate premises. -/
theorem gateExpr_correct (C : BoolCircuit inputs outputs gates) (hC : C.WellScoped)
    (input : Fin inputs → FractionRegister w) (cell : Fin gates → Wire)
    (aig : AIG α) (assign : α → Bool) (values : Fin inputs → Fraction)
    (hi : ∀ j, RepresentsFraction aig assign (input j) (encode (values j)))
    (hw : ∀ j, (values j).numerator < 2 ^ w)
    (i : Fin gates)
    (hc : ∀ j, j.val < i.val → RepresentsBit aig assign (cell j)
      (C.evalGate (fun t => (values t).truth) j)) :
    (gateExpr input cell (C.gate i)).evalIn aig assign =
      C.evalGate (fun j => (values j).truth) i := by
  have hs := hC i
  conv_rhs => rw [BoolCircuit.evalGate]
  cases hg : C.gate i with
  | input j =>
      change RationalWordFraction.truth ((FractionExpr.atom (input j)).evalIn aig assign) = _
      rw [atom_eval aig assign _ _ (hi j), truth_encode _ (hw j)]
  | constant b => rfl
  | negate j =>
      have hj : j.val < i.val := by simpa [hg, BoolGate.WellScoped] using hs
      simp [gateExpr, Expr.evalIn, Expr.eval, hj, (hc j hj).2] <;> rfl
  | conj j k | disj j k | exclusiveOr j k =>
      have hscope : j.val < i.val ∧ k.val < i.val := by
        simpa [hg, BoolGate.WellScoped] using hs
      simp [gateExpr, Expr.evalIn, Expr.eval, Binary.eval,
        hscope.1, hscope.2, (hc j hscope.1).2, (hc k hscope.2).2] <;> rfl

end FairDivision.Optimization.RationalAIGBooleanCall
