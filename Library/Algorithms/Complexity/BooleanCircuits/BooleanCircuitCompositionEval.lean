import Algorithms.Complexity.BooleanCircuits.BooleanCircuitComposition

/-!
# Exact evaluation of serial Boolean-circuit composition

Strong induction over the second circuit's gate addresses proves that
the composed array computes its gate after feeding it the first
circuit's output word. This includes the idempotent-OR realization of
second-circuit input gates.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every second-region gate evaluates the source gate on the first
circuit's output word. -/
theorem BoolCircuit.compose_right_eval
    {inputs middle outputs ga gb : ℕ}
    (A : BoolCircuit inputs middle ga)
    (B : BoolCircuit middle outputs gb)
    (hA : A.WellScoped) (hB : B.WellScoped)
    (x : Fin inputs → Bool) :
    ∀ g : Fin gb,
      (A.compose B).evalGate x
        (BoolCircuit.composeRightGate (ga := ga) g) =
      B.evalGate (A.eval x) g := by
  have hstrong : ∀ t : ℕ, ∀ g : Fin gb, g.val = t →
      (A.compose B).evalGate x
        (BoolCircuit.composeRightGate (ga := ga) g) =
      B.evalGate (A.eval x) g := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro g hgt
        have hscope := hB g
        cases hcase : B.gate g with
        | input j =>
            have hcross := BoolCircuit.compose_cross_order
              (A.output j) g
            have hleft := A.compose_left_eval B hA x (A.output j)
            conv_lhs => rw [BoolCircuit.evalGate, A.compose_right_gate B, hcase]
            conv_rhs => rw [BoolCircuit.evalGate, hcase]
            simp only [BoolCircuit.composeRightOperation, hcross, ↓reduceDIte,
              Bool.or_self]
            exact hleft
        | constant b =>
            conv_lhs => rw [BoolCircuit.evalGate, A.compose_right_gate B, hcase]
            conv_rhs => rw [BoolCircuit.evalGate, hcase]
            rfl
        | negate j =>
            have hj : j.val < g.val := by
              simpa [BoolGate.WellScoped, hcase] using hscope
            have hfj := BoolCircuit.compose_right_order
              (ga := ga) j g hj
            have hrec := ih j.val (by omega) j rfl
            conv_lhs => rw [BoolCircuit.evalGate, A.compose_right_gate B, hcase]
            conv_rhs => rw [BoolCircuit.evalGate, hcase]
            simp only [BoolCircuit.composeRightOperation, hj, hfj, ↓reduceDIte]
            exact congrArg (fun b : Bool => !b) hrec
        | conj j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [BoolGate.WellScoped, hcase] using hscope
            have hfj := BoolCircuit.compose_right_order
              (ga := ga) j g hjk.1
            have hfk := BoolCircuit.compose_right_order
              (ga := ga) k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs => rw [BoolCircuit.evalGate, A.compose_right_gate B, hcase]
            conv_rhs => rw [BoolCircuit.evalGate, hcase]
            simp only [BoolCircuit.composeRightOperation,
              hjk.1, hjk.2, hfj, hfk, ↓reduceDIte]
            exact congrArg₂ (· && ·) hj hk
        | disj j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [BoolGate.WellScoped, hcase] using hscope
            have hfj := BoolCircuit.compose_right_order
              (ga := ga) j g hjk.1
            have hfk := BoolCircuit.compose_right_order
              (ga := ga) k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs => rw [BoolCircuit.evalGate, A.compose_right_gate B, hcase]
            conv_rhs => rw [BoolCircuit.evalGate, hcase]
            simp only [BoolCircuit.composeRightOperation,
              hjk.1, hjk.2, hfj, hfk, ↓reduceDIte]
            exact congrArg₂ (· || ·) hj hk
        | exclusiveOr j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [BoolGate.WellScoped, hcase] using hscope
            have hfj := BoolCircuit.compose_right_order
              (ga := ga) j g hjk.1
            have hfk := BoolCircuit.compose_right_order
              (ga := ga) k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs => rw [BoolCircuit.evalGate, A.compose_right_gate B, hcase]
            conv_rhs => rw [BoolCircuit.evalGate, hcase]
            simp only [BoolCircuit.composeRightOperation,
              hjk.1, hjk.2, hfj, hfk, ↓reduceDIte]
            exact congrArg₂ Bool.xor hj hk
  intro g
  exact hstrong g.val g rfl

/-- The full output word of the actual composed gate array is
functional composition of the source circuit outputs. -/
theorem BoolCircuit.compose_eval
    {inputs middle outputs ga gb : ℕ}
    (A : BoolCircuit inputs middle ga)
    (B : BoolCircuit middle outputs gb)
    (hA : A.WellScoped) (hB : B.WellScoped)
    (x : Fin inputs → Bool) :
    (A.compose B).eval x = B.eval (A.eval x) := by
  funext o
  exact A.compose_right_eval B hA hB x (B.output o)

end FairDivision.FE
