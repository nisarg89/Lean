import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore
import Mathlib.Tactic

/-!
# Evaluation of a finite Boolean circuit inside a larger gate array

A source circuit may be placed at an order-preserving set of addresses
inside a larger circuit. Its gates retain their input operations and
have every gate reference renamed through the address map. The lemma
below proves that evaluation at the mapped addresses is unchanged.
The unary decoder and later reduction compilers use this to append
finite gate blocks without repeating the recursive evaluation proof.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Rename only a Boolean gate's earlier-gate references. Input
addresses remain the same. -/
def BoolGate.mapRefs {inputs sourceGates targetGates : ℕ}
    (f : Fin sourceGates → Fin targetGates) :
    BoolGate inputs sourceGates → BoolGate inputs targetGates
  | .input j => .input j
  | .constant b => .constant b
  | .negate j => .negate (f j)
  | .conj j k => .conj (f j) (f k)
  | .disj j k => .disj (f j) (f k)
  | .exclusiveOr j k => .exclusiveOr (f j) (f k)

/-- Order-preserving renaming preserves the backward-reference promise
of one source gate. -/
theorem BoolGate.mapRefs_wellScoped
    {inputs sourceGates targetGates : ℕ}
    (f : Fin sourceGates → Fin targetGates)
    (horder : ∀ j g, j.val < g.val → (f j).val < (f g).val)
    (g : Fin sourceGates)
    (gate : BoolGate inputs sourceGates)
    (hgate : gate.WellScoped g) :
    (gate.mapRefs f).WellScoped (f g) := by
  cases gate with
  | input j => trivial
  | constant b => trivial
  | negate j => exact horder j g hgate
  | conj j k =>
      exact ⟨horder j g hgate.1, horder k g hgate.2⟩
  | disj j k =>
      exact ⟨horder j g hgate.1, horder k g hgate.2⟩
  | exclusiveOr j k =>
      exact ⟨horder j g hgate.1, horder k g hgate.2⟩

/-- The mapped prefix of a larger circuit has exactly the source
circuit's gate values, regardless of the other gates. -/
theorem BoolCircuit.evalGate_prefixExtension
    {inputs sourceOutputs targetOutputs sourceGates targetGates : ℕ}
    (source : BoolCircuit inputs sourceOutputs sourceGates)
    (target : BoolCircuit inputs targetOutputs targetGates)
    (f : Fin sourceGates → Fin targetGates)
    (horder : ∀ j g, j.val < g.val → (f j).val < (f g).val)
    (hsource : source.WellScoped)
    (hgate : ∀ g, target.gate (f g) =
      (source.gate g).mapRefs f)
    (x : Fin inputs → Bool) :
    ∀ g, target.evalGate x (f g) = source.evalGate x g := by
  have hstrong : ∀ t : ℕ, ∀ g : Fin sourceGates, g.val = t →
      target.evalGate x (f g) = source.evalGate x g := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro g hgt
        have hscope := hsource g
        cases hcase : source.gate g with
        | input j =>
            simp [BoolCircuit.evalGate, hgate g, hcase,
              BoolGate.mapRefs]
        | constant b =>
            simp [BoolCircuit.evalGate, hgate g, hcase,
              BoolGate.mapRefs]
        | negate j =>
            have hj : j.val < g.val := by
              simpa [BoolGate.WellScoped, hcase] using hscope
            have hfj := horder j g hj
            have hrec := ih j.val (by omega) j rfl
            conv_lhs =>
              rw [BoolCircuit.evalGate, hgate g, hcase]
              simp only [BoolGate.mapRefs, hfj, ↓reduceDIte, ↓reduceIte]
            conv_rhs =>
              rw [BoolCircuit.evalGate, hcase]
              simp only [hj, ↓reduceDIte, ↓reduceIte]
            exact congrArg (fun b : Bool => !b) hrec
        | conj j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [BoolGate.WellScoped, hcase] using hscope
            have hfj := horder j g hjk.1
            have hfk := horder k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs =>
              rw [BoolCircuit.evalGate, hgate g, hcase]
              simp only [BoolGate.mapRefs, hfj, hfk, ↓reduceDIte, ↓reduceIte]
            conv_rhs =>
              rw [BoolCircuit.evalGate, hcase]
              simp only [hjk.1, hjk.2, ↓reduceDIte, ↓reduceIte]
            exact congrArg₂ (· && ·) hj hk
        | disj j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [BoolGate.WellScoped, hcase] using hscope
            have hfj := horder j g hjk.1
            have hfk := horder k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs =>
              rw [BoolCircuit.evalGate, hgate g, hcase]
              simp only [BoolGate.mapRefs, hfj, hfk, ↓reduceDIte, ↓reduceIte]
            conv_rhs =>
              rw [BoolCircuit.evalGate, hcase]
              simp only [hjk.1, hjk.2, ↓reduceDIte, ↓reduceIte]
            exact congrArg₂ (· || ·) hj hk
        | exclusiveOr j k =>
            have hjk : j.val < g.val ∧ k.val < g.val := by
              simpa [BoolGate.WellScoped, hcase] using hscope
            have hfj := horder j g hjk.1
            have hfk := horder k g hjk.2
            have hj := ih j.val (by omega) j rfl
            have hk := ih k.val (by omega) k rfl
            conv_lhs =>
              rw [BoolCircuit.evalGate, hgate g, hcase]
              simp only [BoolGate.mapRefs, hfj, hfk, ↓reduceDIte, ↓reduceIte]
            conv_rhs =>
              rw [BoolCircuit.evalGate, hcase]
              simp only [hjk.1, hjk.2, ↓reduceDIte, ↓reduceIte]
            exact congrArg₂ Bool.xor hj hk
  intro g
  exact hstrong g.val g rfl

end FairDivision.FE
