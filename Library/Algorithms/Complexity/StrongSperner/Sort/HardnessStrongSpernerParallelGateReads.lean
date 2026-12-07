import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelCircuit
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlock

/-!
# Locality of gate references in a parallel Boolean circuit

An input gate reads only its own copy's input. A gate reference names
only an earlier gate in the same copy. These facts let the Pure-Circuit
semantic proof require pure inputs for one good copy while allowing
all other copies to contain garbage.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An input read by a lifted gate belongs to its own copy. -/
theorem parallelBoolGate_usesInput
    {K inputs gates : ℕ}
    (copy : Fin K)
    (gate : FairDivision.FE.BoolGate inputs gates)
    (j : Fin (K * inputs))
    (hj : boolGateUsesInput (parallelBoolGate copy gate) j) :
    ∃ source : Fin inputs,
      boolGateUsesInput gate source ∧
      j = finProdFinEquiv (copy, source) := by
  cases gate with
  | input source =>
      exact ⟨source, rfl, hj⟩
  | constant b =>
      exact False.elim hj
  | negate k =>
      exact False.elim hj
  | conj k l =>
      exact False.elim hj
  | disj k l =>
      exact False.elim hj
  | exclusiveOr k l =>
      exact False.elim hj

/-- Every earlier-gate reference of a lifted gate is a reference to
the corresponding earlier source gate in that same copy. -/
theorem parallelBoolGate_reads
    {K inputs gates : ℕ}
    (copy : Fin K)
    (gate : FairDivision.FE.BoolGate inputs gates)
    (j : Fin (K * gates))
    (hj : boolGateReads (parallelBoolGate copy gate) j) :
    ∃ source : Fin gates,
      boolGateReads gate source ∧
      j = finProdFinEquiv (copy, source) := by
  cases gate with
  | input source =>
      exact False.elim hj
  | constant b =>
      exact False.elim hj
  | negate source =>
      exact ⟨source, rfl, hj⟩
  | conj left right =>
      rcases hj with hleft | hright
      · exact ⟨left, Or.inl rfl, hleft⟩
      · exact ⟨right, Or.inr rfl, hright⟩
  | disj left right =>
      rcases hj with hleft | hright
      · exact ⟨left, Or.inl rfl, hleft⟩
      · exact ⟨right, Or.inr rfl, hright⟩
  | exclusiveOr left right =>
      rcases hj with hleft | hright
      · exact ⟨left, Or.inl rfl, hleft⟩
      · exact ⟨right, Or.inr rfl, hright⟩

end FairDivision.FE.Hardness
