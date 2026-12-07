import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed

/-!
# Replacing a finite family of Pure-Circuit gates

The final FE hardness circuit changes only the input side of one NOT
constraint per unary root. This generic operation records the required
injectivity of gate addresses and keeps the producer promise available
whenever the replacement gates retain their old output sets.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open scoped Classical

/-- Simultaneously replace the gates at an injectively indexed family
of finite addresses. -/
noncomputable def PureCircuit.replaceGates
    {n gates : ℕ} {α : Type*}
    (C : PureCircuit n gates)
    (address : α → Fin gates)
    (replacement : α → PureGate n) : PureCircuit n gates where
  gate g :=
    if h : ∃ i : α, address i = g then
      replacement (Classical.choose h)
    else C.gate g

/-- A designated replacement occupies its own address. -/
theorem PureCircuit.replaceGates_at
    {n gates : ℕ} {α : Type*}
    (C : PureCircuit n gates)
    (address : α → Fin gates)
    (replacement : α → PureGate n)
    (hinj : Function.Injective address)
    (i : α) :
    (C.replaceGates address replacement).gate (address i) =
      replacement i := by
  classical
  have hex : ∃ j : α, address j = address i := ⟨i, rfl⟩
  change (if h : ∃ j : α, address j = address i then
    replacement (Classical.choose h) else C.gate (address i)) =
      replacement i
  rw [dif_pos hex]
  exact congrArg replacement
    (hinj (Classical.choose_spec hex))

/-- Every gate outside the finite replacement address family is
literally the original gate. -/
theorem PureCircuit.replaceGates_away
    {n gates : ℕ} {α : Type*}
    (C : PureCircuit n gates)
    (address : α → Fin gates)
    (replacement : α → PureGate n)
    (g : Fin gates)
    (haway : ∀ i : α, address i ≠ g) :
    (C.replaceGates address replacement).gate g = C.gate g := by
  classical
  have hno : ¬ ∃ i : α, address i = g := by
    rintro ⟨i, hi⟩
    exact haway i hi
  simp [PureCircuit.replaceGates, hno]

/-- Replacing input connections leaves every gate's set of produced
wires unchanged when this holds at the designated gates. -/
theorem PureCircuit.replaceGates_outputs_eq
    {n gates : ℕ} {α : Type*}
    (C : PureCircuit n gates)
    (address : α → Fin gates)
    (replacement : α → PureGate n)
    (hinj : Function.Injective address)
    (houtputs : ∀ i,
      (replacement i).outputs = (C.gate (address i)).outputs)
    (g : Fin gates) :
    ((C.replaceGates address replacement).gate g).outputs =
      (C.gate g).outputs := by
  classical
  by_cases h : ∃ i : α, address i = g
  · obtain ⟨i, hi⟩ := h
    rw [← hi, C.replaceGates_at address replacement hinj]
    exact houtputs i
  · rw [C.replaceGates_away address replacement g]
    intro i hgi
    exact h ⟨i, hgi⟩

/-- The one-producer promise survives a finite gate replacement that
changes only input connections and preserves gate well-formedness. -/
theorem PureCircuit.replaceGates_producerWellFormed
    {n gates : ℕ} {α : Type*}
    (C : PureCircuit n gates)
    (address : α → Fin gates)
    (replacement : α → PureGate n)
    (hinj : Function.Injective address)
    (hC : C.ProducerWellFormed)
    (hreplacement : ∀ i, (replacement i).WellFormed)
    (houtputs : ∀ i,
      (replacement i).outputs = (C.gate (address i)).outputs) :
    (C.replaceGates address replacement).ProducerWellFormed := by
  constructor
  · intro g
    classical
    by_cases h : ∃ i : α, address i = g
    · obtain ⟨i, hi⟩ := h
      rw [← hi, C.replaceGates_at address replacement hinj]
      exact hreplacement i
    · rw [C.replaceGates_away address replacement g]
      · exact hC.1 g
      · intro i hgi
        exact h ⟨i, hgi⟩
  · intro v
    simpa only [C.replaceGates_outputs_eq address replacement
      hinj houtputs] using hC.2 v

/-- A solution of the replaced circuit satisfies every replacement
constraint at its designated address. -/
theorem PureCircuit.replaceGates_replacement_satisfied
    {n gates : ℕ} {α : Type*}
    (C : PureCircuit n gates)
    (address : α → Fin gates)
    (replacement : α → PureGate n)
    (hinj : Function.Injective address)
    (value : Fin n → PureValue)
    (hvalue : (C.replaceGates address replacement).IsSolution value)
    (i : α) :
    (replacement i).IsSatisfied value := by
  simpa only [C.replaceGates_at address replacement hinj i] using
    hvalue (address i)

/-- All untouched original constraints remain satisfied in a
solution of the replaced circuit. -/
theorem PureCircuit.replaceGates_base_satisfied_away
    {n gates : ℕ} {α : Type*}
    (C : PureCircuit n gates)
    (address : α → Fin gates)
    (replacement : α → PureGate n)
    (value : Fin n → PureValue)
    (hvalue : (C.replaceGates address replacement).IsSolution value)
    (g : Fin gates)
    (haway : ∀ i : α, address i ≠ g) :
    (C.gate g).IsSatisfied value := by
  simpa only [C.replaceGates_away address replacement g haway] using
    hvalue g

end FairDivision.FE.Hardness
