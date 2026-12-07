import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitFiniteGateReplacement
import Mathlib.Data.Finset.Max

/-!
# Computable finite gate replacement for source reductions

A semantic gate replacement may use a classical choice of a matching
index. For an actual polynomial reduction, the index family is `Fin k`.
Searching that finite range and taking its least matching index gives
a fully computable gate array. Injectivity proves it is extensionally
equal to the simpler semantic replacement.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A computable replacement of gates at injectively indexed finite
addresses. The finite search has `k` candidates per gate. -/
def PureCircuit.replaceGatesFin
    {n gates k : ℕ}
    (C : PureCircuit n gates)
    (address : Fin k → Fin gates)
    (replacement : Fin k → PureGate n) :
    PureCircuit n gates where
  gate g :=
    let «matches» := Finset.univ.filter (fun i : Fin k => address i = g)
    if h : «matches».Nonempty then
      replacement («matches».min' h)
    else C.gate g

/-- The computable search chooses the designated replacement at
its matching gate address. -/
theorem PureCircuit.replaceGatesFin_at
    {n gates k : ℕ}
    (C : PureCircuit n gates)
    (address : Fin k → Fin gates)
    (replacement : Fin k → PureGate n)
    (hinj : Function.Injective address)
    (i : Fin k) :
    (C.replaceGatesFin address replacement).gate (address i) =
      replacement i := by
  let «matches» := Finset.univ.filter
    (fun j : Fin k => address j = address i)
  have hnon : «matches».Nonempty := by
    refine ⟨i, ?_⟩
    simp [«matches»]
  have hmem := Finset.min'_mem «matches» hnon
  have haddr : address («matches».min' hnon) = address i :=
    (Finset.mem_filter.mp hmem).2
  have hmin : «matches».min' hnon = i := hinj haddr
  change (if h : «matches».Nonempty then
    replacement («matches».min' h) else C.gate (address i)) =
      replacement i
  rw [dif_pos hnon, hmin]

/-- If no finite index names a gate, the computable array retains its
original gate there. -/
theorem PureCircuit.replaceGatesFin_away
    {n gates k : ℕ}
    (C : PureCircuit n gates)
    (address : Fin k → Fin gates)
    (replacement : Fin k → PureGate n)
    (g : Fin gates)
    (haway : ∀ i, address i ≠ g) :
    (C.replaceGatesFin address replacement).gate g = C.gate g := by
  let «matches» := Finset.univ.filter
    (fun i : Fin k => address i = g)
  have hnone : ¬ «matches».Nonempty := by
    rintro ⟨i, hi⟩
    exact haway i (Finset.mem_filter.mp hi).2
  change (if h : «matches».Nonempty then
    replacement («matches».min' h) else C.gate g) = C.gate g
  exact dif_neg hnone

/-- The finite search has the same gate at every address as the
classical semantic replacement. -/
theorem PureCircuit.replaceGatesFin_eq_replaceGates
    {n gates k : ℕ}
    (C : PureCircuit n gates)
    (address : Fin k → Fin gates)
    (replacement : Fin k → PureGate n)
    (hinj : Function.Injective address) :
    C.replaceGatesFin address replacement =
      C.replaceGates address replacement := by
  apply congrArg PureCircuit.mk
  funext g
  by_cases h : ∃ i : Fin k, address i = g
  · obtain ⟨i, hi⟩ := h
    subst g
    exact (C.replaceGatesFin_at address replacement hinj i).trans
      (C.replaceGates_at address replacement hinj i).symm
  · have haway : ∀ i, address i ≠ g := by
      intro i hi
      exact h ⟨i, hi⟩
    exact (C.replaceGatesFin_away address replacement g haway).trans
      (C.replaceGates_away address replacement g haway).symm

end FairDivision.FE.Hardness
