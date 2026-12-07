import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorFiniteArray
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorWireFreshness
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Parallel robust bitonic sorter gate array

The manuscript sorts one copy-label sequence per coordinate. This
constructor appends the fixed five-gate bitonic comparator network for
every coordinate to any old raw Pure-Circuit. All new gate and wire
addresses are finite product tags. The symbolic final wire map records
the sorted outputs needed for feedback into the original unary roots.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Number of fixed comparator steps for a sequence of length `K`. -/
def paperSorterSteps (K : ℕ) : ℕ :=
  (paperBitonicSteps K).length

/-- The old wires and five new wires for each comparator in each
coordinate's network. -/
def parallelSorterWireCode
    (oldWires N K : ℕ) :
    (Fin oldWires ⊕ ((Fin N × Fin (paperSorterSteps K)) × Fin 5)) ≃
      Fin (oldWires + (N * paperSorterSteps K) * 5) :=
  (Equiv.sumCongr (Equiv.refl (Fin oldWires))
    ((Equiv.prodCongr finProdFinEquiv
      (Equiv.refl (Fin 5))).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- The old gates and five new gates per comparator. -/
def parallelSorterGateCode
    (oldGates N K : ℕ) :
    (Fin oldGates ⊕ ((Fin N × Fin (paperSorterSteps K)) × Fin 5)) ≃
      Fin (oldGates + (N * paperSorterSteps K) * 5) :=
  (Equiv.sumCongr (Equiv.refl (Fin oldGates))
    ((Equiv.prodCongr finProdFinEquiv
      (Equiv.refl (Fin 5))).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- Embed one old raw wire into the sorter extension. -/
def parallelSorterOldWire
    {oldWires N K : ℕ} (w : Fin oldWires) :
    Fin (oldWires + (N * paperSorterSteps K) * 5) :=
  parallelSorterWireCode oldWires N K (.inl w)

/-- The five named output wires of a particular comparator. -/
def parallelSorterFreshWire
    {oldWires N K : ℕ}
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (slot : Fin 5) :
    Fin (oldWires + (N * paperSorterSteps K) * 5) :=
  parallelSorterWireCode oldWires N K
    (.inr ((coordinate, step), slot))

/-- Total fresh-wire lookup used by the recursive comparator-list
constructor. Out-of-range calls use an old sentinel; the constructor
only calls indices below the step count. -/
def parallelSorterOutputWire
    {oldWires N K : ℕ}
    (hOld : 0 < oldWires)
    (coordinate : Fin N)
    (step : ℕ) (slot : Fin 5) :
    Fin (oldWires + (N * paperSorterSteps K) * 5) :=
  if h : step < paperSorterSteps K then
    parallelSorterFreshWire coordinate ⟨step, h⟩ slot
  else parallelSorterOldWire (⟨0, hOld⟩ : Fin oldWires)

/-- Actual input wire of copy `copy` in coordinate `coordinate`'s
sorting network. -/
def parallelSorterBefore
    {oldWires N K : ℕ}
    (labelWire : Fin N → Fin K → Fin oldWires)
    (coordinate : Fin N) (copy : Fin K) :
    Fin (oldWires + (N * paperSorterSteps K) * 5) :=
  parallelSorterOldWire (labelWire coordinate copy)

/-- The symbolic wire carrying one final sorted value. -/
def parallelSorterFinalWire
    {oldWires N K : ℕ}
    (hOld : 0 < oldWires)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (coordinate : Fin N) (rank : Fin K) :
    Fin (oldWires + (N * paperSorterSteps K) * 5) :=
  (comparatorNetworkConstruction
    (paperBitonicSteps K) 0
    (parallelSorterBefore labelWire coordinate)
    (parallelSorterOutputWire hOld coordinate)).2 rank

/-- One actual finite gate array for all coordinate sorters after an
old raw source circuit. -/
def parallelSorterRawCircuit
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires) :
    PureCircuit
      (oldWires + (N * paperSorterSteps K) * 5)
      (oldGates + (N * paperSorterSteps K) * 5) where
  gate address :=
    match (parallelSorterGateCode oldGates N K).symm address with
    | .inl old =>
        (base.gate old).mapWires parallelSorterOldWire
    | .inr ((coordinate, step), slot) =>
        (comparatorNetworkCircuit
          (paperBitonicSteps K)
          (parallelSorterBefore labelWire coordinate)
          (parallelSorterOutputWire hOld coordinate)).gate
          (finProdFinEquiv (step, slot))

/-- The old circuit gates occur unchanged up to the wire embedding. -/
theorem parallelSorterRawCircuit_base_gate
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (old : Fin oldGates) :
    (parallelSorterRawCircuit hOld base labelWire).gate
      (parallelSorterGateCode oldGates N K (.inl old)) =
      (base.gate old).mapWires parallelSorterOldWire := by
  simp [parallelSorterRawCircuit]

/-- Every new sorter gate appears at its explicit coordinate, step,
and slot address. -/
theorem parallelSorterRawCircuit_sorter_gate
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K)) (slot : Fin 5) :
    (parallelSorterRawCircuit hOld base labelWire).gate
      (parallelSorterGateCode oldGates N K
        (.inr ((coordinate, step), slot))) =
      (comparatorNetworkCircuit
        (paperBitonicSteps K)
        (parallelSorterBefore labelWire coordinate)
        (parallelSorterOutputWire hOld coordinate)).gate
          (finProdFinEquiv (step, slot)) := by
  simp [parallelSorterRawCircuit]

end FairDivision.FE.Hardness
