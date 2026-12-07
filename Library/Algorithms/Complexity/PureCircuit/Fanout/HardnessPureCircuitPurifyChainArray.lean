import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyChainFamily
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArray
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# Concrete finite gate array for all unary-input PURIFY chains

This extends any raw producer circuit with `q` PURIFY gates for every
unary input `(i,j)`. A chain gate emits one fresh leaf and one fresh
continuation wire. The first stage reads its base root; each later
stage reads the preceding continuation. All addresses are constructive
finite sum/product encodings.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Constructive code for one unary-input index and one PURIFY output
port (leaf or continuation). -/
def purifyChainPortCode (N M q : ℕ) :
    ((Fin N × Fin M) × (Fin q × Bool)) ≃
      Fin ((N * M) * (q * 2)) :=
  (Equiv.prodCongr finProdFinEquiv
    ((Equiv.prodCongr (Equiv.refl (Fin q))
      finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finProdFinEquiv

/-- Explicit finite code for all old and newly produced wires. -/
def purifyChainWireCode (baseWires N M q : ℕ) :
    (Fin baseWires ⊕ ((Fin N × Fin M) × (Fin q × Bool))) ≃
      Fin (baseWires + (N * M) * (q * 2)) :=
  (Equiv.sumCongr (Equiv.refl (Fin baseWires))
    (purifyChainPortCode N M q)).trans finSumFinEquiv

/-- Explicit finite code for all old gates and the PURIFY gates. -/
def purifyChainGateCode (baseGates N M q : ℕ) :
    (Fin baseGates ⊕ ((Fin N × Fin M) × Fin q)) ≃
      Fin (baseGates + (N * M) * q) :=
  (Equiv.sumCongr (Equiv.refl (Fin baseGates))
    ((Equiv.prodCongr finProdFinEquiv
      (Equiv.refl (Fin q))).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- The stage wire at time zero is the named base root. Every positive
stage is the continuation output of the preceding PURIFY gate. -/
def purifyChainStageWire
    {baseWires N M q : ℕ}
    (root : Fin N × Fin M → Fin baseWires)
    (i : Fin N × Fin M)
    (t : Fin (q + 1)) :
    Fin (baseWires + (N * M) * (q * 2)) :=
  if ht : t.val = 0 then
    purifyChainWireCode baseWires N M q (.inl (root i))
  else
    purifyChainWireCode baseWires N M q
      (.inr (i, (⟨t.val - 1, by omega⟩, true)))

/-- The leaf output of one chain gate. -/
def purifyChainLeafWire
    {baseWires N M q : ℕ}
    (i : Fin N × Fin M) (g : Fin q) :
    Fin (baseWires + (N * M) * (q * 2)) :=
  purifyChainWireCode baseWires N M q
    (.inr (i, (g, false)))

/-- Extend the base circuit by every actual PURIFY-chain gate. -/
def purifyChainRawCircuit
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root : Fin N × Fin M → Fin baseWires) :
    PureCircuit
      (baseWires + (N * M) * (q * 2))
      (baseGates + (N * M) * q) where
  gate h :=
    match (purifyChainGateCode baseGates N M q).symm h with
    | .inl g =>
        (base.gate g).mapWires
          (fun u => purifyChainWireCode baseWires N M q (.inl u))
    | .inr (i, g) =>
        purifyChainGate (purifyChainStageWire root i)
          (purifyChainLeafWire i) g

/-- Every named chain gate occurs exactly at its constructive address. -/
theorem purifyChainRawCircuit_gate
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root : Fin N × Fin M → Fin baseWires)
    (i : Fin N × Fin M) (g : Fin q) :
    (purifyChainRawCircuit base root).gate
      (purifyChainGateCode baseGates N M q (.inr (i, g))) =
    purifyChainGate (purifyChainStageWire root i)
      (purifyChainLeafWire i) g := by
  simp [purifyChainRawCircuit]

/-- Any solution of this actual finite array has the manuscript's
`K - NM` simultaneously pure copies. -/
theorem purifyChainRawCircuit_goodCopies_card_ge
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root : Fin N × Fin M → Fin baseWires)
    (value : Fin (baseWires + (N * M) * (q * 2)) → PureValue)
    (hvalue : (purifyChainRawCircuit base root).IsSolution value) :
    (q + 1) - N * M ≤
      (goodPurificationCopies (q + 1)
        (purifyChainFamilyCopies
          (purifyChainStageWire root)
          purifyChainLeafWire value)).card := by
  apply purifyChainFamily_goodCopies_card_ge
    (purifyChainRawCircuit base root)
    (purifyChainStageWire root)
    purifyChainLeafWire value hvalue
  intro i g
  exact ⟨purifyChainGateCode baseGates N M q (.inr (i, g)),
    purifyChainRawCircuit_gate base root i g⟩

/-- A pure base root is copied into every numbered leaf of the actual
finite chain array. -/
theorem purifyChainRawCircuit_copy_of_pureRoot
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root : Fin N × Fin M → Fin baseWires)
    (value : Fin (baseWires + (N * M) * (q * 2)) → PureValue)
    (hvalue : (purifyChainRawCircuit base root).IsSolution value)
    (i : Fin N × Fin M) (b : PureValue)
    (hb : b.IsPure)
    (hroot : value (purifyChainWireCode baseWires N M q
      (.inl (root i))) = b)
    (k : Fin (q + 1)) :
    purifyChainFamilyCopies
      (purifyChainStageWire root)
      purifyChainLeafWire value i k = b := by
  refine purifyChainFamily_copy_of_pureRoot
    (purifyChainRawCircuit base root)
    (purifyChainStageWire root)
    purifyChainLeafWire value hvalue ?_ i b hb ?_ k
  · intro j g
    exact ⟨purifyChainGateCode baseGates N M q (.inr (j, g)),
      purifyChainRawCircuit_gate base root j g⟩
  · simpa [purifyChainStageWire] using hroot

end FairDivision.FE.Hardness
