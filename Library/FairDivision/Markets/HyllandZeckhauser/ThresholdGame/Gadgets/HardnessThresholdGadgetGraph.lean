import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGateSoundness
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A finite threshold graph for each restricted Pure-Circuit

The vertex address space reserves four auxiliary slots per gate. PURIFY uses
all four, including the unlabeled intermediate vertex in DFHM24 Figure 2.
NOT and NOR use an isolated directed four-cycle on their reserved slots; its
vertices can all take rational value `1/2`. The graph construction is finite
and explicit. Correctness, degree bounds, word serialization, and FP running
cost are separate theorems.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Original circuit vertices plus four auxiliary slots per gate. -/
abbrev ThresholdGadgetVertex (n m : ℕ) := Fin n ⊕ (Fin m × Fin 4)

/-- The existing Mathlib sum/product equivalences give a direct contiguous
address space for the threshold graph. -/
def thresholdGadgetVertexEquiv (n m : ℕ) :
    ThresholdGadgetVertex n m ≃ Fin (n + m * 4) :=
  (Equiv.sumCongr (Equiv.refl (Fin n))
    (finProdFinEquiv : Fin m × Fin 4 ≃ Fin (m * 4))).trans finSumFinEquiv

def thresholdOriginal {n m : ℕ} (v : Fin n) : ThresholdGadgetVertex n m :=
  Sum.inl v

def thresholdAux {n m : ℕ} (g : Fin m) (slot : Fin 4) :
    ThresholdGadgetVertex n m :=
  Sum.inr (g, slot)

/-- Harmless rationally solvable filler for a non-PURIFY gate's four slots. -/
def thresholdUnusedCycle {n m : ℕ} (g : Fin m) :
    Finset (ThresholdGadgetVertex n m × ThresholdGadgetVertex n m) :=
  {(thresholdAux g 0, thresholdAux g 1),
   (thresholdAux g 1, thresholdAux g 2),
   (thresholdAux g 2, thresholdAux g 3),
   (thresholdAux g 3, thresholdAux g 0)}

/-- The exact edge contribution of a single Pure-Circuit gate. For PURIFY,
slots 0,1,2,3 denote `a,b,d,c`; `d` is unlabeled in the source figure. -/
def thresholdGateEdges {n m : ℕ} (g : Fin m) : PureGate n →
    Finset (ThresholdGadgetVertex n m × ThresholdGadgetVertex n m)
  | .neg u v =>
      {(thresholdOriginal u, thresholdOriginal v)} ∪ thresholdUnusedCycle g
  | .nor u v w =>
      {(thresholdOriginal u, thresholdOriginal w),
       (thresholdOriginal v, thresholdOriginal w)} ∪ thresholdUnusedCycle g
  | .purify u v w =>
      {(thresholdOriginal u, thresholdAux g 0),
       (thresholdAux g 0, thresholdAux g 1),
       (thresholdAux g 1, thresholdAux g 2),
       (thresholdAux g 2, thresholdOriginal w),
       (thresholdOriginal u, thresholdAux g 3),
       (thresholdAux g 1, thresholdAux g 3),
       (thresholdAux g 3, thresholdOriginal v)}

/-- The union of all gate edges, before transporting to contiguous indices. -/
def thresholdGadgetEdges {n m : ℕ} (C : PureCircuit n m) :
    Finset (ThresholdGadgetVertex n m × ThresholdGadgetVertex n m) :=
  Finset.univ.biUnion (fun g => thresholdGateEdges g (C.gate g))

/-- The concrete finite graph produced by the gate replacement. -/
def thresholdGraphOfPureCircuit {n m : ℕ} (C : PureCircuit n m) :
    ThresholdGraph (n + m * 4) where
  edge i j := decide <|
    ((thresholdGadgetVertexEquiv n m).symm i,
      (thresholdGadgetVertexEquiv n m).symm j) ∈ thresholdGadgetEdges C

end FairDivision.FE.Hardness
