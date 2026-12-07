import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryLabelCircuit
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryBoundaryCount
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitPrefixExtension
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# Actual boundary-corrected StrongSperner label circuit on unary words

Four gates per coordinate implement the manuscript's boundary rule:
`lower = exact0 OR exact1`, `notUpper = NOT exactM`, and the output
`lower OR (rawLabel AND notUpper)`. Since `M ≥ 2`, the two faces do
not overlap. The exact-count gates and raw label output are already
materialized in the prefix array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Gate count of the raw unary-label prefix. -/
def StrongSpernerCircuit.unaryRawGates
    {N M gates : ℕ} (_C : StrongSpernerCircuit N M gates) : ℕ :=
  N * unaryDecoderGates M + gates

/-- Index old gates and four new boundary gates per coordinate. -/
def unaryCorrectedGateCode (rawGates N : ℕ) :
    (Fin rawGates ⊕ (Fin N × Fin 4)) ≃
      Fin (rawGates + N * 4) :=
  (Equiv.sumCongr (Equiv.refl (Fin rawGates))
    finProdFinEquiv).trans finSumFinEquiv

/-- Embed one old gate into the corrected circuit. -/
def unaryCorrectedOldGate {rawGates N : ℕ}
    (g : Fin rawGates) : Fin (rawGates + N * 4) :=
  unaryCorrectedGateCode rawGates N (.inl g)

/-- Address of one new correction gate. -/
def unaryCorrectedBlockGate {rawGates N : ℕ}
    (i : Fin N) (slot : Fin 4) :
    Fin (rawGates + N * 4) :=
  unaryCorrectedGateCode rawGates N (.inr (i, slot))

/-- The exact-count gate for coordinate `i`, embedded into the
boundary-corrected circuit's old region. -/
def StrongSpernerCircuit.unaryExactRef
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N) (count : Fin (M + 1)) :
    Fin (C.unaryRawGates + N * 4) :=
  unaryCorrectedOldGate
    (FairDivision.FE.BoolCircuit.composeLeftGate
      (gb := gates)
      (finProdFinEquiv
        (i, unaryDecoderExactGate count 1)))

/-- The existing raw label output for coordinate `i`, embedded into
the corrected circuit's old region. -/
def StrongSpernerCircuit.unaryRawRef
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (i : Fin N) :
    Fin (C.unaryRawGates + N * 4) :=
  unaryCorrectedOldGate
    ((C.unaryRawLabelCircuit hM).output i)

/-- The complete corrected Boolean gate array on unary input digits. -/
def StrongSpernerCircuit.unaryCorrectedLabelCircuit
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) :
    FairDivision.FE.BoolCircuit (N * M) N
      (C.unaryRawGates + N * 4) where
  gate g :=
    match (unaryCorrectedGateCode C.unaryRawGates N).symm g with
    | .inl old =>
        ((C.unaryRawLabelCircuit hM).gate old).mapRefs
          unaryCorrectedOldGate
    | .inr (i, slot) =>
        if slot.val = 0 then
          .disj (C.unaryExactRef i (⟨0, by omega⟩ : Fin (M + 1)))
            (C.unaryExactRef i (⟨1, by omega⟩ : Fin (M + 1)))
        else if slot.val = 1 then
          .negate (C.unaryExactRef i (⟨M, by omega⟩ : Fin (M + 1)))
        else if slot.val = 2 then
          .conj (C.unaryRawRef hM i)
            (unaryCorrectedBlockGate i 1)
        else
          .disj (unaryCorrectedBlockGate i 0)
            (unaryCorrectedBlockGate i 2)
  output i := unaryCorrectedBlockGate i 3

/-- The finite source array uses the raw circuit's gate count plus
exactly four gates per coordinate. -/
theorem StrongSpernerCircuit.unaryCorrected_gateCount
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    C.unaryRawGates + N * 4 =
      N * unaryDecoderGates M + gates + N * 4 :=
  rfl

end FairDivision.FE.Hardness
