import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import Mathlib.Tactic

/-!
# Public circuit-word parser in dimension/table stages

The physical producer reads the two dimensions before the gate
records. The public standalone decoder is factored in exactly that
order, with no extra interpretation layer. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitPublicWordBridge

/-- The public prefix codec is the public two-dimension parser
followed by the public finite gate-table parser. -/
theorem decodePureCircuitPrefix_eq_stages
    (bits : List Bool) :
    decodePureCircuitPrefix bits =
      (FairDivision.FE.decodeRationalDimensionsPrefix
        bits).bind
        (fun result =>
          (decodePureGateTable
            result.1.1 result.1.2
            result.2).map
            (fun parsed =>
              ((⟨result.1.1,
                  result.1.2,
                  ⟨parsed.1⟩⟩ :
                  PackedPureCircuit),
                parsed.2))) := by
  cases hfirst :
      FairDivision.FE.decodeLengthPrefixedNatPrefix
        bits with
  | none =>
      simp [decodePureCircuitPrefix,
        FairDivision.FE.decodeRationalDimensionsPrefix,
        hfirst]
  | some nr =>
      rcases nr with ⟨n, rest⟩
      cases hsecond :
          FairDivision.FE.decodeLengthPrefixedNatPrefix
            rest with
      | none =>
          simp [decodePureCircuitPrefix,
            FairDivision.FE.decodeRationalDimensionsPrefix,
            hfirst, hsecond]
      | some mr =>
          rcases mr with ⟨m, tableBits⟩
          cases htable : decodePureGateTable n m tableBits <;>
            simp [decodePureCircuitPrefix,
              FairDivision.FE.decodeRationalDimensionsPrefix,
              hfirst, hsecond, htable]

/-- Accepted dimensions and a complete accepted gate table are
precisely an accepted standalone public circuit word. -/
theorem decodePureCircuitWord_of_stages
    (bits tableBits : List Bool)
    (n m : ℕ)
    (table : Fin m → PureGate n)
    (hDim :
      FairDivision.FE.decodeRationalDimensionsPrefix
        bits = some ((n, m), tableBits))
    (hTable :
      decodePureGateTable n m tableBits =
        some (table, [])) :
    decodePureCircuitWord bits =
      some (⟨n, m, ⟨table⟩⟩ :
        PackedPureCircuit) := by
  rw [decodePureCircuitWord,
    decodePureCircuitPrefix_eq_stages]
  simp [hDim, hTable]

/-- A successful staged parse with a leftover gate-table suffix is
rejected by the public standalone word codec. -/
theorem decodePureCircuitWord_of_trailing
    (bits tableBits rest : List Bool)
    (n m : ℕ)
    (table : Fin m → PureGate n)
    (hDim :
      FairDivision.FE.decodeRationalDimensionsPrefix
        bits = some ((n, m), tableBits))
    (hTable :
      decodePureGateTable n m tableBits =
        some (table, rest))
    (hRest : rest ≠ []) :
    decodePureCircuitWord bits = none := by
  rw [decodePureCircuitWord,
    decodePureCircuitPrefix_eq_stages]
  simp [hDim, hTable, hRest]

end CircuitPublicWordBridge
end FairDivision.FE.Hardness
