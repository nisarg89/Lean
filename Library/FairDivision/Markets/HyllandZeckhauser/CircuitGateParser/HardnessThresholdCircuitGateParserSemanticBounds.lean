import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeHeaderSemantic
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import Mathlib.Tactic

/-!
# Consumption bounds for the public circuit parser

Every successful framed natural consumes at least its unary
terminator. This strict suffix decrease supplies the physical
length bound for each wire field and the two dimension fields. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateParserSemanticBounds

open CircuitSafeHeaderSemantic

/-- A successful public natural field leaves a strictly shorter
Boolean suffix. -/
theorem naturalHeader_suffix_lt
    (bits : List Bool) (n : ℕ)
    (tail : List Bool)
    (h :
      FairDivision.FE.decodeLengthPrefixedNatPrefix
        bits = some (n, tail)) :
    tail.length < bits.length := by
  obtain ⟨k, body, _, _, hlen⟩ :=
    decoded_body_length_le_input
      bits n tail h
  omega

/-- A successful bounded wire-index parse also consumes at least one
Boolean source symbol. -/
theorem wireIndex_suffix_lt
    (n : ℕ) (bits : List Bool)
    (u : Fin n) (tail : List Bool)
    (h :
      decodePureWireIndexPrefix n bits =
        some (u, tail)) :
    tail.length < bits.length := by
  unfold decodePureWireIndexPrefix at h
  cases hd :
      FairDivision.FE.decodeLengthPrefixedNatPrefix
        bits with
  | none =>
      simp [hd] at h
  | some kt =>
      rcases kt with ⟨k, rest⟩
      by_cases hk : k < n
      · simp [hd, hk] at h
        rcases h with ⟨_, htail⟩
        subst tail
        exact naturalHeader_suffix_lt
          bits k rest hd
      · simp [hd, hk] at h

/-- Both successful public dimension fields leave a strictly shorter
gate-table suffix than the whole source word. -/
theorem twoDimensions_suffix_lt
    (bits : List Bool) (n m : ℕ)
    (table : List Bool)
    (h :
      FairDivision.FE.decodeRationalDimensionsPrefix
        bits = some ((n, m), table)) :
    table.length + 2 ≤ bits.length := by
  unfold FairDivision.FE.decodeRationalDimensionsPrefix
    at h
  cases hn :
      FairDivision.FE.decodeLengthPrefixedNatPrefix
        bits with
  | none =>
      simp [hn] at h
  | some nr =>
      rcases nr with ⟨n', rest⟩
      cases hm :
          FairDivision.FE.decodeLengthPrefixedNatPrefix
            rest with
      | none =>
          simp [hn, hm] at h
      | some mr =>
          rcases mr with ⟨m', table'⟩
          simp [hn, hm] at h
          have htable : table' = table := h.2
          have hfirst :=
            naturalHeader_suffix_lt
              bits n' rest hn
          have hsecond :=
            naturalHeader_suffix_lt
              rest m' table' hm
          rw [htable] at hsecond
          omega

/-- The public standalone circuit decoder can only accept an empty
suffix after its finite gate table. -/
theorem acceptedCircuit_has_no_suffix
    (bits : List Bool) (C : PackedPureCircuit)
    (h : decodePureCircuitWord bits = some C) :
    decodePureCircuitPrefix bits =
      some (C, []) := by
  unfold decodePureCircuitWord at h
  cases hp : decodePureCircuitPrefix bits with
  | none =>
      simp [hp] at h
  | some cr =>
      rcases cr with ⟨C', rest⟩
      have hparts : rest = [] ∧ C' = C := by
        simpa [hp] using h
      exact congrArg some (Prod.ext hparts.2 hparts.1)

end CircuitGateParserSemanticBounds
end FairDivision.FE.Hardness
