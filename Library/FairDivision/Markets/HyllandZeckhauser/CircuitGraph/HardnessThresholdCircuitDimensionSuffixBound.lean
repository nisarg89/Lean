import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeHeaderSemantic
import Mathlib.Tactic

/-!
# Source suffix after two successful dimension fields

Each public self-delimiting dimension consumes at least its unary
terminator. Thus an accepted two-field prefix leaves a strictly
shorter gate-table suffix, even if either field uses a noncanonical
binary body. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitDimensionSuffixBound

open CircuitSafeHeaderSemantic

/-- The table suffix following two accepted natural fields is at
least two Boolean symbols shorter than the original source word. -/
theorem dimensionSuffix_length_le
    (bits table : List Bool)
    (n m : ℕ)
    (h :
      FairDivision.FE.decodeRationalDimensionsPrefix
        bits = some ((n, m), table)) :
    table.length + 2 ≤ bits.length := by
  cases hf :
      FairDivision.FE.decodeLengthPrefixedNatPrefix
        bits with
  | none =>
      simp [FairDivision.FE.decodeRationalDimensionsPrefix,
        hf] at h
  | some nr =>
      rcases nr with ⟨n', rest⟩
      cases hs :
          FairDivision.FE.decodeLengthPrefixedNatPrefix
            rest with
      | none =>
          simp [FairDivision.FE.decodeRationalDimensionsPrefix,
            hf, hs] at h
      | some mr =>
          rcases mr with ⟨m', tail⟩
          have heq :
              ((n', m'), tail) =
                ((n, m), table) := by
            exact Option.some.inj
              (by simpa
                [FairDivision.FE.decodeRationalDimensionsPrefix,
                  hf, hs] using h)
          have htail : tail = table := congrArg Prod.snd heq
          subst table
          obtain ⟨k₁, body₁, _, _,
              hlen₁⟩ :=
            decoded_body_length_le_input
              bits n' rest hf
          obtain ⟨k₂, body₂, _, _,
              hlen₂⟩ :=
            decoded_body_length_le_input
              rest m' tail hs
          omega

end CircuitDimensionSuffixBound
end FairDivision.FE.Hardness
