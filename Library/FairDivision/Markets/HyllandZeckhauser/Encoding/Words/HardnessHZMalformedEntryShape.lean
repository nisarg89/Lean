import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZTaggedEntryLoopRAM

/-!
# Exact shapes of malformed rational-entry prefixes

The public HZ rational-entry parser reads a false terminator or repeated
three-bit `[true, tag, payload]` symbols. On failure, the remaining suffix
is exactly empty, a lone true marker, or a true marker with a tag but no
payload. This structural lemma supplies the finite malformed cases for
the total safe-read RAM proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZMalformedEntryShape

open HZTaggedEntryLoopRAM

/-- One of the three possible endings of a truncated entry. -/
def IsTruncatedSuffix (suffix : List Bool) : Prop :=
  suffix = [] ∨ suffix = [true] ∨
    ∃ tag : Bool, suffix = [true, tag]

/-- Every failed entry parse consumed only complete three-bit symbols
before reaching one of the three truncated endings. -/
theorem parse_none_truncated_shape
    (bits : List Bool)
    (h : FairDivision.FE.parseRationalEntryPrefix bits = none) :
    ∃ symbols : List (Bool ⊕ Bool),
      ∃ suffix : List Bool,
        bits = symbols.flatMap
          FairDivision.FE.rationalSymbolBits ++ suffix ∧
        IsTruncatedSuffix suffix := by
  match bits with
  | [] =>
      exact ⟨[], [], rfl, Or.inl rfl⟩
  | [false] =>
      simp [FairDivision.FE.parseRationalEntryPrefix] at h
  | [true] =>
      exact ⟨[], [true], rfl, Or.inr (Or.inl rfl)⟩
  | false :: _ :: _ =>
      simp [FairDivision.FE.parseRationalEntryPrefix] at h
  | [true, tag] =>
      exact ⟨[], [true, tag], rfl,
        Or.inr (Or.inr ⟨tag, rfl⟩)⟩
  | true :: tag :: payload :: tail =>
      have htail :
          FairDivision.FE.parseRationalEntryPrefix tail = none := by
        cases tag <;>
          simpa [FairDivision.FE.parseRationalEntryPrefix]
            using h
      obtain ⟨symbols, suffix, hshape, hshort⟩ :=
        parse_none_truncated_shape tail htail
      let first : Bool ⊕ Bool :=
        if tag then .inr payload else .inl payload
      refine ⟨first :: symbols, suffix, ?_, hshort⟩
      have hLift := congrArg
        (fun xs : List Bool => true :: tag :: payload :: xs) hshape
      cases tag <;>
        simpa [first, FairDivision.FE.rationalSymbolBits,
          List.flatMap_cons, List.append_assoc] using hLift
termination_by bits.length

/-- A truncated suffix has no legal entry terminator. -/
theorem truncated_suffix_rejected
    (suffix : List Bool)
    (h : IsTruncatedSuffix suffix) :
    FairDivision.FE.parseRationalEntryPrefix suffix = none := by
  rcases h with rfl | rfl | ⟨tag, rfl⟩
  · rfl
  · rfl
  · cases tag <;> rfl

/-- The three structural cases are an if-and-only-if description of
malformed entry prefixes. -/
theorem parse_none_iff_truncated_shape
    (bits : List Bool) :
    FairDivision.FE.parseRationalEntryPrefix bits = none ↔
      ∃ symbols : List (Bool ⊕ Bool),
        ∃ suffix : List Bool,
          bits = symbols.flatMap
            FairDivision.FE.rationalSymbolBits ++ suffix ∧
          IsTruncatedSuffix suffix := by
  constructor
  · exact parse_none_truncated_shape bits
  · rintro ⟨symbols, suffix, rfl, hshort⟩
    induction symbols with
    | nil =>
        simpa using truncated_suffix_rejected suffix hshort
    | cons first rest ih =>
        cases first with
        | inl b =>
            simpa [FairDivision.FE.rationalSymbolBits,
              FairDivision.FE.parseRationalEntryPrefix,
              List.flatMap_cons] using ih
        | inr b =>
            simpa [FairDivision.FE.rationalSymbolBits,
              FairDivision.FE.parseRationalEntryPrefix,
              List.flatMap_cons] using ih

end HZMalformedEntryShape
end FairDivision.FE.Hardness
