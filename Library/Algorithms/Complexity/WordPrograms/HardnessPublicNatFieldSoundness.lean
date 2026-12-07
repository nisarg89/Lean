import ArithmeticPrograms.Rational.RationalDimensionStream
import Mathlib.Tactic

/-!
# Structural soundness of the existing natural-field parser

The two proof bodies are moved unchanged from PublicNatFieldReaderRAM.
They depend on the actual parser, not on the RAM implementation. Keeping
this owner independent lets the existing FP validator use those semantics
without importing an unrelated unfinished machine proof.
-/

set_option autoImplicit false
namespace FairDivision.FE.Hardness.PublicNatFieldReaderRAM

/-- A successful unary parse exposes the literal run and terminator. -/
theorem parseUnarySize_sound (bits : List Bool) (n : ℕ) (rest : List Bool)
    (h : FairDivision.FE.parseUnarySize bits = some (n, rest)) :
    bits = List.replicate n true ++ false :: rest := by
  induction bits generalizing n rest with
  | nil => simp [FairDivision.FE.parseUnarySize] at h
  | cons b bits ih =>
      cases b with
      | false =>
          have hPair : (0, bits) = (n, rest) := by
            simpa [FairDivision.FE.parseUnarySize] using h
          cases hPair
          rfl
      | true =>
          cases hp : FairDivision.FE.parseUnarySize bits with
          | none => simp [FairDivision.FE.parseUnarySize, hp] at h
          | some pair =>
              rcases pair with ⟨m, tail⟩
              have hPair : (m + 1, tail) = (n, rest) := by
                simpa [FairDivision.FE.parseUnarySize, hp] using h
              have hRec := ih m tail hp
              rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
              simpa [List.replicate_succ] using congrArg (List.cons true) hRec

/-- Any successfully decoded public natural is one actual field followed
by precisely the reported suffix. No canonicality assumption is needed. -/
theorem decodeLengthPrefixedNatPrefix_sound (bits : List Bool) (value : ℕ) (tail : List Bool)
    (h : FairDivision.FE.decodeLengthPrefixedNatPrefix bits = some (value, tail)) :
    ∃ body : List Bool,
      bits = (List.replicate body.length true ++ false :: body) ++ tail ∧
      Computability.decodeNat body = value := by
  unfold FairDivision.FE.decodeLengthPrefixedNatPrefix at h
  cases hp : FairDivision.FE.parseUnarySize bits with
  | none => simp [hp] at h
  | some pair =>
      rcases pair with ⟨m, rest⟩
      by_cases hm : m ≤ rest.length
      · have hPair : (Computability.decodeNat (rest.take m), rest.drop m) = (value, tail) := by
          simpa [hp, hm] using h
        have hValue : Computability.decodeNat (rest.take m) = value := congrArg Prod.fst hPair
        have hTail : rest.drop m = tail := congrArg Prod.snd hPair
        refine ⟨rest.take m, ?_, hValue⟩
        rw [parseUnarySize_sound bits m rest hp]
        simp only [List.length_take, Nat.min_eq_left hm]
        rw [← hTail]
        simp [List.append_assoc]
      · simp [hp, hm] at h


end FairDivision.FE.Hardness.PublicNatFieldReaderRAM
