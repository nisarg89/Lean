import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerCanonicalStreamCoreFP

/-!
# Existing rational-entry canonicality parent

The native canonical-stream proof uses only an actual FP word normalizer
and its all-word equation for the existing tagged rational grammar. The
children below state precisely these two endpoints of the existing
SpernerCanonicalEntryRAM.run, without importing its unfinished RAM workers.
They do not assume canonicality, parser success, or the desired range theorem.
The predicate body and range proof are the native consumer's own argument.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingCanonicalEntryParent

open Complexity Complexity.Tactic.PolyTime
open FairDivision.FE FairDivision.FE.Hardness
open FairDivision.FE.SpernerCanonicalStreamFP
open FairDivision.Optimization

/-- Literal semantic target already defined by the native normalizer. -/
def normalized (bits : Word) : Word :=
  match parseRationalEntryPrefix bits with
  | none => []
  | some (symbols, _) => rationalEntryBits
      (decodeRationalSymbolsDirect symbols)

structure Children where
  run : Word → Word
  run_mem_FP : run ∈ FP
  run_eq : ∀ bits, run bits = normalized bits

def CanonicalEntry (children : Children) (bits : Word) : Prop :=
  children.run bits ≠ [] ∧
    entryPrefix bits = children.run bits

noncomputable instance (children : Children) : DecidablePred (CanonicalEntry children) :=
  Classical.decPred _

theorem canonicalEntry_pred (children : Children) : FPPred (CanonicalEntry children) := by
  exact ((FPPred.eq (UnaryFn.length children.run_mem_FP)
    (UnaryFn.const 0)).not.and
    (FPWordPredicates.wordEq entryPrefix_mem_FP children.run_mem_FP)).of_iff
      (fun bits => by simp [CanonicalEntry, List.length_eq_zero_iff])

/-- Exact range characterization, with the suffix kept literally. -/
theorem canonicalEntry_iff (children : Children) (bits : Word) :
    CanonicalEntry children bits ↔ ∃ q : ℚ, bits = rationalEntryBits q ++ entrySkip bits := by
  rw [CanonicalEntry, children.run_eq]
  cases h : parseRationalEntryPrefix bits with
  | none =>
      constructor
      · simp [normalized,h]
      · rintro ⟨q,hq⟩
        have hDecode : decodeRationalEntryPrefix bits = some (q, entrySkip bits) := calc
          _ = decodeRationalEntryPrefix (rationalEntryBits q ++ entrySkip bits) :=
            congrArg decodeRationalEntryPrefix hq
          _ = some (q, entrySkip bits) := decodeRationalEntryPrefix_append q _
        rw [decodeRationalEntryPrefix_direct, h] at hDecode
        simp at hDecode
  | some parsed =>
      rcases parsed with ⟨symbols,tail⟩
      have hSplit := entrySplit_of_parse bits symbols tail h
      have hReconstruct : entryPrefix bits ++ entrySkip bits = bits :=
        List.take_append_drop (3 * symbolCount bits + 1) bits
      constructor
      · rintro ⟨_,hCanon⟩
        have hCode : entryPrefix bits = rationalEntryBits (decodeRationalSymbolsDirect symbols) := by
          simpa [normalized,h] using hCanon
        refine ⟨decodeRationalSymbolsDirect symbols, ?_⟩
        calc
          bits = entryPrefix bits ++ entrySkip bits := hReconstruct.symm
          _ = rationalEntryBits (decodeRationalSymbolsDirect symbols) ++ entrySkip bits :=
            congrArg (fun «prefix» => «prefix» ++ entrySkip bits) hCode
      · rintro ⟨q,hq⟩
        have hDecode : decodeRationalEntryPrefix bits = some (q, entrySkip bits) := calc
          _ = decodeRationalEntryPrefix (rationalEntryBits q ++ entrySkip bits) :=
            congrArg decodeRationalEntryPrefix hq
          _ = some (q, entrySkip bits) := decodeRationalEntryPrefix_append q _
        rw [decodeRationalEntryPrefix_direct, h] at hDecode
        have hQ : decodeRationalSymbolsDirect symbols = q := by
          simpa using congrArg (Option.map Prod.fst) hDecode
        refine ⟨?_, ?_⟩
        · simp [normalized,h,hQ,rationalEntryBits]
        · have hPrefix : entryPrefix bits = rationalEntryBits q :=
            List.append_cancel_right (hReconstruct.trans hq)
          simpa [normalized,h,hQ] using hPrefix

end FEBlueprint.ExistingCanonicalEntryParent

#print axioms FEBlueprint.ExistingCanonicalEntryParent.canonicalEntry_pred
#print axioms FEBlueprint.ExistingCanonicalEntryParent.canonicalEntry_iff
