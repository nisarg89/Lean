import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingCanonicalOneEntryParserParent
import ArithmeticPrograms.Rational.RationalEntryFraming
import Lax808846Proofs.Frame

/-!
# One native rational-price step on arbitrary words

The existing uniform parser has two smaller proof boundaries: a complete
framed entry is decoded and stored; a malformed entry is consumed and rejected.
We specialize those native boundaries to the single-cell price array [0] and
index zero. The native command's syntactic frame condition retains count one.
This constructs the exact all-word step child of OneEntryParserParent without
assuming that child, a generic price-array traversal, or a new parser.

The command remains explicit until the unique native Step owner is checked.
Its accepted/rejected fields are precisely native step theorem specializations;
its frame field is decidable on the SAME existing finite Com syntax.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingCanonicalEntryStepParent

open FairDivision.FE FairDivision.FE.Hardness
open LiteralBitEmitterRAM HZTaggedEntryLoopRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

abbrev Word := List Bool

structure Children where
  step : Com
  count_not_written : "hz.price.count" ∉ step.wvars
  accepted : ∀ (B : ℕ) (symbols : List (Bool ⊕ Bool)) (tail : Word),
    2 < B → (bitWords (framedEntryBits symbols tail)).length < B →
    2 ^ (symbols.length + 1) < B →
    Spec B
      (fun σ => Represents "hz.price" [0] σ ∧ σ.vars "vec.i" = 0 ∧
        σ.inp = bitWords (framedEntryBits symbols tail) ∧
        σ.vars "input.remaining" = (bitWords (framedEntryBits symbols tail)).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B)
      step
      (fun σ τ =>
        Represents "hz.price" [decodeRationalSymbolsDirect symbols] τ ∧
        τ.vars "vec.i" = 1 ∧ τ.inp = bitWords tail ∧
        τ.vars "input.remaining" = (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧ τ.out = σ.out)
      (200 * symbols.length + 200)
  rejected : ∀ (B : ℕ) (bits : Word),
    2 ^ (bits.length + 1) < B → 1 < B →
    parseRationalEntryPrefix bits = none →
    Spec B
      (fun σ => Represents "hz.price" [0] σ ∧ σ.vars "vec.i" = 0 ∧
        σ.vars "hz.price.count" = 1 ∧ σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B)
      step
      (fun σ τ =>
        (τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧ τ.vars "input.valid" = 0) ∧
        τ.vars "vec.i" = 1 ∧ τ.out = σ.out)
      (100 * bits.length + 140)

/-- The actual all-word one-step guarantee follows by the public prefix
parser's complete/malformed dichotomy. Only framing and cost weakening are
new here; accepted/rejected semantics come from the native smaller children. -/
theorem step_spec (children : Children) (B : ℕ) (bits : Word)
    (hPower : 2 ^ (bits.length + 1) < B) (hOne : 1 < B) :
    Spec B
      (fun σ => Represents "hz.price" (List.replicate 1 0) σ ∧
        σ.vars "vec.i" = 0 ∧ σ.vars "hz.price.count" = 1 ∧
        σ.inp = bitWords bits ∧ σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B)
      children.step
      (fun σ τ => ExistingCanonicalOneEntryParserParent.Result bits τ ∧
        τ.vars "vec.i" = 1 ∧ τ.vars "hz.price.count" = 1 ∧ τ.out = σ.out)
      (250 * bits.length + 300) := by
  intro σ ⟨hRep, hIndex, hCount, hInput, hRemaining, hValid, hBounded⟩
  have hRepOne : Represents "hz.price" [0] σ := by simpa using hRep
  cases hEntry : parseRationalEntryPrefix bits with
  | none =>
      obtain ⟨τ, hRun, hResult, hIndexτ, hOut⟩ :=
        children.rejected B bits hPower hOne hEntry σ
          ⟨hRepOne, hIndex, hCount, hInput, hRemaining, hValid, hBounded⟩
      have hCountτ : τ.vars "hz.price.count" = 1 :=
        (hRun.frame_var "hz.price.count" children.count_not_written).trans hCount
      refine ⟨τ, hRun.mono (K' := 250 * bits.length + 300) (by omega), ?_, hIndexτ, hCountτ, hOut⟩
      simpa only [ExistingCanonicalOneEntryParserParent.Result, hEntry] using hResult
  | some entry =>
      rcases entry with ⟨symbols, tail⟩
      have hFramed : bits = framedEntryBits symbols tail :=
        parseRationalEntryPrefix_success_shape bits symbols tail hEntry
      have hSymbols : symbols.length ≤ bits.length := by
        rw [hFramed, HZPriceTableRAM.framedEntryBits_length]
        omega
      have hB : 2 < B := by
        have hPositive : 0 < 2 ^ bits.length := by positivity
        have hTwo : 2 ≤ 2 ^ (bits.length + 1) := by
          rw [pow_succ]
          omega
        exact hTwo.trans_lt hPower
      have hPowStep : 2 ^ bits.length ≤ 2 ^ (bits.length + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hLengthB : bits.length < B :=
        ((Nat.lt_two_pow_self (n := bits.length)).trans_le hPowStep).trans hPower
      have hEntryB : (bitWords (framedEntryBits symbols tail)).length < B := by
        simpa only [← hFramed, bitWords, List.length_map] using hLengthB
      have hTracksB : 2 ^ (symbols.length + 1) < B :=
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hSymbols 1)).trans_lt hPower
      obtain ⟨τ, hRun, hStored, hIndexτ, hInputτ, hRemainingτ, hValidτ, hOut⟩ :=
        children.accepted B symbols tail hB hEntryB hTracksB σ
          ⟨hRepOne, hIndex, by simpa only [hFramed] using hInput,
            by simpa only [hFramed] using hRemaining, hValid, hBounded⟩
      have hCountτ : τ.vars "hz.price.count" = 1 :=
        (hRun.frame_var "hz.price.count" children.count_not_written).trans hCount
      refine ⟨τ, hRun.mono (K' := 250 * bits.length + 300) (by omega), ?_, hIndexτ, hCountτ, hOut⟩
      simpa only [ExistingCanonicalOneEntryParserParent.Result, hEntry] using
        (show Represents "hz.price" [decodeRationalSymbolsDirect symbols] τ ∧
          τ.inp = bitWords tail ∧ τ.vars "input.remaining" = (bitWords tail).length ∧
          τ.vars "input.valid" = 1 from ⟨hStored, hInputτ, hRemainingτ, hValidτ⟩)

/-- Supplies root's exact while-composition child, leaving only the two
smaller native parser step boundaries and decidable syntactic frame field. -/
def oneEntryChildren (children : Children) : ExistingCanonicalOneEntryParserParent.Children where
  step := children.step
  step_spec := step_spec children

end FEBlueprint.ExistingCanonicalEntryStepParent

#print axioms FEBlueprint.ExistingCanonicalEntryStepParent.step_spec
#print axioms FEBlueprint.ExistingCanonicalEntryStepParent.oneEntryChildren
