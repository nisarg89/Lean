import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceEntryRAM
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPricePrefixCost

/-!
# Accepted HZ answer words as exact entry traces

A successful answer word is a concatenation of framed rational symbol
streams: `A²` allocation entries followed by `A` prices. This trace fixes
the exact source blocks that the RAM decoder traverses. The erasure theorem
identifies the trace with the existing total price-only parser on all words.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZEntryTrace

open HZTaggedEntryLoopRAM

/-- A known-length stream of tagged rational symbol lists. -/
structure EntryTrace where
  symbols : List (List (Bool ⊕ Bool))
  rest : List Bool

/-- Parse exactly `count` rational symbol blocks, retaining the raw
symbols rather than immediately constructing rationals. -/
def decodeEntryTrace : ℕ → List Bool → Option EntryTrace
  | 0, bits => some ⟨[], bits⟩
  | count + 1, bits => do
      let (symbols, rest) ←
        FairDivision.FE.parseRationalEntryPrefix bits
      let tail ← decodeEntryTrace count rest
      pure ⟨symbols :: tail.symbols, tail.rest⟩

/-- Forgetting raw symbols and applying the direct rational decoder
recovers the public known-length parser, even on malformed input. -/
theorem decodeEntryTrace_erase
    (count : ℕ) (bits : List Bool) :
    (decodeEntryTrace count bits).map
      (fun trace =>
        (trace.symbols.map decodeRationalSymbolsDirect,
          trace.rest)) =
      FairDivision.FE.decodeRationalEntries count bits := by
  induction count generalizing bits with
  | zero => rfl
  | succ count ih =>
      cases hfirst : FairDivision.FE.parseRationalEntryPrefix bits with
      | none =>
          simp [decodeEntryTrace,
            FairDivision.FE.decodeRationalEntries,
            decodeRationalEntryPrefix_direct, hfirst]
      | some pair =>
          rcases pair with ⟨symbols, rest⟩
          cases htail : decodeEntryTrace count rest with
          | none =>
              have herase := ih rest
              rw [htail] at herase
              simp [decodeEntryTrace,
                FairDivision.FE.decodeRationalEntries,
                decodeRationalEntryPrefix_direct,
                hfirst, htail, ← herase]
          | some trace =>
              have herase := ih rest
              rw [htail] at herase
              simp [decodeEntryTrace,
                FairDivision.FE.decodeRationalEntries,
                decodeRationalEntryPrefix_direct,
                hfirst, htail, ← herase]

/-- Every successful trace has the requested number of framed entries. -/
theorem decodeEntryTrace_count
    (count : ℕ) (bits : List Bool) (trace : EntryTrace)
    (h : decodeEntryTrace count bits = some trace) :
    trace.symbols.length = count := by
  induction count generalizing bits trace with
  | zero =>
      simp [decodeEntryTrace] at h
      cases h
      rfl
  | succ count ih =>
      cases hfirst : FairDivision.FE.parseRationalEntryPrefix bits with
      | none => simp [decodeEntryTrace, hfirst] at h
      | some pair =>
          rcases pair with ⟨symbols, rest⟩
          cases htail : decodeEntryTrace count rest with
          | none => simp [decodeEntryTrace, hfirst, htail] at h
          | some tail =>
              have htrace : trace =
                  ⟨symbols :: tail.symbols, tail.rest⟩ := by
                simpa [decodeEntryTrace, hfirst, htail]
                  using h.symm
              subst trace
              simpa using congrArg Nat.succ
                (ih rest tail htail)

/-- Successful parsing determines a literal concatenation of source
framed blocks, with no skipped or overlapping bits. -/
theorem decodeEntryTrace_shape
    (count : ℕ) (bits : List Bool) (trace : EntryTrace)
    (h : decodeEntryTrace count bits = some trace) :
    bits =
      trace.symbols.flatMap
        (fun symbols => framedEntryBits symbols []) ++
      trace.rest := by
  induction count generalizing bits trace with
  | zero =>
      simp [decodeEntryTrace] at h
      cases h
      simp
  | succ count ih =>
      cases hfirst : FairDivision.FE.parseRationalEntryPrefix bits with
      | none => simp [decodeEntryTrace, hfirst] at h
      | some pair =>
          rcases pair with ⟨symbols, rest⟩
          cases htail : decodeEntryTrace count rest with
          | none => simp [decodeEntryTrace, hfirst, htail] at h
          | some tail =>
              have htrace : trace =
                  ⟨symbols :: tail.symbols, tail.rest⟩ := by
                simpa [decodeEntryTrace, hfirst, htail]
                  using h.symm
              subst trace
              have hfirstShape :=
                parseRationalEntryPrefix_success_shape
                  bits symbols rest hfirst
              have htailShape := ih rest tail htail
              simp only [List.flatMap_cons]
              rw [hfirstShape, htailShape]
              simp [framedEntryBits, List.append_assoc]

/-- Complete answer trace: discard the allocation symbols after checking
them, retain the price symbols, and require no trailing bits. -/
structure PriceTrace where
  allocationSymbols : List (List (Bool ⊕ Bool))
  priceSymbols : List (List (Bool ⊕ Bool))

def decodeHZPriceTrace (A : ℕ) (bits : List Bool) :
    Option PriceTrace := do
  let allocation ← decodeEntryTrace (A * A) bits
  let prices ← decodeEntryTrace A allocation.rest
  if prices.rest.isEmpty then
    some ⟨allocation.symbols, prices.symbols⟩
  else none

/-- The exact trace and the public FE price projection agree on all
Boolean answer words. -/
theorem decodeHZPriceTrace_erase
    (A : ℕ) (bits : List Bool) :
    (decodeHZPriceTrace A bits).map
      (fun trace g =>
        (trace.priceSymbols.map
          decodeRationalSymbolsDirect).getD g.val 0) =
      decodeHZPricesOnly A bits := by
  unfold decodeHZPriceTrace decodeHZPricesOnly
  rw [skipRationalEntries_eq, ← decodeEntryTrace_erase (A * A) bits]
  cases halloc : decodeEntryTrace (A * A) bits with
  | none => simp [halloc]
  | some alloc =>
      simp only [halloc, Option.map_some, Prod.snd,
        Option.bind_eq_bind, Option.bind_some]
      rw [← decodeEntryTrace_erase A alloc.rest]
      cases hprices : decodeEntryTrace A alloc.rest with
      | none => simp [hprices]
      | some prices =>
          by_cases htail : prices.rest = []
          · simp [hprices, htail]
          · simp [hprices, htail]

/-- An accepted complete word is precisely the two block concatenations,
with `A²` allocation blocks and `A` price blocks. -/
theorem decodeHZPriceTrace_shape
    (A : ℕ) (bits : List Bool) (trace : PriceTrace)
    (h : decodeHZPriceTrace A bits = some trace) :
    bits =
      trace.allocationSymbols.flatMap
        (fun symbols => framedEntryBits symbols []) ++
      trace.priceSymbols.flatMap
        (fun symbols => framedEntryBits symbols []) ∧
    trace.allocationSymbols.length = A * A ∧
    trace.priceSymbols.length = A := by
  unfold decodeHZPriceTrace at h
  cases halloc : decodeEntryTrace (A * A) bits with
  | none => simp [halloc] at h
  | some alloc =>
      cases hprices : decodeEntryTrace A alloc.rest with
      | none => simp [halloc, hprices] at h
      | some prices =>
          by_cases htail : prices.rest = []
          · have htrace : trace =
                ⟨alloc.symbols, prices.symbols⟩ := by
                simpa [halloc, hprices, htail] using h.symm
            subst trace
            have ha := decodeEntryTrace_shape
              (A * A) bits alloc halloc
            have hp := decodeEntryTrace_shape
              A alloc.rest prices hprices
            have hal := decodeEntryTrace_count
              (A * A) bits alloc halloc
            have hpl := decodeEntryTrace_count
              A alloc.rest prices hprices
            rw [htail] at hp
            simp only [List.append_nil] at hp
            exact ⟨by simpa only [ha, hp], hal, hpl⟩
          · simp [halloc, hprices, htail] at h

end HZEntryTrace
end FairDivision.FE.Hardness
