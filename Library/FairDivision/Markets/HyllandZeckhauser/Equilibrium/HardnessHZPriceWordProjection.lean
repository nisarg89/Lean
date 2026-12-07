import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZGridWitnessCodec

/-!
# Price-only projection of a restricted-HZ answer word

The FE threshold recovery reads only the price vector. The allocation field
still has to be parsed so that a malformed answer cannot be mistaken for a
price stream. This parser consumes and discards the `A²` allocation entries,
then reads exactly `A` prices and checks for a trailing suffix. It is the
streaming specification for the costed answer decoder.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Consume `count` rational entries without storing their values. -/
def skipRationalEntries : ℕ → List Bool → Option (List Bool)
  | 0, bits => some bits
  | count + 1, bits => do
      let (_, rest) ← FairDivision.FE.decodeRationalEntryPrefix bits
      skipRationalEntries count rest

/-- Discarding entries leaves exactly the same suffix as the complete
known-length rational parser. This holds also on malformed inputs. -/
theorem skipRationalEntries_eq (count : ℕ) (bits : List Bool) :
    skipRationalEntries count bits =
      (FairDivision.FE.decodeRationalEntries count bits).map Prod.snd := by
  induction count generalizing bits with
  | zero => simp [skipRationalEntries, FairDivision.FE.decodeRationalEntries]
  | succ count ih =>
      cases h : FairDivision.FE.decodeRationalEntryPrefix bits with
      | none =>
          simp [skipRationalEntries,
            FairDivision.FE.decodeRationalEntries, h]
      | some pair =>
          rcases pair with ⟨q, rest⟩
          simp [skipRationalEntries,
            FairDivision.FE.decodeRationalEntries, h, ih,
            Option.map_eq_bind, Option.bind_assoc]

/-- Parse the price part of a complete HZ answer, checking the allocation
framing and rejecting any trailing bits. -/
def decodeHZPricesOnly (A : ℕ) (bits : List Bool) :
    Option (Fin A → ℚ) := do
  let rest ← skipRationalEntries (A * A) bits
  let (prices, tail) ← FairDivision.FE.decodeRationalEntries A rest
  if tail.isEmpty then
    some (fun g => prices.getD g.val 0)
  else none

/-- The price-only stream parser is exactly the price projection of the
existing full HZ witness parser, including on invalid words. -/
theorem decodeHZPricesOnly_eq (A : ℕ) (bits : List Bool) :
    decodeHZPricesOnly A bits =
      (decodeHZGridWitnessRational A bits).map Prod.snd := by
  unfold decodeHZPricesOnly decodeHZGridWitnessRational
    decodeHZGridWitnessBits
  rw [skipRationalEntries_eq]
  cases halloc : FairDivision.FE.decodeRationalEntries (A * A) bits with
  | none => simp [halloc]
  | some pair =>
      rcases pair with ⟨alloc, rest⟩
      simp only [halloc, Option.map_some, Prod.snd, Option.bind_some]
      cases hprices : FairDivision.FE.decodeRationalEntries A rest with
      | none => simp [hprices]
      | some pair =>
          rcases pair with ⟨prices, tail⟩
          by_cases htail : tail = []
          · simp [hprices, htail]
          · simp [hprices, htail]

/-- The price-only parser recovers precisely the grid prices in a concrete
serialized HZ witness. -/
theorem decodeHZPricesOnly_encode {A : ℕ} (Q : ℕ)
    (C : Fin A → Fin A → ℕ) (p : Fin A → ℝ) :
    decodeHZPricesOnly A (hzGridWitnessBits Q C p) =
      some (fun g => hzGridPriceRat Q (p g)) := by
  rw [decodeHZPricesOnly_eq, decodeHZGridWitnessRational_encode]
  rfl

end FairDivision.FE.Hardness
