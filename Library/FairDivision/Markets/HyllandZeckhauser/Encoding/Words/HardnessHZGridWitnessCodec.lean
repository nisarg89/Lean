import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZGridCoordinateValues
import ArithmeticPrograms.Rational.RationalTableEntryStream
import ArithmeticPrograms.Rational.RationalTableReconstruction

/-!
# Rational grid coordinates and a concrete restricted-HZ answer stream

A bounded integer transportation table and downward-rounded prices are
rational by construction. This file exposes those rational coordinates and
serializes them using the FE rational-entry stream already used elsewhere.
The parser returns the row-major allocation list and the price list. The
source file is uncompiled under the requested no-build phase.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The rational coordinate represented by one rounded matching count. -/
noncomputable def hzGridAllocationRat {A : ℕ} (Q : ℕ)
    (C : Fin A → Fin A → ℕ) (i g : Fin A) : ℚ :=
  (C i g : ℚ) / Q

/-- The rational coordinate represented by one downward-rounded price. -/
noncomputable def hzGridPriceRat (Q : ℕ) (p : ℝ) : ℚ :=
  (⌊(Q : ℝ) * p⌋₊ : ℚ) / Q

/-- The rational allocation coordinates cast to the paper's real grid. -/
theorem hzGridAllocationRat_cast {A : ℕ} (Q : ℕ)
    (C : Fin A → Fin A → ℕ) (i g : Fin A) :
    (hzGridAllocationRat Q C i g : ℝ) = hzRoundedAllocation Q C i g := by
  simp [hzGridAllocationRat, hzRoundedAllocation]

/-- The rational price coordinate casts to the paper's downward grid. -/
theorem hzGridPriceRat_cast (Q : ℕ) (p : ℝ) :
    (hzGridPriceRat Q p : ℝ) = hzDownwardPrice Q p := by
  simp [hzGridPriceRat, hzDownwardPrice]

/-- Prices in their canonical good order. -/
noncomputable def hzGridPricesRat {A : ℕ} (Q : ℕ)
    (p : Fin A → ℝ) : List ℚ :=
  (List.finRange A).map fun g => hzGridPriceRat Q (p g)

/-- The full answer contains exactly A² allocation entries and A prices. -/
noncomputable def hzGridWitnessBits {A : ℕ} (Q : ℕ)
    (C : Fin A → Fin A → ℕ) (p : Fin A → ℝ) : List Bool :=
  FairDivision.FE.rationalTableBits (hzGridAllocationRat Q C) ++
    FairDivision.FE.rationalEntriesBits (hzGridPricesRat Q p)

/-- Parse the A² allocation entries followed by A price entries, and reject
an answer with a trailing suffix. -/
def decodeHZGridWitnessBits (A : ℕ) (bits : List Bool) :
    Option (List ℚ × List ℚ) := do
  let (allocation, rest) ← FairDivision.FE.decodeRationalEntries (A * A) bits
  let (prices, tail) ← FairDivision.FE.decodeRationalEntries A rest
  if tail.isEmpty then some (allocation, prices) else none

/-- The concrete answer stream decodes to precisely its rational grid
coordinates, including all allocation and price entries. -/
theorem decodeHZGridWitnessBits_encode {A : ℕ} (Q : ℕ)
    (C : Fin A → Fin A → ℕ) (p : Fin A → ℝ) :
    decodeHZGridWitnessBits A (hzGridWitnessBits Q C p) =
      some (FairDivision.FE.rationalTableEntries
        (hzGridAllocationRat Q C), hzGridPricesRat Q p) := by
  have hprices : (hzGridPricesRat Q p).length = A := by
    simp [hzGridPricesRat]
  unfold decodeHZGridWitnessBits hzGridWitnessBits
  rw [FairDivision.FE.decodeRationalTableEntries_append]
  have hDecodePrices : FairDivision.FE.decodeRationalEntries A
      (FairDivision.FE.rationalEntriesBits (hzGridPricesRat Q p))=
        some (hzGridPricesRat Q p,[]) := by
    simpa only [hprices,List.append_nil] using
      FairDivision.FE.decodeRationalEntries_append (hzGridPricesRat Q p) []
  change (FairDivision.FE.decodeRationalEntries A
      (FairDivision.FE.rationalEntriesBits (hzGridPricesRat Q p))).bind
      (fun priceTail => if priceTail.2.isEmpty then
        some (FairDivision.FE.rationalTableEntries
          (hzGridAllocationRat Q C), priceTail.1) else none) = _
  rw [hDecodePrices]
  rfl

/-- Recover the dependent rational allocation table and price vector from a
well-formed answer stream. Malformed streams return `none`. -/
def decodeHZGridWitnessRational (A : ℕ) (bits : List Bool) :
    Option ((Fin A → Fin A → ℚ) × (Fin A → ℚ)) := do
  let (allocation, prices) ← decodeHZGridWitnessBits A bits
  pure (FairDivision.FE.tableOfEntries A A allocation,
    fun g => prices.getD g.val 0)

private theorem hzGridPricesRat_getD {A : ℕ} (Q : ℕ)
    (p : Fin A → ℝ) (g : Fin A) :
    (hzGridPricesRat Q p).getD g.val 0 = hzGridPriceRat Q (p g) := by
  have hget : ((List.ofFn (fun h : Fin A => hzGridPriceRat Q (p h))).getD
      g.val 0) = hzGridPriceRat Q (p g) := by
    rw [List.getD_eq_getElem _ _ (by simpa using g.isLt)]
    simp
  simpa [hzGridPricesRat, List.ofFn_eq_map] using hget

/-- Parsing the concrete answer recovers both dependent rational functions,
with no reliance on list ordering outside the proved row-major codec. -/
theorem decodeHZGridWitnessRational_encode {A : ℕ} (Q : ℕ)
    (C : Fin A → Fin A → ℕ) (p : Fin A → ℝ) :
    decodeHZGridWitnessRational A (hzGridWitnessBits Q C p) =
      some (hzGridAllocationRat Q C,
        fun g => hzGridPriceRat Q (p g)) := by
  unfold decodeHZGridWitnessRational
  rw [decodeHZGridWitnessBits_encode]
  change some (FairDivision.FE.tableOfEntries A A
      (FairDivision.FE.rationalTableEntries (hzGridAllocationRat Q C)),
      fun g : Fin A => (hzGridPricesRat Q p).getD g.val 0) = _
  apply congrArg some
  apply Prod.ext
  · exact FairDivision.FE.tableOfEntries_rationalTableEntries
      (hzGridAllocationRat Q C)
  · funext g
    exact hzGridPricesRat_getD Q p g

end FairDivision.FE.Hardness
