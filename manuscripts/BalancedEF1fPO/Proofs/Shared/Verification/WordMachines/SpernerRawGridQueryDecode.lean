import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnUniformLabelOracle
import ArithmeticPrograms.Rational.RationalTableReconstruction
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.CircuitWitnesses.SpernerKuhnTopPointQueryWord

/-!
# Exact parsing boundary for a raw FE grid-label request

The Boolean input has an outer length prefix, an FE rational valuation
instance, and a fixed-width Kuhn top-grid point. Parsing remains total on
malformed words. This module proves semantic round-trip; a finite TM2
implementation and its polynomial step count remain separate.


-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Decode one fixed-width top-grid point list, rejecting wrong lengths and
points whose coordinate mass differs from the declared grid scale. -/
def decodeTopPointQueryList? (d q : ℕ) (bits : List Bool) :
    Option (Pt d q) := do
  let word ← eolWordOfList? (kuhnCellWordBits d q) bits
  kuhnTopPointFromQueryWord? word

@[simp] theorem decodeTopPointQueryList?_encode {d q : ℕ}
    (p : Pt d q) :
    decodeTopPointQueryList? d q (kuhnTopPointQueryList p) =
      some p := by
  simp [decodeTopPointQueryList?, kuhnTopPointQueryList,
    eolWordOfList?_toList, kuhnTopPointFromQueryWord?_encode]

/-- First parse the outer frame, then the instance and point independently.
The dependent valuation dimensions are retained in the first component. -/
def decodeRawGridQuery? (d q : ℕ) (bits : List Bool) :
    Option (RationalDecodedInstance × Pt d q) := do
  let (instanceBits, pointBits) ← decodeKuhnLabelQueryInputWord? bits
  let «instance» ← decodeRationalInstancePrefix instanceBits
  let point ← decodeTopPointQueryList? d q pointBits
  some («instance», point)

/-- On a canonical encoded query, both payloads survive the total decoder. -/
theorem decodeRawGridQuery?_encode {d q m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ) (p : Pt d q) :
    decodeRawGridQuery? d q
      (kuhnLabelQueryInputWord
        (rationalInstanceBits v) (kuhnTopPointQueryList p)) =
      some (⟨d + 1, m, (v, [])⟩, p) := by
  have hInstance : decodeRationalInstancePrefix (rationalInstanceBits v) =
      some ⟨d + 1, m, (v, [])⟩ := by
    simpa only [List.append_nil] using decodeRationalInstancePrefix_append v []
  simp [decodeRawGridQuery?, decodeKuhnLabelQueryInputWord?_encode,
    hInstance, decodeTopPointQueryList?_encode]

end FairDivision.FE

#print axioms FairDivision.FE.decodeTopPointQueryList?_encode
#print axioms FairDivision.FE.decodeRawGridQuery?_encode
