import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotFlow
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.AffineWitnessRegion

/-!
# Closed recorded-sign region for a fixed signed-slot witness

The pointwise exact query uses the deterministic tie convention
`0 ≤ p_g ↦ positive`. The manuscript's witness polyhedron instead records
one sign `σ_g` at the query and retains the weak row `σ_g p_g ≥ 0` as the
price varies. At a later point where `p_g = 0`, either recorded sign is valid.
The region below separates slot feasibility with respect to that fixed sign
from the pointwise tie convention, so it remains closed at zero.

The score/prefix bridge for an arbitrary recorded sign and a polynomial-size
flow-dual certificate remain separate obligations. No statement here claims
that the fixed slot assignment remains score-optimal merely from its
feasibility.

Compiled with a focused standard-axiom audit (2026-10-31).
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Weak price-sign rows for a fixed Boolean sign choice. They are affine
halfspaces with coefficients `0`, `1`, or `-1`, independent of the queried
price vector. -/
def SpernerRecordedSignCompatible {m : ℕ}
    (sign : Fin m → Bool) (price : Fin m → ℚ) : Prop :=
  ∀ g, if sign g then 0 ≤ price g else price g ≤ 0

/-- The same capacity and balance constraints as pointwise signed-slot
feasibility, but with the sign pattern stored separately from the current
price vector. -/
def SpernerSignedSlotAssignment.FeasibleForSign {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (sign : Fin m → Bool) : Prop :=
  Function.Injective S.slot ∧
    (∀ g, (S.slot g).2.1 = sign g) ∧
      IsBalanced S.allocation

/-- The closed sign-and-slot part of the witness region. -/
def SpernerSignedSlotAssignment.InRecordedSignRegion {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (sign : Fin m → Bool) (price : Fin m → ℚ) : Prop :=
  SpernerRecordedSignCompatible sign price ∧ S.FeasibleForSign sign

/-- The deterministic pointwise sign is compatible with its price vector,
including zero prices. -/
theorem spernerPriceSign_compatible {m : ℕ}
    (price : Fin m → ℚ) :
    SpernerRecordedSignCompatible (spernerPriceSign price) price := by
  intro g
  by_cases h : 0 ≤ price g
  · simp [spernerPriceSign, h]
  · have hneg : price g ≤ 0 := le_of_lt (lt_of_not_ge h)
    simpa [spernerPriceSign, h] using hneg

/-- A pointwise feasible slotting satisfies the price-independent capacity,
recorded-sign, and balance part of the closed region. -/
theorem SpernerSignedSlotAssignment.feasibleForCanonicalSign {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) (price : Fin m → ℚ)
    (hS : S.Feasible price) :
    S.FeasibleForSign (spernerPriceSign price) := hS

/-- Every exact pointwise slot witness lies in its closed recorded-sign
region at the queried prices. -/
theorem SpernerSignedSlotAssignment.inCanonicalSignRegion {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) (price : Fin m → ℚ)
    (hS : S.Feasible price) :
    S.InRecordedSignRegion (spernerPriceSign price) price :=
  ⟨spernerPriceSign_compatible price, S.feasibleForCanonicalSign price hS⟩

/-- If a later price vector remains in the same weak sign halfspaces, the
fixed slot assignment remains feasible for the *recorded* sign. This holds
when a negative price reaches zero; no strict inequality is imposed. -/
theorem SpernerSignedSlotAssignment.inRecordedSignRegion_of_compatible
    {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) (queryPrice laterPrice : Fin m → ℚ)
    (hS : S.Feasible queryPrice)
    (hlater : SpernerRecordedSignCompatible
      (spernerPriceSign queryPrice) laterPrice) :
    S.InRecordedSignRegion (spernerPriceSign queryPrice) laterPrice :=
  ⟨hlater, S.feasibleForCanonicalSign queryPrice hS⟩

/-- Under the recorded weak sign rows, the signed magnitude is exactly the
absolute price even at zero. -/
theorem spernerRecordedSign_magnitude_eq_abs {m : ℕ}
    (sign : Fin m → Bool) (price : Fin m → ℚ)
    (h : SpernerRecordedSignCompatible sign price) (g : Fin m) :
    (if sign g then price g else -price g) = |price g| := by
  by_cases hs : sign g
  · have hp : 0 ≤ price g := by simpa [SpernerRecordedSignCompatible, hs] using h g
    simp [hs, abs_of_nonneg hp]
  · have hp : price g ≤ 0 := by simpa [SpernerRecordedSignCompatible, hs] using h g
    simp [hs, abs_of_nonpos hp]

end FairDivision.FE
