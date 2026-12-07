import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetIndex
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZPromisePermutation
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZPermutationTransport
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketUnitOption
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRational
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# The prefix-block threshold-market valuation table

This is the table intended for the final executable market serializer. Its
buyer and good coordinates are direct finite block offsets. It is a
permutation of the semantic table used in the analytic proof, so source
promises and every restricted HZ answer transport without changing those
proofs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Rational market table with explicit prefix-block indices. -/
def marketValueFinOffset (hG : G.IsAdmissible) :
    Fin (s.marketSize G) → Fin (s.marketSize G) → ℚ :=
  fun i j => s.marketUtility G
    ((s.buyerOffsetEquiv G).symm i)
    ((s.goodOffsetEquiv G hG).symm j)

/-- Buyer permutation from the semantic index to the prefix-block index. -/
noncomputable def buyerOffsetPermutation :
    Fin (s.marketSize G) ≃ Fin (s.marketSize G) :=
  (s.buyerEquivFin G).symm.trans (s.buyerOffsetEquiv G)

/-- Good permutation from the semantic index to the prefix-block index. -/
noncomputable def goodOffsetPermutation (hG : G.IsAdmissible) :
    Fin (s.marketSize G) ≃ Fin (s.marketSize G) :=
  (s.goodEquivFin G hG).symm.trans (s.goodOffsetEquiv G hG)

/-- Prefix-block and semantic rational tables differ only by their two
explicit coordinate permutations. -/
theorem marketValueFinOffset_eq_reindexRat (hG : G.IsAdmissible) :
    s.marketValueFinOffset G hG =
      reindexRationalMarket
        (s.buyerOffsetPermutation G)
        (s.goodOffsetPermutation G hG)
        (s.marketValueFinRat G hG) := by
  funext i g
  simp [marketValueFinOffset, marketValueFinRat,
    reindexRationalMarket, buyerOffsetPermutation,
    goodOffsetPermutation]

/-- The prefix-block table has the paper's three-value alphabet. -/
theorem marketValueFinOffset_threeValues (hG : G.IsAdmissible)
    (i g : Fin (s.marketSize G)) :
    s.marketValueFinOffset G hG i g = 0 ∨
      s.marketValueFinOffset G hG i g = 1 / 2 ∨
      s.marketValueFinOffset G hG i g = 1 := by
  exact s.marketUtility_threeValues G
    ((s.buyerOffsetEquiv G).symm i)
    ((s.goodOffsetEquiv G hG).symm g)

/-- The full HZ source-market promise holds for the prefix-block table. -/
theorem marketValueFinOffset_sourcePromise (hG : G.IsAdmissible) :
    RestrictedHZThreeValuePromise (s.marketValueFinOffset G hG) := by
  rw [s.marketValueFinOffset_eq_reindexRat G hG]
  exact restrictedHZThreeValuePromise_reindex
    (s.buyerOffsetPermutation G)
    (s.goodOffsetPermutation G hG)
    (s.marketValueFinRat G hG)
    (s.marketValueFinRat_sourcePromise_complete G hG)

/-- Pulling the prefix-block real table back by its two permutations gives
the semantic table exactly. -/
theorem marketValueFin_eq_offset_pullback (hG : G.IsAdmissible) :
    s.marketValueFin G hG =
      reindexMarketTable
        (s.buyerOffsetPermutation G)
        (s.goodOffsetPermutation G hG)
        (fun i g => (s.marketValueFinOffset G hG i g : ℝ)) := by
  funext i g
  have h := congrFun (congrFun
    (s.marketValueFinOffset_eq_reindexRat G hG)
      ((s.buyerOffsetPermutation G) i))
      ((s.goodOffsetPermutation G hG) g)
  simpa [reindexMarketTable, reindexRationalMarket,
    marketValueFinRat_cast] using congrArg (fun q : ℚ => (q : ℝ)) h.symm

/-- A rational restricted-HZ answer for the prefix-block table transports
to a rational answer for the semantic market. -/
theorem restrictedApproxHZRational_offset_to_semantic
    (hG : G.IsAdmissible) (ζ : ℝ)
    (x : Fin (s.marketSize G) →
      Fin (s.marketSize G) → ℚ)
    (p : Fin (s.marketSize G) → ℚ)
    (h : IsRestrictedApproxHZRational ζ
      (fun i g => (s.marketValueFinOffset G hG i g : ℝ)) x p) :
    IsRestrictedApproxHZRational ζ (s.marketValueFin G hG)
      (fun i g => x ((s.buyerOffsetPermutation G) i)
        ((s.goodOffsetPermutation G hG) g))
      (fun g => p ((s.goodOffsetPermutation G hG) g)) := by
  unfold IsRestrictedApproxHZRational at h ⊢
  have htransport := restrictedApproxHZ_reindex
    (s.buyerOffsetPermutation G)
    (s.goodOffsetPermutation G hG) ζ
    (fun i g => (s.marketValueFinOffset G hG i g : ℝ))
    (fun i g => (x i g : ℝ))
    (fun g => (p g : ℝ)) h
  rw [← s.marketValueFin_eq_offset_pullback G hG] at htransport
  change IsRestrictedApproxHZ ζ (s.marketValueFin G hG)
    (fun i g => (x ((s.buyerOffsetPermutation G) i)
      ((s.goodOffsetPermutation G hG) g) : ℝ))
    (fun g => (p ((s.goodOffsetPermutation G hG) g) : ℝ)) at htransport
  exact htransport

end ThresholdMarketScale
end FairDivision.FE.Hardness
