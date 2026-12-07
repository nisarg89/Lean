import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSourceClassPermutation
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZRationalAnswerCodec

/-!
# Reindexing the restricted-HZ source promise

The three-value, unit-option, zero-good, and role-class promises depend only
on the market, not on the numbering of its buyers or goods.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {A : ℕ}

/-- Rename both coordinates of a rational market table. -/
def reindexRationalMarket (rows cols : Fin A ≃ Fin A)
    (u : Fin A → Fin A → ℚ) : Fin A → Fin A → ℚ :=
  fun i g => u (rows.symm i) (cols.symm g)

/-- The full promised input class is invariant under independent buyer and
good permutations. -/
theorem restrictedHZThreeValuePromise_reindex
    (rows cols : Fin A ≃ Fin A)
    (u : Fin A → Fin A → ℚ)
    (h : RestrictedHZThreeValuePromise u) :
    RestrictedHZThreeValuePromise
      (reindexRationalMarket rows cols u) := by
  rcases h with ⟨hpos, hthree, hclasses, hunit, g₀, hzero⟩
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · intro i g
    exact hthree (rows.symm i) (cols.symm g)
  · have htransport := sourceClassCovered_reindex rows cols
      (fun i g => (u i g : ℝ)) hclasses
    change SourceClassCovered
      (fun i g => (u (rows.symm i) (cols.symm g) : ℝ)) at htransport
    exact htransport
  · intro i
    obtain ⟨g, hg⟩ := hunit (rows.symm i)
    refine ⟨cols g, ?_⟩
    simpa [reindexRationalMarket] using hg
  · refine ⟨cols g₀, ?_⟩
    intro i
    simpa [reindexRationalMarket] using hzero (rows.symm i)

end FairDivision.FE.Hardness
