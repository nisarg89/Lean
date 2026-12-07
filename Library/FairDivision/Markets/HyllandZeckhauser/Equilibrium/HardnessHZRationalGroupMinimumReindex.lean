import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZRationalGroupMinimum

/-!
# Rational finite-group minima under a good permutation

The finite `inf'` price in a tag fiber is independent of the numbering of
goods. This lemma lets the executable prefix-block price scan agree exactly
with the manuscript's semantic decoder.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {A : ℕ} {κ : Type*} [DecidableEq κ]

/-- Reindexing every tag fiber and every price leaves its minimum unchanged. -/
theorem hzGroupMinimumPriceRatFinset_reindex
    (e : Fin A ≃ Fin A)
    (tag : Fin A → κ) (p : Fin A → ℚ) (g : Fin A) :
    hzGroupMinimumPriceRatFinset
        (fun j => tag (e.symm j)) p (e g) =
      hzGroupMinimumPriceRatFinset
        tag (fun j => p (e j)) g := by
  let newTag : Fin A → κ := fun j => tag (e.symm j)
  apply le_antisymm
  · apply (Finset.le_inf'_iff (hzGoodGroup_nonempty tag g)
      (fun j => p (e j))).2
    intro h hh
    have htag : tag h = tag g := by
      simpa [hzGoodGroup] using hh
    exact hzGroupMinimumPriceRatFinset_le newTag p (e g) (e h)
      (by simpa [newTag] using htag)
  · apply (Finset.le_inf'_iff (hzGoodGroup_nonempty newTag (e g))
      p).2
    intro j hj
    have htag : tag (e.symm j) = tag g := by
      simpa [hzGoodGroup, newTag] using hj
    have hle := hzGroupMinimumPriceRatFinset_le
      tag (fun h => p (e h)) g (e.symm j) htag
    simpa using hle

end FairDivision.FE.Hardness
