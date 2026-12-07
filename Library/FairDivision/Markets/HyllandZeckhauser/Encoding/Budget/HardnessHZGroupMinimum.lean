import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceRepresentative

/-!
# Choosing minimum prices in finite identical-good groups

A finite tag function partitions goods into groups. Choosing a least-price
good in each nonempty fiber instantiates the generic representative-price
reduction. No market-specific tag or equilibrium analysis is assumed.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {A : ℕ} {κ : Type*} [DecidableEq κ]

/-- A nonempty finite fiber of goods with the same group tag. -/
def hzGoodGroup (tag : Fin A → κ) (g : Fin A) : Finset (Fin A) :=
  Finset.univ.filter (fun h => tag h = tag g)

theorem hzGoodGroup_nonempty (tag : Fin A → κ) (g : Fin A) :
    (hzGoodGroup tag g).Nonempty := by
  refine ⟨g, ?_⟩
  simp [hzGoodGroup]

/-- Choose one least-price good in the tag fiber. -/
noncomputable def hzGroupRepresentative (tag : Fin A → κ)
    (p : Fin A → ℝ) (g : Fin A) : Fin A :=
  (Finset.exists_min_image (hzGoodGroup tag g) p
    (hzGoodGroup_nonempty tag g)).choose

theorem hzGroupRepresentative_tag (tag : Fin A → κ)
    (p : Fin A → ℝ) (g : Fin A) :
    tag (hzGroupRepresentative tag p g) = tag g := by
  have h := (Finset.exists_min_image (hzGoodGroup tag g) p
    (hzGoodGroup_nonempty tag g)).choose_spec
  exact (Finset.mem_filter.mp h.1).2

theorem hzGroupRepresentative_price_le (tag : Fin A → κ)
    (p : Fin A → ℝ) (g : Fin A) :
    p (hzGroupRepresentative tag p g) ≤ p g := by
  have h := (Finset.exists_min_image (hzGoodGroup tag g) p
    (hzGoodGroup_nonempty tag g)).choose_spec
  exact h.2 g (by simp [hzGoodGroup])

/-- New prices are the minimum old price within each tag fiber. -/
noncomputable def hzGroupMinimumPrice (tag : Fin A → κ)
    (p : Fin A → ℝ) (g : Fin A) : ℝ :=
  p (hzGroupRepresentative tag p g)

/-- Every good with the same tag receives the same group-minimum price. -/
theorem hzGroupMinimumPrice_eq_of_tag (tag : Fin A → κ)
    (p : Fin A → ℝ) (g h : Fin A)
    (hgh : tag g = tag h) :
    hzGroupMinimumPrice tag p g = hzGroupMinimumPrice tag p h := by
  have hg := (Finset.exists_min_image (hzGoodGroup tag g) p
    (hzGoodGroup_nonempty tag g)).choose_spec
  have hh := (Finset.exists_min_image (hzGoodGroup tag h) p
    (hzGoodGroup_nonempty tag h)).choose_spec
  have hhm : hzGroupRepresentative tag p h ∈ hzGoodGroup tag g := by
    simp only [hzGoodGroup, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hzGroupRepresentative_tag tag p h]
    exact hgh.symm
  have hgm : hzGroupRepresentative tag p g ∈ hzGoodGroup tag h := by
    simp only [hzGoodGroup, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hzGroupRepresentative_tag tag p g]
    exact hgh
  exact le_antisymm (hg.2 _ hhm) (hh.2 _ hgm)

/-- Finite groupwise price reduction preserves restricted approximate HZ
when equal tags denote identical utility columns. -/
theorem restrictedHZ_of_groupMinimumPrice (ζ : ℝ)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (tag : Fin A → κ)
    (hcols : ∀ i g h, tag g = tag h → u i g = u i h)
    (hHZ : IsRestrictedApproxHZ ζ u x p) :
    IsRestrictedApproxHZ ζ u x (hzGroupMinimumPrice tag p) := by
  apply restrictedHZ_of_priceRepresentatives ζ u x p
    (hzGroupMinimumPrice tag p) (hzGroupRepresentative tag p)
    hHZ
  · intro i g
    exact hcols i (hzGroupRepresentative tag p g) g
      (hzGroupRepresentative_tag tag p g)
  · intro g
    rfl
  · intro g
    exact hzGroupRepresentative_price_le tag p g

end FairDivision.FE.Hardness
