import Mathlib.Combinatorics.Hall.Finite
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Allowed-edge perfect matching for robust-market recovery

This formalizes the Hall step in Section 4 once the expanded-market mass
count supplies its displayed inequality. The count itself still depends on
the source construction and the deleted-forbidden-mass estimate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Source agents who may receive a good after small prices are zeroed. -/
noncomputable def hzAllowedNeighbors {A : ℕ}
    (u : Fin A → Fin A → ℝ) (q : Fin A → ℝ) (g : Fin A) :
    Finset (Fin A) :=
  Finset.univ.filter (fun i => q g = 0 ∨ 0 < u i g)

/-- The manuscript's integer-cardinality argument upgrades a mass bound to
Hall's condition. Every zero-price good is adjacent to every agent; positive
price sets use the displayed expanded-market consumption inequality and
`k > I+B`. -/
theorem exists_allowed_matching_of_mass_bound {A : ℕ}
    (u : Fin A → Fin A → ℝ) (q : Fin A → ℝ)
    (k I B : ℝ) (hk : 0 < k) (hgap : I + B < k)
    (hq : ∀ g, 0 ≤ q g)
    (hmass : ∀ J : Finset (Fin A),
      (∀ g ∈ J, 0 < q g) →
        k * (J.card : ℝ) ≤
          k * ((J.biUnion (hzAllowedNeighbors u q)).card : ℝ) + I + B) :
    ∃ f : Fin A → Fin A, Function.Injective f ∧
      ∀ g, q g = 0 ∨ 0 < u (f g) g := by
  classical
  let N : Fin A → Finset (Fin A) := hzAllowedNeighbors u q
  have hHall : ∀ J : Finset (Fin A), J.card ≤ (J.biUnion N).card := by
    intro J
    by_cases hz : ∃ g ∈ J, q g = 0
    · obtain ⟨g, hg, hzero⟩ := hz
      have hsub : Finset.univ ⊆ J.biUnion N := by
        intro i _
        apply Finset.mem_biUnion.mpr
        refine ⟨g, hg, ?_⟩
        simp [N, hzAllowedNeighbors, hzero]
      have huniv : J.biUnion N = Finset.univ :=
        Finset.Subset.antisymm (Finset.subset_univ _) hsub
      rw [huniv]
      exact Finset.card_le_univ J
    · have hpos : ∀ g ∈ J, 0 < q g := by
        intro g hg
        rcases (hq g).eq_or_lt with hzero | hpositive
        · exact False.elim (hz ⟨g, hg, hzero.symm⟩)
        · exact hpositive
      have hbound := hmass J hpos
      change k * (J.card : ℝ) ≤
        k * ((J.biUnion N).card : ℝ) + I + B at hbound
      by_contra hnot
      have hlt : (J.biUnion N).card < J.card := Nat.lt_of_not_ge hnot
      have hcast : (((J.biUnion N).card : ℝ) + 1) ≤ (J.card : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      nlinarith [mul_le_mul_of_nonneg_left hcast (le_of_lt hk)]
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  refine ⟨f, hf, ?_⟩
  intro g
  simpa [N, hzAllowedNeighbors] using hmem g

end FairDivision.FE.Hardness
