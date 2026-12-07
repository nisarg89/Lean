import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasicFeasible

/-!
# Extending an independent positive support to a full column basis

A standard-form system with a spanning column family has a full row-size
basis containing any independent support. For slack-augmented inequality
systems, identity slack columns supply the spanning hypothesis. Enumerating
full bases among `H+2d` columns then has only `binomial(H+2d,2d)` candidates.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- An independent finite set of columns extends inside the original column
family to a full-size independent set. -/
theorem exists_full_column_basis_of_independent_support {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S₀ : Finset (Fin c))
    (hLI : LinearIndepOn ℚ A.col (S₀ : Set (Fin c)))
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤) :
    ∃ S : Finset (Fin c), S₀ ⊆ S ∧ S.card = r ∧
      LinearIndependent ℚ (standardRestrictedMatrix A S).col := by
  classical
  obtain ⟨b, hbuniv, hS₀b, hspanb, hLIb⟩ :=
    exists_linearIndepOn_extension hLI (Set.subset_univ _)
  let S : Finset (Fin c) := b.toFinset
  have hSb : (S : Set (Fin c)) = b := by simp [S]
  have hsubset : S₀ ⊆ S := by
    intro j hj
    change j ∈ (S₀ : Set (Fin c)) at hj
    change j ∈ (S : Set (Fin c))
    rw [hSb]
    exact hS₀b hj
  have hspanS : Submodule.span ℚ
      (Set.range ((S : Set (Fin c)).domRestrict A.col)) = ⊤ := by
    have hrange : Set.range A.col =
        A.col '' (Set.univ : Set (Fin c)) := by ext; simp
    have hcover : Set.range A.col ⊆
        Submodule.span ℚ (A.col '' b) := by
      rw [hrange]
      exact hspanb
    have hbspan : Submodule.span ℚ (A.col '' b) = ⊤ := by
      apply top_unique
      rw [← hspan]
      exact Submodule.span_le.mpr hcover
    have hrestr : Set.range ((S : Set (Fin c)).domRestrict A.col) =
        A.col '' b := by
      rw [Set.range_domRestrict, hSb]
    rw [hrestr]
    exact hbspan
  have hliS : LinearIndependent ℚ
      ((S : Set (Fin c)).domRestrict A.col) := by
    exact (hSb ▸ hLIb).linearIndependent_restrict
  have hcard : S.card = r := by
    have hfin := finrank_span_eq_card hliS
    rw [hspanS, finrank_top, Module.finrank_fin_fun] at hfin
    simpa [S] using hfin.symm
  refine ⟨S, hsubset, hcard, ?_⟩
  have hcol : (standardRestrictedMatrix A S).col =
      ((S : Set (Fin c)).domRestrict A.col) := by
    funext j i
    rfl
  rw [hcol]
  exact hliS

end FairDivision.FE
