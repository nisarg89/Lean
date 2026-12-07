import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSupportCompleteness
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonFaceSupport
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonBoxRows

/-!
# Transferring divisible supported allocations across comparison faces

The divisible Section 5 feasibility program uses all maximizing pairs of
one comparison face. Its permitted pairs are unchanged throughout that face,
including at rational representatives and on lower-dimensional tie faces.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The supported-pair condition for a rational valuation table is
invariant under the complete comparison sign pattern. -/
theorem divisibleSupportedFace_of_same_comparisonFaceSign
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (α ξ β ζ : Fin n → ℝ)
    (x : Fin n → Fin m → ℝ)
    (hsign : comparisonFaceSign v α ξ = comparisonFaceSign v β ζ)
    (hsupport : IsSupportedFace
      (fun i g => (v i g : ℝ)) α ξ x) :
    IsSupportedFace (fun i g => (v i g : ℝ)) β ζ x := by
  classical
  intro i g hx j
  have hi : i ∈ realMaximizingAgents v α ξ g := by
    simp only [realMaximizingAgents, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact hsupport i g hx
  rw [realMaximizingAgents_eq_of_comparisonFaceSign_eq
    v α ξ β ζ hsign g] at hi
  have hmax : ∀ j : Fin n,
      β j * (v j g : ℝ) - ζ j ≤ β i * (v i g : ℝ) - ζ i := by
    simpa only [realMaximizingAgents, Finset.mem_filter,
      Finset.mem_univ, true_and] using hi
  exact hmax j

/-- A real supported divisible allocation on a bounded comparison face
remains supported at a rational point of exactly that face. -/
theorem exists_rational_divisibleSupportedFace
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (anchor : Fin n) (rho R : ℚ)
    (α ξ : Fin n → ℝ) (x : Fin n → Fin m → ℝ)
    (hfloor : ∀ i, (rho : ℝ) ≤ α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ))
    (hsupport : IsSupportedFace
      (fun i g => (v i g : ℝ)) α ξ x) :
    ∃ β ζ : Fin n → ℚ,
      (∀ i, rho ≤ β i) ∧
      (∑ i : Fin n, β i) = 1 ∧
      ζ anchor = 0 ∧
      (∀ i, |ζ i| ≤ R) ∧
      IsSupportedFace (fun i g => (v i g : ℝ))
        (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) x := by
  obtain ⟨β, ζ, hβfloor, hβsum, hζanchor, hζbox, hsame⟩ :=
    exists_rational_boxed_comparison_face v anchor rho R α ξ
      hfloor hsum hanchor hbox
  refine ⟨β, ζ, hβfloor, hβsum, hζanchor, hζbox, ?_⟩
  exact divisibleSupportedFace_of_same_comparisonFaceSign
    v α ξ (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) x
    hsame hsupport

/-- Any finite positive real welfare-weight vector admits a common
strictly positive rational floor. This floor is chosen after the witness;
the divisible algorithm's feasibility oracle instead tests positivity by
a strict common margin. -/
theorem exists_positive_rational_weight_floor
    {n : ℕ} (anchor : Fin n) (α : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) :
    ∃ rho : ℚ, 0 < rho ∧ ∀ i, (rho : ℝ) ≤ α i := by
  classical
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) α
      ⟨anchor, Finset.mem_univ anchor⟩
  obtain ⟨rho, hrho, hrhole⟩ := exists_rat_btwn (hα i₀)
  refine ⟨rho, by exact_mod_cast hrho, ?_⟩
  intro i
  exact le_of_lt (hrhole.trans_le (hmin i (Finset.mem_univ i)))

/-- A positive real supported face has a positive rational representative
and retains every permitted pair of a divisible allocation. -/
theorem exists_positive_rational_divisibleSupportedFace
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (α ξ : Fin n → ℝ) (x : Fin n → Fin m → ℝ)
    (hα : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ))
    (hsupport : IsSupportedFace
      (fun i g => (v i g : ℝ)) α ξ x) :
    ∃ β ζ : Fin n → ℚ,
      (∀ i, 0 < β i) ∧
      (∑ i : Fin n, β i) = 1 ∧
      ζ anchor = 0 ∧
      (∀ i, |ζ i| ≤ R) ∧
      IsSupportedFace (fun i g => (v i g : ℝ))
        (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) x := by
  obtain ⟨rho, hrhopos, hfloor⟩ :=
    exists_positive_rational_weight_floor anchor α hα
  obtain ⟨β, ζ, hβfloor, hβsum, hζanchor, hζbox, hsupport'⟩ :=
    exists_rational_divisibleSupportedFace v anchor rho R α ξ x
      hfloor hsum hanchor hbox hsupport
  refine ⟨β, ζ, ?_, hβsum, hζanchor, hζbox, hsupport'⟩
  intro i
  exact lt_of_lt_of_le hrhopos (hβfloor i)

end FairDivision.FE
