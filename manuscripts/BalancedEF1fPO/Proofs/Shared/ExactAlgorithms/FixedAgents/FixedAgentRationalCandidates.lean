import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixFaceComplete
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentRationalFaceCoverage
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginSound

/-!
# Computable recipient sets for FE comparison faces

A retained face has a rational positive-margin LP point. Rational adjusted
scores therefore give a computable set of maximizing recipients for each
item. The real-cast bridge shows that this is exactly the support family
used by the mathematical fixed-agent witness theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exact rational maximizing recipients of one item. -/
def rationalMaximizingAgents {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (g : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j : Fin n,
    β j * w j g - ζ j ≤ β i * w i g - ζ i

/-- Casting a rational face point to real weights and potentials leaves its
maximizing-recipient set unchanged. -/
theorem rationalMaximizingAgents_eq_real {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (g : Fin m) :
    rationalMaximizingAgents w β ζ g =
      realMaximizingAgents w
        (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) g := by
  classical
  ext i
  simp only [rationalMaximizingAgents, realMaximizingAgents,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi j
    exact_mod_cast hi j
  · intro hi j
    exact_mod_cast hi j

/-- The computable support family of a retained comparison-face witness. -/
def rationalFaceRecipients {n m : ℕ} (anchor : Fin n)
    (w : Fin n → Fin m → ℚ)
    (z : ComparisonMarginColumn n anchor → ℚ) :
    Fin m → Finset (Fin n) :=
  rationalMaximizingAgents w
    (fun i => comparisonMarginPoint z (.inl i))
    (comparisonPotential anchor (comparisonMarginPoint z))


/-- Enumerate every assignment supported by every accepted full comparison
face. Each accepted face supplies a rational LP point, hence a computable
recipient family. -/
def fixedAgentFaceCandidateAssignments {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ) :
    Finset (Fin m → Fin n) :=
  (ternaryPrefixScan (comparisonPrefixMarginFeasible w anchor R)
    (Fintype.card (ComparisonEquationRow n m))).biUnion fun s =>
      match comparisonPrefixMarginSearch w anchor R
          (Fintype.card (ComparisonEquationRow n m)) s with
      | none => ∅
      | some z => supportedAssignments (rationalFaceRecipients anchor w z)

/-- An assignment supported by a retained rational face appears in the
executable candidate set. -/
theorem mem_fixedAgentFaceCandidateAssignments_of_supported
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (s : Fin (Fintype.card (ComparisonEquationRow n m)) → Ordering)
    (hs : s ∈ ternaryPrefixScan (comparisonPrefixMarginFeasible w anchor R)
      (Fintype.card (ComparisonEquationRow n m)))
    (z : ComparisonMarginColumn n anchor → ℚ)
    (hz : comparisonPrefixMarginSearch w anchor R
      (Fintype.card (ComparisonEquationRow n m)) s = some z)
    (A : Fin m → Fin n)
    (hA : A ∈ supportedAssignments (rationalFaceRecipients anchor w z)) :
    A ∈ fixedAgentFaceCandidateAssignments w anchor R := by
  apply Finset.mem_biUnion.mpr
  refine ⟨s, hs, ?_⟩
  simpa [hz] using hA



/-- Every rational normalized boxed support witness occurs in the concrete
fixed-agent face-and-assignment enumeration. -/
theorem mem_fixedAgentFaceCandidateAssignments_of_rational_witness
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (β ζ : Fin n → ℚ)
    (hβpos : ∀ i, 0 < β i)
    (hβsum : ∑ i : Fin n, β i = 1)
    (hanchor : ζ anchor = 0)
    (hbox : ∀ i, |ζ i| ≤ R)
    (A : Fin m → Fin n)
    (hA : A ∈ supportedAssignments
      (realMaximizingAgents w
        (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)))) :
    A ∈ fixedAgentFaceCandidateAssignments w anchor R := by
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  let α : Fin n → ℝ := fun i => (β i : ℝ)
  let ξ : Fin n → ℝ := fun i => (ζ i : ℝ)
  have hα : ∀ i, 0 < α i := by
    intro i
    change (0 : ℝ) < (β i : ℝ)
    exact_mod_cast hβpos i
  have hsum : ∑ i : Fin n, α i = 1 := by
    change (∑ i : Fin n, (β i : ℝ)) = 1
    exact_mod_cast hβsum
  have hξanchor : ξ anchor = 0 := by
    change (ζ anchor : ℝ) = 0
    exact_mod_cast hanchor
  have hξbox : ∀ i, |ξ i| ≤ (R : ℝ) := by
    intro i
    change |(ζ i : ℝ)| ≤ (R : ℝ)
    exact_mod_cast hbox i
  let s : Fin (Fintype.card (ComparisonEquationRow n m)) → Ordering :=
    fun j => comparisonFaceSign w α ξ
      (weakRowEquiv (ComparisonEquationRow n m) j)
  have hs : s ∈ ternaryPrefixScan
      (comparisonPrefixMarginFeasible w anchor R)
      (Fintype.card (ComparisonEquationRow n m)) :=
    comparisonPrefixFaceScan_complete_real w anchor R α ξ
      hα hsum hξanchor hξbox
  obtain ⟨z, hz, _, _, hzsign⟩ :=
    comparisonPrefixFaceScan_sound_witness w anchor R s hs
  have hsame : comparisonFaceSign w α ξ =
      comparisonFaceSign w
        (realWeightsOfComparisonPoint anchor (comparisonMarginPoint z))
        (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint z)) := by
    funext row
    have hsrow :
        s ((weakRowEquiv (ComparisonEquationRow n m)).symm row) =
          comparisonFaceSign w α ξ row := by
      simp [s]
    exact hsrow.symm.trans (hzsign row).symm
  have hT : rationalFaceRecipients anchor w z =
      realMaximizingAgents w α ξ := by
    funext g
    calc
      rationalFaceRecipients anchor w z g =
          realMaximizingAgents w
            (realWeightsOfComparisonPoint anchor (comparisonMarginPoint z))
            (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint z)) g := by
              exact rationalMaximizingAgents_eq_real w
                (fun i => comparisonMarginPoint z (.inl i))
                (comparisonPotential anchor (comparisonMarginPoint z)) g
      _ = realMaximizingAgents w α ξ g :=
        (realMaximizingAgents_eq_of_comparisonFaceSign_eq
          w α ξ _ _ hsame g).symm
  apply mem_fixedAgentFaceCandidateAssignments_of_supported
    w anchor R s hs z hz A
  simpa only [hT, α, ξ] using hA


end FairDivision.FE
