import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedStageRows

/-!
# Bundle values along the actual interpolation path

The row identities become bundle identities by linearity. In each stage,
the changing quantity is exactly the mass of a fixed copied-good set;
matching feasibility bounds this quantity between zero and one.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Mass of any subset of goods in a fractional matching row lies in
`[0,1]`. -/
theorem bundleMass_unitInterval {A : ℕ}
    (x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x)
    (U : Finset (Fin A)) (j : Fin A) :
    0 ≤ bundleMass x U j ∧ bundleMass x U j ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun g _ => hx.1 j g)
  · calc
      bundleMass x U j ≤ ∑ g : Fin A, x j g := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ U
        · intro g _ _
          exact hx.1 j g
      _ = 1 := hx.2.1 j

/-- A sum against a finite-set indicator is exactly that set's bundle
mass. -/
theorem sum_indicator_eq_bundleMass {A : ℕ}
    (x : Fin A → Fin A → ℝ) (U : Finset (Fin A))
    (j : Fin A) :
    (∑ g : Fin A, x j g * (if g ∈ U then (1 : ℝ) else 0)) =
      bundleMass x U j := by
  classical
  simp [bundleMass, Finset.sum_ite]

/-- Bundle value in the first stage is universal-good mass plus a
multiple of high-good mass. -/
theorem expandedPath_firstStage_crossValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (t : ℕ) (ht : t ≤ T)
    (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedPathAgentNat n k T i a t) j =
        bundleMass x (expandedUniversalSet n k T d) j +
        ((t : ℕ) : ℝ) / (T : ℝ) *
          bundleMass x (expandedOriginalGoodSet n k T d
            (sourceHighSet u i)) j := by
  classical
  let U := expandedUniversalSet n k T d
  let H := expandedOriginalGoodSet n k T d (sourceHighSet u i)
  let c : ℝ := (t : ℝ) / (T : ℝ)
  change (∑ g : Fin (expandedAgentCount n k T),
    x j g * expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t) g) = _
  calc
    _ = ∑ g : Fin (expandedAgentCount n k T),
        x j g * ((if g ∈ U then (1 : ℝ) else 0) +
          c * (if g ∈ H then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [expandedPath_firstStage_row u hT i a t ht g]
    _ = ∑ g : Fin (expandedAgentCount n k T),
        ((x j g * (if g ∈ U then (1 : ℝ) else 0)) +
          c * (x j g * (if g ∈ H then (1 : ℝ) else 0))) := by
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = (∑ g : Fin (expandedAgentCount n k T),
          x j g * (if g ∈ U then (1 : ℝ) else 0)) +
        c * (∑ g : Fin (expandedAgentCount n k T),
          x j g * (if g ∈ H then (1 : ℝ) else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
      rw [sum_indicator_eq_bundleMass, sum_indicator_eq_bundleMass]

/-- Bundle value in the second stage has the fixed universal/high base
plus a varying multiple of middle-good mass. -/
theorem expandedPath_secondStage_crossValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (t : ℕ) (htlower : T ≤ t) (htupper : t ≤ 2 * T)
    (j : Fin (expandedAgentCount n k T)) :
    crossValue (expandedSquareValueExplicit (d := d) u) x
      (expandedPathAgentNat n k T i a t) j =
        bundleMass x (expandedUniversalSet n k T d) j +
        bundleMass x (expandedOriginalGoodSet n k T d
          (sourceHighSet u i)) j +
        ((t - T : ℕ) : ℝ) / ((2 * T : ℕ) : ℝ) *
          bundleMass x (expandedOriginalGoodSet n k T d
            (sourceMiddleSet u i)) j := by
  classical
  let U := expandedUniversalSet n k T d
  let H := expandedOriginalGoodSet n k T d (sourceHighSet u i)
  let M := expandedOriginalGoodSet n k T d (sourceMiddleSet u i)
  let c : ℝ := ((t - T : ℕ) : ℝ) / ((2 * T : ℕ) : ℝ)
  change (∑ g : Fin (expandedAgentCount n k T),
    x j g * expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t) g) = _
  calc
    _ = ∑ g : Fin (expandedAgentCount n k T),
        x j g * ((if g ∈ U then (1 : ℝ) else 0) +
          (if g ∈ H then (1 : ℝ) else 0) +
          c * (if g ∈ M then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [expandedPath_secondStage_row u hsource hT i a t
        htlower htupper g]
    _ = ∑ g : Fin (expandedAgentCount n k T),
        ((x j g * (if g ∈ U then (1 : ℝ) else 0)) +
          (x j g * (if g ∈ H then (1 : ℝ) else 0)) +
          c * (x j g * (if g ∈ M then (1 : ℝ) else 0))) := by
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = (∑ g : Fin (expandedAgentCount n k T),
          x j g * (if g ∈ U then (1 : ℝ) else 0)) +
        (∑ g : Fin (expandedAgentCount n k T),
          x j g * (if g ∈ H then (1 : ℝ) else 0)) +
        c * (∑ g : Fin (expandedAgentCount n k T),
          x j g * (if g ∈ M then (1 : ℝ) else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
      rw [sum_indicator_eq_bundleMass, sum_indicator_eq_bundleMass,
        sum_indicator_eq_bundleMass]

end FairDivision.FE.Hardness
