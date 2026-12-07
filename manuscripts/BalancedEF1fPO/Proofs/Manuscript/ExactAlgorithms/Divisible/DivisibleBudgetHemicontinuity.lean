import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleBudgetScaling
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Lower hemicontinuity of positive-budget feasible rows

The radial scaling selector supplies a nearby affordable bundle for every
bundle affordable at a reference price. This is the lower-hemicontinuity input
to Berge's maximum theorem for utility demand.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Positive budgets make the feasible-row correspondence lower
hemicontinuous as prices vary. -/
theorem divisibleBudgetRow_lowerHemicontinuous
    (m : ℕ) (q budget : ℝ) (hq : 0 ≤ q) (hbudget : 0 < budget) :
    LowerHemicontinuous (fun p : Fin m → ℝ =>
      divisibleBudgetRow m q budget p) := by
  apply lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr
  intro u hu
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨z, hz, hzu⟩ := hp
  let f : (Fin m → ℝ) → (Fin m → ℝ) := fun p' =>
    divisibleBudgetScaleFactor budget p' z • z
  have hfcont : Continuous f :=
    (divisibleBudgetScaleFactor_continuous hbudget z).smul continuous_const
  have hfp : f p = z := by
    change divisibleBudgetScaleFactor budget p z • z = z
    rw [divisibleBudgetScaleFactor_eq_one hbudget p z hz.2, one_smul]
  have hopen : IsOpen (f ⁻¹' u) := hu.preimage hfcont
  have hp_in : p ∈ f ⁻¹' u := by simpa only [Set.mem_preimage, hfp] using hzu
  apply Filter.mem_of_superset (hopen.mem_nhds hp_in)
  intro p' hp'
  exact ⟨f p', divisibleBudgetScaleFactor_affordable hbudget hq p' z hz.1, hp'⟩

end FairDivision.FE
