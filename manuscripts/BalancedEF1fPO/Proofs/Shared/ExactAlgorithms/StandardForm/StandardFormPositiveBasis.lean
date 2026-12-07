import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormLP

/-!
# Support reduction for a positive feasible LP point

The utility-space improvement LP is bounded because its allocation weights
sum to one. In particular, every nonzero equality-nullspace direction has
both positive and negative coordinates. Starting from a positive feasible
rational point, choose a feasible point above the same objective threshold
with minimum positive support. A nullspace direction could then be followed
in a nondecreasing-objective direction until a coordinate disappears,
contradicting minimality. This avoids a separate rational optimum-attainment
argument while retaining the manuscript's basic-solution denominator step.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- If every nonzero nullspace direction has both signs, any feasible point
can be replaced by a basic feasible point with at least as much objective. -/
theorem exists_basic_standard_solution_objective_ge {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ) (y : Fin c → ℚ)
    (hy : StandardFeasible A b y)
    (hmixed : ∀ d : Fin c → ℚ, A.mulVec d = 0 → d ≠ 0 →
      (∃ j, 0 < d j) ∧ (∃ j, d j < 0)) :
    ∃ x : Fin c → ℚ,
      StandardFeasible A b x ∧
      IsBasicStandardSolution A x ∧
      standardObjective cost y ≤ standardObjective cost x := by
  classical
  let q := standardObjective cost y
  let T : Set (Fin c → ℚ) :=
    {x | StandardFeasible A b x ∧ q ≤ standardObjective cost x}
  have hT : T.Nonempty := ⟨y, hy, le_refl _⟩
  let x : Fin c → ℚ :=
    Function.argminOn (fun z => (standardPositiveSupport z).card) T hT
  have hx : StandardFeasible A b x ∧ q ≤ standardObjective cost x :=
    Function.argminOn_mem _ T hT
  refine ⟨x, hx.1, ?_, hx.2⟩
  by_contra hbasic
  unfold IsBasicStandardSolution at hbasic
  push Not at hbasic
  obtain ⟨d, hd, hd_support, hne⟩ := hbasic
  obtain ⟨hplus, hminus⟩ := hmixed d hd hne
  let e : Fin c → ℚ :=
    if 0 ≤ standardObjective cost d then -d else d
  have hepos : ∃ j, 0 < e j := by
    by_cases hslope : 0 ≤ standardObjective cost d
    · obtain ⟨j, hj⟩ := hminus
      exact ⟨j, by simpa [e, hslope] using neg_pos.mpr hj⟩
    · obtain ⟨j, hj⟩ := hplus
      exact ⟨j, by simpa [e, hslope] using hj⟩
  have hdneg : A.mulVec (-d) = 0 := by
    calc
      A.mulVec (-d) = A.mulVec ((-1 : ℚ) • d) := by simp
      _ = (-1 : ℚ) • A.mulVec d := by rw [Matrix.mulVec_smul]
      _ = 0 := by rw [hd]; simp
  have hekernel : A.mulVec e = 0 := by
    by_cases hslope : 0 ≤ standardObjective cost d
    · simpa [e, hslope] using hdneg
    · simpa [e, hslope] using hd
  have hesupport : ∀ j, x j = 0 → e j = 0 := by
    intro j hj
    by_cases hslope : 0 ≤ standardObjective cost d
    · simpa [e, hslope] using congrArg Neg.neg (hd_support j hj)
    · simpa [e, hslope] using hd_support j hj
  have heobj : standardObjective cost e ≤ 0 := by
    by_cases hslope : 0 ≤ standardObjective cost d
    · have hneg : standardObjective cost (-d) =
          -standardObjective cost d := by
        simp [standardObjective, Finset.sum_neg_distrib]
      simpa [e, hslope, hneg] using neg_nonpos.mpr hslope
    · simpa [e, hslope] using le_of_lt (lt_of_not_ge hslope)
  obtain ⟨t, ht, hnonneg, hzero, j₀, hj₀, hz₀⟩ :=
    exists_nonnegative_erase_coordinate x e hx.1.1 hesupport hepos
  let z : Fin c → ℚ := x - t • e
  have hzfeas : StandardFeasible A b z :=
    standardFeasible_sub_null A b x e t hx.1 hekernel (by
      intro j
      simpa [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hnonneg j)
  have hzobj : standardObjective cost y ≤ standardObjective cost z := by
    have hobj : standardObjective cost z =
        standardObjective cost x - t * standardObjective cost e := by
      simp [z, standardObjective_sub, standardObjective_smul]
    have hprod : t * standardObjective cost e ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht.le heobj
    dsimp [q] at hx
    linarith
  have hstrict : (standardPositiveSupport z).card <
      (standardPositiveSupport x).card := by
    apply standardPositiveSupport_card_lt_of_erase x z j₀ hx.1.1
    · intro j hj
      simpa [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        using hzero j hj
    · exact hj₀
    · simpa [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hz₀
  have hmin : (standardPositiveSupport x).card ≤
      (standardPositiveSupport z).card := by
    simpa [x] using (Function.argminOn_le
      (fun w : Fin c → ℚ => (standardPositiveSupport w).card) T
      ⟨hzfeas, hzobj⟩)
  exact (not_le_of_gt hstrict) hmin

end FairDivision.FE
