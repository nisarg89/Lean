import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormGram

/-!
# Basic feasible point without boundedness

Every nonempty rational standard-form system has a feasible point whose
positive columns are linearly independent. The proof minimizes the finite
positive-support cardinality and moves along a kernel direction until one
positive coordinate vanishes. No objective or boundedness assumption is
needed. This is the first bridge to enumerating full slack-augmented bases
for fixed-dimensional rational LP feasibility.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Any feasible rational equality system in nonnegative variables has a
basic feasible rational point. -/
theorem exists_basic_standard_feasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y) :
    ∃ x : Fin c → ℚ, StandardFeasible A b x ∧
      IsBasicStandardSolution A x := by
  classical
  let T : Set (Fin c → ℚ) := {x | StandardFeasible A b x}
  have hT : T.Nonempty := ⟨y, hy⟩
  let x : Fin c → ℚ :=
    Function.argminOn (fun z => (standardPositiveSupport z).card) T hT
  have hx : StandardFeasible A b x := Function.argminOn_mem _ T hT
  refine ⟨x, hx, ?_⟩
  by_contra hbasic
  unfold IsBasicStandardSolution at hbasic
  push Not at hbasic
  obtain ⟨d, hd, hd_support, hne⟩ := hbasic
  have hpositive : (∃ j, 0 < d j) ∨ (∃ j, d j < 0) := by
    by_cases hpos : ∃ j, 0 < d j
    · exact Or.inl hpos
    · right
      have hj : ∃ j, d j ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        exact hne (funext hnone)
      obtain ⟨j, hj⟩ := hj
      refine ⟨j, ?_⟩
      have hle : d j ≤ 0 := le_of_not_gt (by
        intro h
        exact hpos ⟨j, h⟩)
      exact lt_of_le_of_ne hle hj
  let e : Fin c → ℚ :=
    if ∃ j, 0 < d j then d else -d
  have hepos : ∃ j, 0 < e j := by
    by_cases hpos : ∃ j, 0 < d j
    · simpa [e, hpos] using hpos
    · obtain ⟨j, hj⟩ := hpositive.resolve_left hpos
      exact ⟨j, by simpa [e, hpos] using neg_pos.mpr hj⟩
  have hdneg : A.mulVec (-d) = 0 := by
    calc
      A.mulVec (-d) = A.mulVec ((-1 : ℚ) • d) := by simp
      _ = (-1 : ℚ) • A.mulVec d := by rw [Matrix.mulVec_smul]
      _ = 0 := by rw [hd]; simp
  have hekernel : A.mulVec e = 0 := by
    by_cases hpos : ∃ j, 0 < d j
    · simpa [e, hpos] using hd
    · simpa [e, hpos] using hdneg
  have hesupport : ∀ j, x j = 0 → e j = 0 := by
    intro j hj
    by_cases hpos : ∃ k, 0 < d k
    · simpa [e, hpos] using hd_support j hj
    · simpa [e, hpos] using congrArg Neg.neg (hd_support j hj)
  obtain ⟨t, ht, hnonneg, hzero, j₀, hj₀, hz₀⟩ :=
    exists_nonnegative_erase_coordinate x e hx.1 hesupport hepos
  let z : Fin c → ℚ := x - t • e
  have hzfeas : StandardFeasible A b z :=
    standardFeasible_sub_null A b x e t hx hekernel (by
      intro j
      simpa [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hnonneg j)
  have hstrict : (standardPositiveSupport z).card <
      (standardPositiveSupport x).card := by
    apply standardPositiveSupport_card_lt_of_erase x z j₀ hx.1
    · intro j hj
      simpa [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        using hzero j hj
    · exact hj₀
    · simpa [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hz₀
  have hmin : (standardPositiveSupport x).card ≤
      (standardPositiveSupport z).card := by
    simpa [x] using (Function.argminOn_le
      (fun w : Fin c → ℚ => (standardPositiveSupport w).card) T hzfeas)
  exact (not_le_of_gt hstrict) hmin

end FairDivision.FE
