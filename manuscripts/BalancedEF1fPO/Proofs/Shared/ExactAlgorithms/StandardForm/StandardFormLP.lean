import Mathlib

/-!
# Finite rational linear programs in standard form

This module isolates the finite algebra needed for the manuscript's two
basic-solution arguments. A feasible vector is nonnegative and satisfies
`A.mulVec x = b`; the objective is a finite rational dot product. The eventual
support-reduction theorem will produce an optimal feasible vector with
linearly independent positive-support columns. It is kept outside the reader
certificate until that theorem and the basis-extension bridge compile.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Nonnegative solutions of a finite rational equality system. -/
def StandardFeasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ A.mulVec x = b

/-- A linear objective on a finite vector of variables. -/
def standardObjective {c : ℕ}
    (cost x : Fin c → ℚ) : ℚ :=
  ∑ j, cost j * x j

/-- An optimal feasible solution for a finite standard-form rational LP. -/
def IsOptimalStandardSolution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost x : Fin c → ℚ) : Prop :=
  StandardFeasible A b x ∧
    ∀ y, StandardFeasible A b y →
      standardObjective cost y ≤ standardObjective cost x

/-- The positive support of a nonnegative variable vector. -/
def standardPositiveSupport {c : ℕ} (x : Fin c → ℚ) :
    Finset (Fin c) :=
  Finset.univ.filter (fun j => 0 < x j)

/-- The objective is additive in the variable vector. -/
theorem standardObjective_add {c : ℕ}
    (cost x y : Fin c → ℚ) :
    standardObjective cost (x + y) =
      standardObjective cost x + standardObjective cost y := by
  simp [standardObjective, mul_add, Finset.sum_add_distrib]

/-- The objective is homogeneous in the variable vector. -/
theorem standardObjective_smul {c : ℕ}
    (cost x : Fin c → ℚ) (t : ℚ) :
    standardObjective cost (t • x) =
      t * standardObjective cost x := by
  simp [standardObjective, Finset.mul_sum, mul_left_comm, mul_comm]

/-- Adding a nullspace vector preserves the equality constraints; only
nonnegativity remains to be checked. -/
theorem standardFeasible_add_null {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x d : Fin c → ℚ) (t : ℚ)
    (hx : StandardFeasible A b x)
    (hd : A.mulVec d = 0)
    (hnonneg : ∀ j, 0 ≤ (x + t • d) j) :
    StandardFeasible A b (x + t • d) := by
  refine ⟨hnonneg, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hd, smul_zero, add_zero]
  exact hx.2

/-- A nullspace direction supported on positive variables can be followed until
one positive coordinate becomes zero. This finite minimum-ratio lemma is the
algebraic step in the basic-solution proof. -/
theorem exists_nonnegative_erase_coordinate {c : ℕ}
    (x d : Fin c → ℚ)
    (hx : ∀ j, 0 ≤ x j)
    (hd_support : ∀ j, x j = 0 → d j = 0)
    (hpos : ∃ j, 0 < d j) :
    ∃ t : ℚ, 0 < t ∧
      (∀ j, 0 ≤ x j - t * d j) ∧
      (∀ j, x j = 0 → x j - t * d j = 0) ∧
      ∃ j, 0 < x j ∧ x j - t * d j = 0 := by
  classical
  let s : Finset (Fin c) := Finset.univ.filter (fun j => 0 < d j)
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := hpos
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j₀, hj₀, hmin⟩ :
      ∃ j₀ ∈ s, ∀ j ∈ s, x j₀ / d j₀ ≤ x j / d j := by
    apply s.exists_min_image (fun j => x j / d j)
    exact hs
  have hd₀ : 0 < d j₀ := (Finset.mem_filter.mp hj₀).2
  have hx₀ : 0 < x j₀ := by
    have hnot : x j₀ ≠ 0 := by
      intro hzero
      have : d j₀ = 0 := hd_support j₀ hzero
      linarith
    exact lt_of_le_of_ne (hx j₀) (Ne.symm hnot)
  let t : ℚ := x j₀ / d j₀
  have ht : 0 < t := div_pos hx₀ hd₀
  refine ⟨t, ht, ?_, ?_, j₀, hx₀, ?_⟩
  · intro j
    by_cases hdj : 0 < d j
    · have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
      have hbound : t * d j ≤ x j :=
        (le_div_iff₀ hdj).mp (hmin j hjs)
      linarith
    · have hdjle : d j ≤ 0 := le_of_not_gt hdj
      have hprod : t * d j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hdjle
      linarith [hx j]
  · intro j hj
    simp [hj, hd_support j hj]
  · simp [t, hd₀.ne']

/-- If a nonnegative vector retains zero coordinates and loses one positive
coordinate, its positive support becomes strictly smaller. -/
theorem standardPositiveSupport_strict_of_erase {c : ℕ}
    (x y : Fin c → ℚ) (j₀ : Fin c)
    (hx : ∀ j, 0 ≤ x j)
    (hzero : ∀ j, x j = 0 → y j = 0)
    (hx₀ : 0 < x j₀) (hy₀ : y j₀ = 0) :
    standardPositiveSupport y ⊂ standardPositiveSupport x := by
  have hsubset : standardPositiveSupport y ⊆ standardPositiveSupport x := by
    intro j hj
    have hyj : 0 < y j := by
      simpa [standardPositiveSupport] using hj
    have hxj : 0 < x j := by
      by_contra hnot
      have hxzero : x j = 0 := le_antisymm (le_of_not_gt hnot) (hx j)
      have := hzero j hxzero
      linarith
    simpa [standardPositiveSupport] using hxj
  apply (Finset.ssubset_iff_of_subset hsubset).mpr
  refine ⟨j₀, ?_, ?_⟩
  · simpa [standardPositiveSupport] using hx₀
  · simp [standardPositiveSupport, hy₀]

/-- The corresponding cardinality strictly decreases. -/
theorem standardPositiveSupport_card_lt_of_erase {c : ℕ}
    (x y : Fin c → ℚ) (j₀ : Fin c)
    (hx : ∀ j, 0 ≤ x j)
    (hzero : ∀ j, x j = 0 → y j = 0)
    (hx₀ : 0 < x j₀) (hy₀ : y j₀ = 0) :
    (standardPositiveSupport y).card <
      (standardPositiveSupport x).card :=
  Finset.card_lt_card
    (standardPositiveSupport_strict_of_erase x y j₀ hx hzero hx₀ hy₀)

/-- The objective is subtractive in the variable vector. -/
theorem standardObjective_sub {c : ℕ}
    (cost x y : Fin c → ℚ) :
    standardObjective cost (x - y) =
      standardObjective cost x - standardObjective cost y := by
  simp [standardObjective, mul_sub, Finset.sum_sub_distrib]

/-- Subtracting a scalar nullspace direction preserves the equality rows. -/
theorem standardFeasible_sub_null {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x d : Fin c → ℚ) (t : ℚ)
    (hx : StandardFeasible A b x)
    (hd : A.mulVec d = 0)
    (hnonneg : ∀ j, 0 ≤ (x - t • d) j) :
    StandardFeasible A b (x - t • d) := by
  refine ⟨hnonneg, ?_⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hd, smul_zero, sub_zero]
  exact hx.2

/-- Some positive step against any supported direction remains in the
nonnegative orthant. If the direction has no positive entry, step size one
already works; otherwise use the finite minimum-ratio step. -/
theorem exists_nonnegative_step {c : ℕ}
    (x d : Fin c → ℚ)
    (hx : ∀ j, 0 ≤ x j)
    (hd_support : ∀ j, x j = 0 → d j = 0) :
    ∃ t : ℚ, 0 < t ∧ ∀ j, 0 ≤ x j - t * d j := by
  by_cases hpos : ∃ j, 0 < d j
  · obtain ⟨t, ht, hnonneg, _, _⟩ :=
      exists_nonnegative_erase_coordinate x d hx hd_support hpos
    exact ⟨t, ht, hnonneg⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro j
    have hdj : d j ≤ 0 := le_of_not_gt (by
      intro h
      exact hpos ⟨j, h⟩)
    linarith [hx j]

/-- A direction supported on an optimum's positive coordinates, and lying
in the equality matrix's nullspace, has zero objective slope. -/
theorem optimal_supported_null_objective_zero {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost x d : Fin c → ℚ)
    (hopt : IsOptimalStandardSolution A b cost x)
    (hd : A.mulVec d = 0)
    (hd_support : ∀ j, x j = 0 → d j = 0) :
    standardObjective cost d = 0 := by
  have hslope_nonneg (e : Fin c → ℚ)
      (he : A.mulVec e = 0)
      (he_support : ∀ j, x j = 0 → e j = 0) :
      0 ≤ standardObjective cost e := by
    obtain ⟨t, ht, hnonneg⟩ :=
      exists_nonnegative_step x e hopt.1.1 he_support
    have hfeas : StandardFeasible A b (x - t • e) :=
      standardFeasible_sub_null A b x e t hopt.1 he (by
        intro j
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hnonneg j)
    have hle := hopt.2 (x - t • e) hfeas
    rw [standardObjective_sub, standardObjective_smul] at hle
    have hprod : 0 ≤ t * standardObjective cost e := by linarith
    exact (mul_nonneg_iff_of_pos_left ht).mp hprod
  have hpos := hslope_nonneg d hd hd_support
  have hdneg : A.mulVec (-d) = 0 := by
    calc
      A.mulVec (-d) = A.mulVec ((-1 : ℚ) • d) := by simp
      _ = (-1 : ℚ) • A.mulVec d := by rw [Matrix.mulVec_smul]
      _ = 0 := by rw [hd]; simp
  have hneg : 0 ≤ standardObjective cost (-d) :=
    hslope_nonneg (-d) hdneg (by
      intro j hj
      simp [hd_support j hj])
  have hobjneg : standardObjective cost (-d) =
      -standardObjective cost d := by
    simp [standardObjective, Finset.sum_neg_distrib]
  rw [hobjneg] at hneg
  linarith

/-- A basic standard-form solution has no nonzero equality-nullspace direction
supported entirely on its positive coordinates. This is the kernel form of
linear independence of its positive-support columns. -/
def IsBasicStandardSolution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (x : Fin c → ℚ) : Prop :=
  ∀ d : Fin c → ℚ, A.mulVec d = 0 →
    (∀ j, x j = 0 → d j = 0) → d = 0

/-- If a finite standard-form rational LP has an optimum, it has an optimum
whose positive-support columns are independent (in the kernel sense). -/
theorem exists_optimal_basic_standard_solution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ)
    (hex : ∃ x, IsOptimalStandardSolution A b cost x) :
    ∃ x, IsOptimalStandardSolution A b cost x ∧
      IsBasicStandardSolution A x := by
  classical
  let T : Set (Fin c → ℚ) :=
    {x | IsOptimalStandardSolution A b cost x}
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx⟩
  let x : Fin c → ℚ :=
    Function.argminOn (fun y => (standardPositiveSupport y).card) T hT
  have hx : IsOptimalStandardSolution A b cost x :=
    Function.argminOn_mem _ T hT
  refine ⟨x, hx, ?_⟩
  by_contra hbasic
  unfold IsBasicStandardSolution at hbasic
  push_neg at hbasic
  obtain ⟨d, hd, hd_support, hne⟩ := hbasic
  have hobj : standardObjective cost d = 0 :=
    optimal_supported_null_objective_zero A b cost x d hx hd hd_support
  have hcoord : ∃ j, d j ≠ 0 := by
    by_contra! hzero
    apply hne
    funext j
    exact hzero j
  let e : Fin c → ℚ :=
    if ∃ j, 0 < d j then d else -d
  have hepos : ∃ j, 0 < e j := by
    by_cases hpos : ∃ j, 0 < d j
    · simpa [e, hpos] using hpos
    · obtain ⟨j, hj⟩ := hcoord
      refine ⟨j, ?_⟩
      have hdj : d j ≤ 0 := le_of_not_gt (by
        intro h
        exact hpos ⟨j, h⟩)
      have hdjneg : d j < 0 := lt_of_le_of_ne hdj hj
      simpa [e, hpos] using neg_pos.mpr hdjneg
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
    by_cases hpos : ∃ j, 0 < d j
    · simpa [e, hpos] using hd_support j hj
    · simpa [e, hpos] using congrArg Neg.neg (hd_support j hj)
  have heobj : standardObjective cost e = 0 := by
    by_cases hpos : ∃ j, 0 < d j
    · simpa [e, hpos] using hobj
    · have hnegobj : standardObjective cost (-d) =
          -standardObjective cost d := by
        simp [standardObjective, Finset.sum_neg_distrib]
      simpa [e, hpos, hnegobj, hobj]
  obtain ⟨t, ht, hnonneg, hzero, j₀, hj₀, hy₀⟩ :=
    exists_nonnegative_erase_coordinate x e hx.1.1 hesupport hepos
  let y : Fin c → ℚ := x - t • e
  have hyfeas : StandardFeasible A b y :=
    standardFeasible_sub_null A b x e t hx.1 hekernel (by
      intro j
      simpa [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hnonneg j)
  have hyeq : standardObjective cost y = standardObjective cost x := by
    simp [y, standardObjective_sub, standardObjective_smul, heobj]
  have hyopt : IsOptimalStandardSolution A b cost y := by
    refine ⟨hyfeas, ?_⟩
    intro z hz
    rw [hyeq]
    exact hx.2 z hz
  have hstrict : (standardPositiveSupport y).card <
      (standardPositiveSupport x).card := by
    apply standardPositiveSupport_card_lt_of_erase x y j₀ hx.1.1
    · intro j hj
      simpa [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        using hzero j hj
    · exact hj₀
    · simpa [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hy₀
  have hmin : (standardPositiveSupport x).card ≤
      (standardPositiveSupport y).card := by
    simpa [x] using (Function.argminOn_le
      (fun z : Fin c → ℚ => (standardPositiveSupport z).card) T hyopt)
  exact (not_le_of_gt hstrict) hmin

end FairDivision.FE
