import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisExtension
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GeneralIntegerBasisGap

/-!
# The manuscript's original-matrix basis denominator

After redundant equality rows have been removed, the columns span the row
space. Extend the independent positive support of the existing basic solution
to a full column basis, adding only zero coordinates. Cramer's rule now uses
an actual square submatrix of the original integer matrix, with unchanged
coefficient bound B. This is the basis argument stated in the manuscript;
the earlier Gram denominator is not used here.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Adding only zero coordinates to an independent positive support leaves
the represented feasible point unchanged. -/
theorem standardExtendZero_eq_of_positiveSupport_subset {c : ℕ}
    (x : Fin c → ℚ) (hx : ∀ j,0 ≤ x j) (S : Finset (Fin c))
    (hS : standardPositiveSupport x ⊆ S) :
    standardExtendZero S (fun j : S => x j.1) = x := by
  classical
  funext j
  by_cases hj : j ∈ S
  · simp [standardExtendZero,hj]
  · have hZero : x j = 0 := by
      apply le_antisymm _ (hx j)
      apply le_of_not_gt
      intro hPos
      exact hj (hS (by simp [standardPositiveSupport,hPos]))
    simp [standardExtendZero,hj,hZero]

/-- A positive coordinate of a basic solution has the sharp r! B^r gap,
using the full original-matrix column basis from the manuscript. -/
theorem positive_basic_integer_standard_coordinate_ge_basis {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (x : Fin c → ℚ) (j : Fin c) (B : ℕ) (hB : 0 < B)
    (hentry : ∀ i l,|A i l| ≤ (B : ℤ))
    (hspan : Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).col) = ⊤)
    (hfeasible : StandardFeasible (A.map (Int.castRingHom ℚ))
      (fun i => (b i : ℚ)) x)
    (hbasic : IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x)
    (hj : 0 < x j) :
    1 / ((r.factorial : ℚ)*(B : ℚ)^r) ≤ x j := by
  classical
  let Aq := A.map (Int.castRingHom ℚ)
  let S₀ := standardPositiveSupport x
  have hLI : LinearIndependent ℚ (standardRestrictedMatrix Aq S₀).col :=
    Matrix.mulVec_injective_iff.mp (basic_restricted_mulVec_injective Aq x hbasic)
  have hLIon : LinearIndepOn ℚ Aq.col (S₀ : Set (Fin c)) := by
    change LinearIndependent ℚ ((S₀ : Set (Fin c)).domRestrict Aq.col)
    exact hLI
  obtain ⟨S,hSubset,hCard,hBasis⟩ :=
    exists_full_column_basis_of_independent_support Aq S₀ hLIon hspan
  let e : Fin r ≃ S := (S.orderIsoOfFin hCard).toEquiv
  let M : Matrix (Fin r) (Fin r) ℤ := A.submatrix id (fun i => (e i).1)
  let z : S → ℚ := fun l => x l.1
  let y : Fin r → ℚ := z ∘ e
  have hExt : standardExtendZero S z = x :=
    standardExtendZero_eq_of_positiveSupport_subset x hfeasible.1 S hSubset
  have hRestricted : (standardRestrictedMatrix Aq S).mulVec z = fun i => (b i : ℚ) := by
    rw [←standardRestricted_mulVec,hExt]
    exact hfeasible.2
  have hMap : M.map (Int.castRingHom ℚ) = (standardRestrictedMatrix Aq S).submatrix id e := rfl
  have hColumn : (M.map (Int.castRingHom ℚ)).col =
      (standardRestrictedMatrix Aq S).col ∘ e := rfl
  have hSquareLI : LinearIndependent ℚ (M.map (Int.castRingHom ℚ)).col := by
    rw [hColumn]
    exact hBasis.comp e e.injective
  have hDetQ : (M.map (Int.castRingHom ℚ)).det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hSquareLI)
  have hDet : M.det ≠ 0 := by
    intro h
    apply hDetQ
    change ((Int.castRingHom ℚ).mapMatrix M).det = 0
    rw [← (Int.castRingHom ℚ).map_det M, h]
    simp
  have hSolve : (M.map (Int.castRingHom ℚ)).mulVec y = fun i => (b i : ℚ) := by
    rw [hMap]
    change ((standardRestrictedMatrix Aq S).submatrix id e).mulVec (z ∘ e) = _
    rw [Matrix.submatrix_mulVec_equiv]
    simpa [Function.comp_def] using hRestricted
  have hjS : j ∈ S := hSubset (by simp [S₀,standardPositiveSupport,hj])
  let k : Fin r := e.symm ⟨j,hjS⟩
  have hY : y k = x j := by simp [y,z,k]
  have hGap := positive_integer_basis_coordinate_ge_fintype M b y k B hB
    (fun i l => hentry i (e l).1) hDet hSolve (by rw [hY];exact hj)
  simpa [hY] using hGap

/-- The exact denominator bound at a positive optimum, retaining the same
optimal basic solution selected by the existing manuscript LP proof. -/
theorem positive_optimal_standard_gain_ge_basis {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (cost : Fin c → ℚ) (B : ℕ) (hB : 0 < B)
    (hentry : ∀ i j,|A i j| ≤ (B : ℤ))
    (hspan : Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).col) = ⊤)
    (hcost : ∀ j,cost j=0 ∨ cost j=1)
    (hex : ∃ y,IsOptimalStandardSolution (A.map (Int.castRingHom ℚ))
      (fun i => (b i : ℚ)) cost y ∧ 0 < standardObjective cost y) :
    ∃ x,IsOptimalStandardSolution (A.map (Int.castRingHom ℚ))
      (fun i => (b i : ℚ)) cost x ∧
      IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x ∧
      1 / ((r.factorial : ℚ)*(B : ℚ)^r) ≤ standardObjective cost x := by
  obtain ⟨y,hy,hypos⟩ := hex
  obtain ⟨x,hx,hBasic⟩ := exists_optimal_basic_standard_solution
    (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) cost ⟨y,hy⟩
  have hxPos : 0 < standardObjective cost x := lt_of_lt_of_le hypos (hx.2 y hy.1)
  have hTerms (j : Fin c) : 0 ≤ cost j*x j := by
    rcases hcost j with h | h
    · simp [h]
    · simpa [h] using hx.1.1 j
  obtain ⟨j,hj⟩ : ∃ j,0 < cost j*x j := by
    by_contra h
    push_neg at h
    exact (not_le_of_gt hxPos) (Finset.sum_nonpos (fun j _ => h j))
  have hCost : cost j=1 := (hcost j).resolve_left (by intro h;simp [h] at hj)
  have hX : 0 < x j := by simpa [hCost] using hj
  have hGap := positive_basic_integer_standard_coordinate_ge_basis A b x j B hB
    hentry hspan hx.1 hBasic hX
  have hSingle : x j ≤ standardObjective cost x := by
    simpa [standardObjective,hCost] using Finset.single_le_sum
      (fun l (_ : l ∈ (Finset.univ : Finset (Fin c))) => hTerms l) (Finset.mem_univ j)
  exact ⟨x,hx,hBasic,hGap.trans hSingle⟩

/-- Claim2's literal integer-LP bit bound: the row count is at most d
and every original coefficient is at most 2^b in absolute value. -/
theorem positive_basic_integer_standard_coordinate_ge_bit_bound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (rhs : Fin r → ℤ)
    (x : Fin c → ℚ) (j : Fin c) (d b : ℕ)
    (hrd : r ≤ d)
    (hentry : ∀ i l, |A i l| ≤ ((2 ^ b : ℕ) : ℤ))
    (hspan : Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).col) = ⊤)
    (hfeasible : StandardFeasible (A.map (Int.castRingHom ℚ))
      (fun i => (rhs i : ℚ)) x)
    (hbasic : IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x)
    (hj : 0 < x j) :
    1 / ((d.factorial : ℚ) * (2 : ℚ) ^ (b * d)) ≤ x j := by
  have hB : 0 < (2 ^ b : ℕ) := by positivity
  have hnat : r.factorial * (2 ^ b : ℕ) ^ r ≤
      d.factorial * (2 ^ b : ℕ) ^ d :=
    Nat.mul_le_mul (Nat.factorial_le hrd) (Nat.pow_le_pow_right hB hrd)
  have hrat : (r.factorial : ℚ) * ((2 ^ b : ℕ) : ℚ) ^ r ≤
      (d.factorial : ℚ) * ((2 ^ b : ℕ) : ℚ) ^ d := by
    exact_mod_cast hnat
  have hdenpos : (0 : ℚ) <
      (r.factorial : ℚ) * ((2 ^ b : ℕ) : ℚ) ^ r := by positivity
  have hgap := positive_basic_integer_standard_coordinate_ge_basis
    A rhs x j (2 ^ b) hB hentry hspan hfeasible hbasic hj
  have h := (one_div_le_one_div_of_le hdenpos hrat).trans hgap
  simpa only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using h

/-- The zero-or-gap form used for the optimum coincidence variable t.
The manuscript's additional column bound c≤d is not needed for this estimate. -/
theorem basic_integer_standard_coordinate_zero_or_ge_bit_bound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (rhs : Fin r → ℤ)
    (x : Fin c → ℚ) (j : Fin c) (d b : ℕ)
    (hrd : r ≤ d)
    (hentry : ∀ i l, |A i l| ≤ ((2 ^ b : ℕ) : ℤ))
    (hspan : Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).col) = ⊤)
    (hfeasible : StandardFeasible (A.map (Int.castRingHom ℚ))
      (fun i => (rhs i : ℚ)) x)
    (hbasic : IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x) :
    x j = 0 ∨ 1 / ((d.factorial : ℚ) * (2 : ℚ) ^ (b * d)) ≤ x j := by
  by_cases hj : 0 < x j
  · exact Or.inr (positive_basic_integer_standard_coordinate_ge_bit_bound
      A rhs x j d b hrd hentry hspan hfeasible hbasic hj)
  · exact Or.inl (le_antisymm (le_of_not_gt hj) (hfeasible.1 j))

end FairDivision.FE

#print axioms FairDivision.FE.positive_basic_integer_standard_coordinate_ge_bit_bound

#print axioms FairDivision.FE.basic_integer_standard_coordinate_zero_or_ge_bit_bound
