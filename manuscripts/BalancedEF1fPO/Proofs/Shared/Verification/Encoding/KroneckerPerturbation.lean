import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ShiftedComparisonDegree
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonPolynomialHeight
import FairDivision.Computation.Optimization.Convexity.RowKroneckerPolynomial
import FairDivision.Computation.Optimization.Convexity.ReciprocalIntegerRoot
import Lax109476Proofs.RationalSizeBounds
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonRankPattern
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.DeterminantCoordinateDegree

/-! An explicit rational perturbation preserving every generic comparison minor. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.KroneckerPerturbation
open FairDivision.Optimization

def coefficientCap (n V : ℕ) := 2*(2*n+1)^(2*n)*(V+1)^(2*n)

def denominator (n V : ℕ) (σ : ℚ) := 2^(coefficientCap n V + σ.den).size

def values {n m : ℕ} (v : Fin n → Fin m → ℤ) (Q : ℕ) (i : Fin n) (g : Fin m) : ℚ :=
  (v i g : ℚ)+(1/(Q:ℚ))^RowKroneckerCode.exponent i g

private theorem map_minor {n m k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Fin n → Fin m → R) (anchor : Fin n)
    (rows : Fin k → ComparisonEquationRow n m) (cols : Fin k → ComparisonEquationColumn n anchor) :
    f ((comparisonEquationMatrix v anchor).submatrix rows cols).det =
      ((comparisonEquationMatrix (fun i g => f (v i g)) anchor).submatrix rows cols).det := by
  rw [RingHom.map_det]
  change (((comparisonEquationMatrix v anchor).submatrix rows cols).map f).det = _
  rw [← Matrix.submatrix_map, comparisonEquationMatrix_map]

theorem realizes {n m V : ℕ} (hm : 0 < m) (v : Fin n → Fin m → ℤ) (hv : ∀ i g, (v i g).natAbs ≤ V)
    (anchor : Fin n) {Q : ℕ} (hQ : coefficientCap n V < Q) :
    RealizesGenericComparisonMinorPattern anchor (values v Q) := by
  classical
  intro k rows cols
  let E (i : Fin n) (g : Fin m) := RowKroneckerCode.exponent i g
  let Z := MvPolynomial (Fin n × Fin m) ℤ
  let R := MvPolynomial (Fin n × Fin m) ℚ
  let shifted := ShiftedComparisonDegree.shifted v
  let P : Z := ((comparisonEquationMatrix shifted anchor).submatrix rows cols).det
  let F := RowKroneckerPolynomial.substitute n m ℤ
  let U := ((comparisonEquationMatrix (ComparisonPolynomialHeight.entry v E) anchor).submatrix rows cols).det
  let x : ℚ := 1/(Q:ℚ)
  have hF (i : Fin n) (g : Fin m) : F (shifted i g) = ComparisonPolynomialHeight.entry v E i g := by
    simp only [shifted,ShiftedComparisonDegree.shifted,F,RowKroneckerPolynomial.substitute,ComparisonPolynomialHeight.entry,E,map_add,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  have hU : F P = U := by simpa only [P,U,hF] using map_minor F shifted anchor rows cols
  let evalQ := (Polynomial.aeval x : Polynomial ℤ →ₐ[ℤ] ℚ).toRingHom
  have hEval (i : Fin n) (g : Fin m) : evalQ (ComparisonPolynomialHeight.entry v E i g) = values v Q i g := by
    simp [evalQ,ComparisonPolynomialHeight.entry,values,E,x]
  have hval : evalQ U = ((comparisonEquationMatrix (values v Q) anchor).submatrix rows cols).det := by
    simpa only [U,hEval] using map_minor evalQ (ComparisonPolynomialHeight.entry v E) anchor rows cols
  constructor
  · intro hp hzero
    apply hp
    rw [← genericComparisonEquationMinor_eval anchor (values v Q) rows cols, hzero, map_zero]
  · intro hgen
    have hcols : Function.Injective cols := by
      by_contra hc
      exact hgen (det_submatrix_eq_zero_of_not_injective_cols _ rows cols hc)
    have hk' := Fintype.card_le_of_injective _ hcols
    simp only [Fintype.card_fin,card_comparisonEquationColumn] at hk'
    have hk : k ≤ 2*n := by omega
    let undo : Z →+* R := MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℚ))
      (fun s => MvPolynomial.X s - MvPolynomial.C (v s.1 s.2 : ℚ))
    have hu (i : Fin n) (g : Fin m) : undo (shifted i g) = MvPolynomial.X (i,g) := by
      have castC (z : ℤ) : undo (MvPolynomial.C z) = MvPolynomial.C (z : ℚ) :=
        MvPolynomial.eval₂Hom_C _ _ _
      have castX (s : Fin n × Fin m) : undo (MvPolynomial.X s) = MvPolynomial.X s - MvPolynomial.C (v s.1 s.2 : ℚ) :=
        MvPolynomial.eval₂Hom_X' _ _ _
      change undo (MvPolynomial.C (v i g) + MvPolynomial.X (i,g)) = _
      rw [map_add, castC, castX]
      abel
    have hP : P ≠ 0 := by
      intro hz
      apply hgen
      have hmap := map_minor undo shifted anchor rows cols
      change undo P = _ at hmap
      rw [hz,map_zero] at hmap
      simpa only [hu,genericComparisonEquationMatrix] using hmap.symm
    have hnon : U ≠ 0 := hU ▸ RowKroneckerPolynomial.nonzero hm P
      (fun e he => ShiftedComparisonDegree.minor_row_degree v anchor rows cols hcols e he) hP
    have hB := ComparisonPolynomialHeight.determinant v hv E anchor rows cols U.natDegree
    change U.leadingCoeff.natAbs ≤ 2*k.factorial*(V+1)^k at hB
    have hfac : k.factorial ≤ (2*n+1)^(2*n) := k.factorial_le_pow.trans
      ((Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) hk))
    have hcap : 2*k.factorial*(V+1)^k ≤ coefficientCap n V :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hfac) (Nat.pow_le_pow_right (by omega) hk)
    rw [← hval]
    exact ReciprocalIntegerRoot.reciprocal_not_root U hnon Q ((hB.trans hcap).trans_lt hQ)

theorem nearby {n m V : ℕ} (hm : 0 < m) (v : Fin n → Fin m → ℤ) (hv : ∀ i g, (v i g).natAbs ≤ V)
    (anchor : Fin n) (σ : ℚ) (hσ : 0 < σ) :
    RealizesGenericComparisonMinorPattern anchor (values v (denominator n V σ)) ∧
      ∀ i g, 0 < values v (denominator n V σ) i g - (v i g : ℚ) ∧
        values v (denominator n V σ) i g - (v i g : ℚ) < σ := by
  let Q := denominator n V σ
  have hQb : coefficientCap n V + σ.den < Q := Nat.lt_size_self _
  have hden : 0 < σ.den := σ.den_pos
  have hQ : 0 < (Q:ℚ) := by exact_mod_cast (by omega : 0 < Q)
  have hD : 0 < (σ.den:ℚ) := by exact_mod_cast hden
  have hbase : 0 < (1/(Q:ℚ)) := by positivity
  have hone : (1/(Q:ℚ)) ≤ 1 := (div_le_one hQ).mpr (by exact_mod_cast (by omega : 1 ≤ Q))
  have hlt : (1/(Q:ℚ)) < 1/(σ.den:ℚ) := one_div_lt_one_div_of_lt hD (by exact_mod_cast (by omega : σ.den < Q))
  have hmin : (1/(σ.den:ℚ)) ≤ σ := by
    conv_rhs => rw [← σ.num_div_den]
    apply div_le_div_of_nonneg_right _ hD.le
    exact_mod_cast (by have := Rat.num_pos.mpr hσ; omega : (1 : ℤ) ≤ σ.num)
  refine ⟨realizes hm v hv anchor (by omega), ?_⟩
  intro i g
  have he : 0 < RowKroneckerCode.exponent i g := by unfold RowKroneckerCode.exponent; positivity
  have hpow : (1/(Q:ℚ))^RowKroneckerCode.exponent i g ≤ 1/(Q:ℚ) := by
    simpa using pow_le_pow_of_le_one hbase.le hone (show 1 ≤ RowKroneckerCode.exponent i g by omega)
  simp only [values, add_sub_cancel_left]
  exact ⟨pow_pos hbase _, hpow.trans_lt (hlt.trans_le hmin)⟩

end FairDivision.FE.MixedManna.KroneckerPerturbation
