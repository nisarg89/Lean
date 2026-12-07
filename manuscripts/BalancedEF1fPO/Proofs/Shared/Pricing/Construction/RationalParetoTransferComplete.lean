import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoTransferRows

/-!
# Rational point under a real balanced Pareto improvement

A strict real total gain admits a positive rational lower bound below one.
The remaining Pareto-test requirements are finite rational weak rows, so the
already compiled Farkas transfer supplies an exact rational allocation with
that positive gain. The boxed LP's margin coordinate is added separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every real balanced Pareto improvement supplies a rational allocation
satisfying all transfer rows with a strictly positive gain lower bound at
most one. -/
theorem exists_rationalParetoTransfer_of_real_improvement {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (x : Fin n → Fin m → ℝ)
    (hx : ParetoTestFeasible (fun i g => (v i g : ℝ)) A x)
    (hstrict :
      (∑ i : Fin n,
        additiveValue (fun i g => (v i g : ℝ)) i (bundle A i)) <
      ∑ i : Fin n,
        fractionalValue (fun i g => (v i g : ℝ)) x i) :
    ∃ q : ℚ, ∃ y : Fin n × Fin m → ℚ,
      0 < q ∧ q ≤ 1 ∧
      ∀ row : RationalParetoTransferRow n m,
        rationalParetoTransferRhs v A q row ≤
          ∑ k : Fin n × Fin m,
            rationalParetoTransferMatrix v row k * y k := by
  classical
  have hgap : (0 : ℝ) < min 1
      ((∑ i : Fin n,
        fractionalValue (fun i g => (v i g : ℝ)) x i) -
       ∑ i : Fin n,
        additiveValue (fun i g => (v i g : ℝ)) i (bundle A i)) := by
    apply lt_min (by norm_num)
    exact sub_pos.mpr hstrict
  obtain ⟨q, hqposR, hqsmall⟩ :
      ∃ q : ℚ, (0 : ℝ) < q ∧
        (q : ℝ) < min 1
          ((∑ i : Fin n,
            fractionalValue (fun i g => (v i g : ℝ)) x i) -
           ∑ i : Fin n,
            additiveValue (fun i g => (v i g : ℝ)) i (bundle A i)) :=
    exists_rat_btwn hgap
  have hqpos : 0 < q := by exact_mod_cast hqposR
  have hqone : q ≤ 1 := by
    have hqoneR : (q : ℝ) ≤ 1 :=
      (lt_min_iff.mp hqsmall).1.le
    exact_mod_cast hqoneR
  have hgain :
      (∑ i : Fin n,
        additiveValue (fun i g => (v i g : ℝ)) i (bundle A i)) +
        (q : ℝ) ≤
      ∑ i : Fin n,
        fractionalValue (fun i g => (v i g : ℝ)) x i := by
    have h := (lt_min_iff.mp hqsmall).2
    linarith
  obtain ⟨y, _, hy⟩ :=
    exists_rational_sign_pattern_with_weak_bounds_finite
      (I := Fin 0) (J := RationalParetoTransferRow n m)
      (C := Fin n × Fin m)
      (fun i => i.elim0) (fun i => i.elim0)
      (rationalParetoTransferMatrix v)
      (rationalParetoTransferRhs v A q)
      (fun k => x k.1 k.2)
      (by intro i; exact i.elim0)
      (rationalParetoTransfer_real_feasible v A q hqpos.le x hx hgain)
  exact ⟨q, y, hqpos, hqone, hy⟩

end FairDivision.FE
