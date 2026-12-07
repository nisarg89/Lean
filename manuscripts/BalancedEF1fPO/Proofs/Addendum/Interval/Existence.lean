import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteWitness
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.Copies
import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.RationalFaceBits

/-! Addendum Theorem 1 and Corollary 1, including the real-valued statement
and the rational polynomial-encoding clause. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval

/-- Positive supporting weights for the integral allocation, also used under replication. -/
theorem commonBounds_supported_exists {n m : ℕ} (hn : 0 < n) (lo hi : ℤ)
    (ha : Admissible n m lo hi) (v : Fin n → Fin m → ℝ) :
    ∃ A, IntegralFeasible lo hi A ∧ IsEF11 (additiveAsBundleValue v) A ∧
      ∃ w, Supported lo hi v (integralFractional A) w := by
  let V := max 1 (Optimization.valueL1Bound v)
  have hv (i : Fin n) (g : Fin m) : |v i g| ≤ V := by
    have h := Optimization.weighted_value_abs_le_valueL1Bound v (fun _ => 1)
      (fun _ => ⟨zero_le_one,le_rfl⟩) i g
    exact (by simpa using h : |v i g| ≤ Optimization.valueL1Bound v).trans (le_max_right _ _)
  let P := fun A : Allocation n m => IntegralFeasible lo hi A ∧ ∃ w, Supported lo hi v (integralFractional A) w
  obtain ⟨A, hP, hef⟩ := exact_deletions_of_arbitrary_tolerance v P (fun e he => by
    obtain ⟨A,w,hA,_,_,hs,hf⟩ := positive_weight_approximation hn lo hi ha v V e (le_max_left _ _) hv he
    exact ⟨A,⟨hA,w,hs⟩,hf⟩)
  exact ⟨A,hP.1,hef,hP.2⟩

/-- A1. Signed real valuations; efficiency tested against all fractional
assignments satisfying the same (possibly loose) integer bounds. -/
theorem commonBounds_exists {n m : ℕ} (hn : 0 < n) (lo hi : ℤ)
    (ha : Admissible n m lo hi) (v : Fin n → Fin m → ℝ) :
    ∃ A, IntegralSolution lo hi v A := by
  obtain ⟨A,hA,hEF,w,hw⟩ := commonBounds_supported_exists hn lo hi ha v
  exact ⟨A,hA,hEF,supported_paretoOptimal hw⟩

/-- The real assertion of AC1, used to select a face for the rational witness. -/
theorem divisible_real_exists {n m : ℕ} (hn : 0 < n) (lo hi : ℚ) (ha : DivisibleAdmissible n m lo hi)
    (v : Fin n → Fin m → ℝ) : ∃ x, SupportedEF lo hi v x := by
  classical
  let X := Fin n → Fin m → ℝ
  let V := max 1 (Optimization.valueL1Bound v)
  have hV : 0 ≤ V := zero_le_one.trans (le_max_left _ _)
  have hv (i : Fin n) (g : Fin m) : |v i g| ≤ V := by
    have h := Optimization.weighted_value_abs_le_valueL1Bound v (fun _ => 1)
      (fun _ => ⟨zero_le_one,le_rfl⟩) i g
    exact (by simpa using h : |v i g| ≤ Optimization.valueL1Bound v).trans (le_max_right _ _)
  let S : Set X := {x | FractionalFeasible lo hi x ∧ ∃ w, Supported lo hi v x w}
  let K : Set (ℝ × X) := (Set.Icc 0 1 ×ˢ S) ∩ {q | ∀ i j : Fin n,
    (∑ g, q.2 j g*v i g) ≤ fractionalValue v q.2 i+q.1}
  have hclosed : IsClosed {q : ℝ × X | ∀ i j : Fin n,
      (∑ g, q.2 j g*v i g) ≤ fractionalValue v q.2 i+q.1} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter; intro i; apply isClosed_iInter; intro j
    apply isClosed_le
    · fun_prop
    · unfold fractionalValue
      fun_prop
  have hK : IsCompact K := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (compact_supported lo hi v)).inter_right hclosed
  obtain ⟨_,⟨t,x⟩,hm,ht⟩ := Optimization.exists_zero_in_finite_compact_family
    (fun _ : Unit => K) (fun _ => hK) (fun _ q => q.1) (fun _ => continuous_fst) (fun _ _ h => h.1.1.1) (by
      intro e he
      let t := min e 1
      have ht : 0 < t := lt_min he zero_lt_one
      obtain ⟨k,hk⟩ := exists_nat_gt (2*V/t)
      obtain ⟨r,L,H,hr,hkr,heL,heH,had⟩ := exists_copy_quotas hn lo hi ha k
      obtain ⟨A,hA,hEF,w,hw⟩ := commonBounds_supported_exists hn L H had (copyTable r v)
      have hf := (integralFractional_feasible_iff _ _ _).2 hA
      rw [heL,heH] at hf hw
      let a := copyMean (integralFractional A)
      have hr' : (0:ℝ) < r := by exact_mod_cast hr
      have hmr : 2*V/r ≤ t := by
        apply (div_le_iff₀ hr').2
        have hk' : (2*V)/t < (r:ℝ) := hk.trans (by exact_mod_cast hkr)
        linarith only [(div_lt_iff₀ ht).1 hk']
      refine ⟨(),(t,a),⟨⟨⟨ht.le,min_le_right _ _⟩,copy_mean_feasible hr lo hi _ hf,w,
        copy_mean_supported hr lo hi v _ w hw⟩,fun i j => ?_⟩,min_le_left _ _⟩
      exact (copy_mean_envy hr v V hV hv A hEF i j).trans (by linarith only [hmr]))
  change t = 0 at ht
  subst t
  exact ⟨x,hm.1.2.1,fun i j => by simpa using hm.2 i j,hm.1.2.2⟩

/-- AC1. Arbitrary real values and rational mass bounds. For rational values
one uniform polynomial in the total encoded input length bounds the entire
rational allocation; the weights only witness welfare optimality over reals. -/
theorem divisible_supported_exists :
    (∀ {n m : ℕ}, 0 < n → ∀ lo hi : ℚ, DivisibleAdmissible n m lo hi →
      ∀ v : Fin n → Fin m → ℝ, ∃ x, SupportedEF lo hi v x) ∧
    (∃ P : Polynomial ℕ, ∀ I : FractionalInput,
      ∃ x : Fin I.n → Fin I.m → ℚ,
        SupportedEF I.lo I.hi (toReal I.values) (toReal x) ∧
        (fractionalOutput x).length ≤ P.eval I.word.length) := by
  constructor
  · intro n m hn lo hi ha v
    exact divisible_real_exists hn lo hi ha v
  · refine ⟨fractionalWitnessPolynomial,?_⟩
    intro I
    obtain ⟨x,hx⟩ := divisible_real_exists I.positive I.lo I.hi I.admissible (toReal I.values)
    exact rational_on_supported_face I x hx

end FairDivision.FE.MixedManna.Interval
