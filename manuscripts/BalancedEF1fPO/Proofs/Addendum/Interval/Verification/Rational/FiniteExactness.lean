import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteWitness

/-! Converting inverse-polynomially encoded welfare and envy precision to exact interval solutions. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval

theorem exact_deletions_integer {n m : ℕ} (v : Fin n → Fin m → ℤ) (A : Allocation n m) (e : ℝ)
    (he : e < 1) (h : ApproxDeletions (fun i g => (v i g : ℝ)) A e) :
    IsEF11 (additiveAsBundleValue (fun i g => (v i g : ℝ))) A := by
  intro i j
  obtain ⟨C,G,hC,hG,hv⟩ := h i j
  refine ⟨C,G,hC,hG,?_⟩
  let a := ∑ g ∈ bundle A j \ G, v i g
  let b := ∑ g ∈ bundle A i \ C, v i g
  have castv (S : Finset (Fin m)) :
      additiveValue (fun i g => (v i g : ℝ)) i S = ((∑ g ∈ S, v i g : ℤ):ℝ) := by
    simp [additiveValue]
  rw [castv,castv] at hv
  change (a:ℝ) ≤ (b:ℝ) + e at hv
  have hreal : (a:ℝ) < (b:ℝ)+1 := by linarith
  have hint : a < b+1 := by exact_mod_cast hreal
  change additiveValue _ _ _ ≤ additiveValue _ _ _
  rw [castv,castv]
  exact_mod_cast (show a ≤ b by omega)

theorem exact_pareto_integer {n m : ℕ} (hn : 0 < n) (lo hi : ℤ) (ha : Admissible n m lo hi)
    (v : Fin n → Fin m → ℤ) (V : ℕ) (hv : ∀ i g, (v i g).natAbs ≤ V)
    (A : Allocation n m) (hA : IntegralFeasible lo hi A) (w : Fin n → ℝ) (rho loss : ℝ)
    (hr : 0 < rho) (hw : ∀ i, rho ≤ w i)
    (hg : loss < rho / ((Nat.factorial (n+1)*(m*V+1)^(n+1) : ℕ):ℝ))
    (hl : WelfareLossAtMost lo hi (fun i g => (v i g : ℝ)) w A loss) :
    ParetoOptimal lo hi (fun i g => (v i g : ℝ)) (integralFractional A) := by
  by_contra hbad
  let u := fun i g => (v i g : ℝ)
  let D := ((Nat.factorial (n+1)*(m*V+1)^(n+1):ℕ):ℝ)
  obtain ⟨x,hx,hd,hgain⟩ := positive_pareto_gain hn lo hi ha v V hv A hA hbad
  let d := fun i => fractionalValue u x i - fractionalValue u (integralFractional A) i
  change 1 / D ≤ ∑ i, d i at hgain
  have lower : rho / D ≤ ∑ i, w i * d i := calc
    rho/D = rho*(1/D) := by ring
    _ ≤ rho * ∑ i, d i := mul_le_mul_of_nonneg_left hgain hr.le
    _ = ∑ i, rho * d i := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (sub_nonneg.mpr (hd i))
  have upper := hl x hx
  change ∑ i, w i * fractionalValue u x i ≤ (∑ i, w i * fractionalValue u (integralFractional A) i) + loss at upper
  simp only [d,mul_sub,Finset.sum_sub_distrib] at lower
  change loss < rho/D at hg
  linarith

end FairDivision.FE.MixedManna.Interval
