import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.KroneckerPerturbationBits

/-! A binary precision depending only on a common size bound, suitable for a physical single-pass perturbation writer. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.CoarseDyadicPerturbation
open KroneckerPerturbation
def precision (s : ℕ) := 20+2*s+4*s*(6+s+s)
theorem data {n m V : ℕ} (hm : 0<m) (original : Fin n→Fin m→ℤ) (bounded : ∀i g,(original i g).natAbs≤V)
    (anchor : Fin n) (σ : ℚ) (hz : 0<σ) (s : ℕ) (hn : n≤s) (hv : V.size≤s) (hp : σ.den.size≤s) :
    let Q:=4^(precision s)
    RealizesGenericComparisonMinorPattern anchor (values original Q) ∧
      ∀i g,0<values original Q i g-(original i g:ℚ) ∧ values original Q i g-(original i g:ℚ)<σ := by
  let Q := 4^precision s
  let q := denominator n V σ
  have hsize : q.size≤precision s := by
    apply (denominator_size n V σ).trans
    unfold baseWidth precision
    have hn' := (Lax109476Proofs.RationalSizeBounds.size_le_self n).trans hn
    gcongr
  have bigger : q≤Q := by
    apply (Nat.lt_size_self q).le.trans
    exact (Nat.pow_le_pow_right (by decide) hsize).trans (Nat.pow_le_pow_left (by decide : 2≤4) _)
  have cap : coefficientCap n V+σ.den<q := Nat.lt_size_self _
  have small := nearby hm original bounded anchor σ hz
  refine ⟨realizes hm original bounded anchor ((Nat.lt_of_le_of_lt (Nat.le_add_right _ _) cap).trans_le bigger),?_⟩
  intro i g
  have qpos : 0<q := by omega
  have Qpos : 0<Q := by omega
  have hr : 0<(q:ℚ) := by exact_mod_cast qpos
  have H : 0<(Q:ℚ) := by exact_mod_cast Qpos
  have hle : (1/(Q:ℚ))≤1/(q:ℚ) := one_div_le_one_div_of_le hr (by exact_mod_cast bigger)
  have prev := (small.2 i g).2
  simp only [values,add_sub_cancel_left] at prev ⊢
  exact ⟨by change 0 < (1/(Q:ℚ))^_; positivity,(pow_le_pow_left₀ (by positivity) hle _).trans_lt prev⟩

theorem value {n m : ℕ} (v : Fin n→Fin m→ℤ) (s : ℕ) (i : Fin n) (g : Fin m) :
    values v (4^(precision s)) i g=(v i g:ℚ)+(1/4:ℚ)^(precision s*Optimization.RowKroneckerCode.exponent i g) := by
  simp only [values,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,←pow_mul]

end FairDivision.FE.MixedManna.CoarseDyadicPerturbation
