import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.PriceMaskSound
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.PriceMaskBits

/-! Rational prices on the original selected point at a mask-independent denominator bound. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ShortPrices
open Optimization Lax109476Proofs.RationalArithmeticBounds

noncomputable def realPrice {n m : ℕ} (y : SpernerRationalQPPoint n m) : DualPoint n m :=
  ((fun i => (y.xi i:ℝ)),(fun g => (y.price g:ℝ)))

theorem representative {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (H : ℕ) (hH : 1 ≤ H) (hn : n ≤ H) (hm : m ≤ H) (hlo : Height lo H) (hhi : Height hi H)
    (hv : ∀ i g, Height (v i g) H) (hr : Height rho H) (hM : Height M H) (hl : Height lam H)
    (hw : ∀ i, Height (w i) H) (hM0 : 0 ≤ M) (hl0 : 0 < lam) (hle : lo ≤ hi)
    (z : DualPoint n m) (hz : z ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M)
    (opt : ∀ y ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M,
      regularized lo hi lam z ≤ regularized lo hi lam y) :
    let D := PriceMaskBits.denCap (PriceKKTData.bitCap n m H)
    ∃ y : SpernerRationalQPPoint n m, realPrice y=z ∧ SpernerQPMatrixFeasible v rho M w y ∧
      (∀ i,y.positiveXi i=max (y.xi i) 0) ∧ (∀ j,(spernerQPVarValue y j).den ≤ D) := by
  let mask := PriceMaskLP.tightMask v rho M w z
  let P := PriceKKTData.program v lo hi rho M lam w mask
  let D := PriceMaskBits.denCap (PriceKKTData.bitCap n m H)
  have shape := PriceKKTData.encoded_size v lo hi rho M lam w H hH hn hm hlo hhi hv hr hM hl hw mask
  have hf := PriceMaskLP.feasible v lo hi rho M lam w hM0 hl0.le hle z hz opt
  obtain ⟨x,hx,hden⟩ := PriceMaskBits.short_solution P _ shape hf
  let p := PriceMaskLP.read x
  have hweak : PriceMaskLP.weak v lo hi rho M lam w mask p := paddedKKTNonnegativeLP_decode _ _ _ _ _ _ mask x hx
  have ⟨hbox,hop⟩ := PriceMaskSound.optimal v lo hi rho M lam w mask p hM0 hl0.le hle hweak
  let y0 := spernerQPPaddedWeakPoint p
  let y := spernerQPPositivePart y0
  have hp : realPrice y=z := PriceMaskSound.unique _ _ _ (by exact_mod_cast hle) (by exact_mod_cast hl0)
    (Interval.toReal v) (PriceKKT.selectedWeight rho w) _ _ z hbox hz hop opt
  have hraw (j : SpernerQPVar n m) : spernerQPVarValue y0 j = p (.inl j) := by cases j <;> rfl
  have matrix : SpernerQPMatrixFeasible v rho M w y0 := by
    intro r
    rw [spernerQPRowValue_eq_matrix]
    simp only [hraw]
    exact ((paddedKKTWeakSystem_iff _ _ _ _ mask _).1 hweak).1 r
  have hy := spernerQPPositivePart_feasible v (spernerRationalWeight n rho w) M hM0 y0
    ((spernerQPMatrixFeasible_iff _ _ _ _ _).mp matrix)
  have den (j : SpernerQPVar n m) : (p (.inl j)).den ≤ D := hden _ _
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
  refine ⟨y,hp,(spernerQPMatrixFeasible_iff _ _ _ _ _).mpr hy,fun _ => rfl,?_⟩
  intro j
  cases j with
  | xi i => exact den (.xi i)
  | price g => exact den (.price g)
  | positiveXi i =>
    change (max (p (.inl (.xi i))) 0).den ≤ D
    rcases max_choice (p (.inl (.xi i))) 0 with h|h
    · rw [h]; exact den (.xi i)
    · simpa only [h,Rat.den_zero] using hD

theorem mask_eq {n m : ℕ} (v : Fin n → Fin m → ℚ) (rho M : ℚ) (w : Fin n → ℚ)
    (y : SpernerRationalQPPoint n m) (hy : ∀ i,y.positiveXi i=max (y.xi i) 0) (r : SpernerQPRow n m) :
    PriceMaskLP.tightMask v rho M w (realPrice y) r=true ↔ spernerQPRowValue r y=(spernerQPRhs v rho M r).eval w := by
  have ev (j : SpernerQPVar n m) : spernerQPRealCandidate (realPrice y) j=(spernerQPVarValue y j:ℝ) := by
    cases j with
    | xi i => rfl
    | price g => rfl
    | positiveXi i => simp [spernerQPRealCandidate,realPrice,spernerQPVarValue,hy i]
  simp only [PriceMaskLP.tightMask,decide_eq_true_eq,ev]
  rw [spernerQPRowValue_eq_matrix]
  exact_mod_cast (Iff.rfl : (∑ j,spernerQPRowCoefficient r j*spernerQPVarValue y j)=(spernerQPRhs v rho M r).eval w ↔ _)

end FairDivision.FE.MixedManna.Interval.ShortPrices
