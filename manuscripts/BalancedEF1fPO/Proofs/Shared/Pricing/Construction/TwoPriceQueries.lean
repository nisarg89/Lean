import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.ShortPrices
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedQuery
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.PriceClassify
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ClassifierPrecision

/-! Two fully specified rational LP queries compute the original interval regularized prices. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.TwoPriceQueries
open Optimization Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax109476Proofs.RamUniformSolver Lax109476Proofs.RationalArithmeticBounds

set_option maxHeartbeats 1300000 in
theorem at_height {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho V lam : ℚ) (w : Fin n → ℚ)
    (H T : ℕ) (hTH : H≤T)
    (hT : 2*((PriceMaskBits.denCap (PriceKKTData.bitCap n m H))^2*(4*H^6))≤T) (hn : n ≤ H) (hm : m ≤ H) (hlo : Height lo H) (hhi : Height hi H)
    (hv : ∀ i g, Height (v i g) H) (hr : Height rho H) (hM : Height (4*V+1) H) (hl : Height lam H)
    (hw : ∀ i, Height (w i) H) (hV : 0 ≤ V) (hl0 : 0 < lam) (hle : lo ≤ hi)
    (hwv : ∀ i g, |spernerRationalWeight n rho w i*v i g| ≤ V) :
    let M := 4*V+1
    let C := 4*H^6
    let D := PriceMaskBits.denCap (PriceKKTData.bitCap n m H)
    let k := FoldedPricePrecision.depth n m T
    let weight := spernerRationalWeight n rho w
    let P := FoldedObjective.program k v weight lo hi M lam
    ∃ a : FoldedPriceProgram.Vector n m k, ∃ d : Fin (FoldedPriceProgram.constraints n m k) → ℚ,
      solve (encodeProgram P)=encodeCertificate (.optimal a d) ∧
      let mask := spernerQPPaddedDetectedMask v rho M w (FoldedPriceProgram.unpack M a).original D C
      let Q := PriceKKTData.program v lo hi rho M lam w mask
      ∃ x : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ, ∃ u : Fin (spernerQPPaddedKKTRowCount n m) → ℚ,
        solve (encodeProgram Q)=encodeCertificate (.optimal x u) ∧
        let z := spernerQPRealVectorDual (PriceMaskSound.vector (PriceMaskLP.read x))
        z ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M ∧
        ∀ y ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M,
          regularized lo hi lam z ≤ regularized lo hi lam y := by
  classical
  let M := 4*V+1
  let C := 4*H^6
  let D := PriceMaskBits.denCap (PriceKKTData.bitCap n m H)
  let k := FoldedPricePrecision.depth n m T
  let weight := spernerRationalWeight n rho w
  let e := spernerQPActiveResolutionEta D C
  let a0 := spernerQPSelectedActiveResolutionEta n m T
  have hH : 1 ≤ H := by have := rho.den_pos; have := hr.2; omega
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
  have hC : 1 ≤ C := by dsimp [C]; have := Nat.one_le_pow 6 H hH; omega
  have hMp : 0<M := by dsimp [M]; linarith
  have hMV : M ≤ (T:ℚ) := ((le_abs_self M).trans (spernerQP_abs_le_height _ H hM)).trans (by exact_mod_cast hTH)
  have hvr (i g) : |PriceKKT.selectedWeight rho w i*Interval.toReal v i g| ≤ (V:ℝ) := by
    change |(spernerRationalWeight n rho w i : ℝ)*(v i g : ℝ)| ≤ (V : ℝ)
    exact_mod_cast hwv i g
  obtain ⟨Z,_,hzall⟩ := continuous_regularized_prices (Θ:=Unit) (lo:ℝ) hi (by exact_mod_cast hle)
    (Interval.toReal v) (fun _ => PriceKKT.selectedWeight rho w) (fun _ => continuous_const)
    V (by exact_mod_cast hV) (fun _ i g => hvr i g) lam (by exact_mod_cast hl0)
  let z := Z ()
  have ⟨hz,_,opt⟩ := hzall ()
  have rad : (M:ℝ)=dualBoxRadiusAt V := by simp [M,dualBoxRadiusAt]
  rw [←rad] at hz opt
  obtain ⟨y,hy,hyf,hyc,hyd⟩ := ShortPrices.representative v lo hi rho M lam w H hH hn hm hlo hhi hv hr hM hl hw hMp.le hl0 hle z hz opt
  obtain ⟨a,d,hfirst,hxf,hgap⟩ := FoldedQuery.first_call v weight lo hi (hH.trans hTH) hV hMV hl0 hwv
  let x := (FoldedPriceProgram.unpack M a).original
  have hyt := (spernerQPMatrixFeasible_iff _ _ _ _ _).1 hyf
  have hyt' : spernerQPPositivePart y=y := by
    cases y with
    | mk xi price aux => simp [spernerQPPositivePart] at hyc ⊢; funext i; exact (hyc i).symm
  have hc := FoldedObjective.canonical_improves lo hi lam hle hxf
  have raw : FoldedObjective.exactValue lo hi lam (spernerQPPositivePart x)-FoldedObjective.exactValue lo hi lam (spernerQPPositivePart y) < lam*a0^2 := by
    rw [hyt']
    exact lt_of_le_of_lt (sub_le_sub_right hc _) (hgap y hyt)
  have rg : regularized lo hi lam (ShortPrices.realPrice x)-regularized lo hi lam (ShortPrices.realPrice y) < (lam:ℝ)*(a0:ℝ)^2 := by
    have h := (Rat.cast_lt (K:=ℝ)).2 raw
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,FoldedObjective.canonical_value,ShortPrices.realPrice] using h
  have hde := spernerQPActiveResolutionEta_spec D C hD hC
  have hT0 := spernerQPActiveResolutionEta_spec (spernerQPKKTSelectedFullCoordinateDenCap n m T) (4*T^6)
    (Nat.one_le_pow _ _ (by decide)) (by have := Nat.one_le_pow 6 T (hH.trans hTH); omega)
  have ha0 : (0:ℝ) ≤ a0 := by exact_mod_cast hT0.1.le
  have tf : ClassifierPrecision.height (T-2*(D^2*C)) D C=T := by
    unfold ClassifierPrecision.height
    change 2*(D^2*C)≤T at hT
    omega
  have tol := ClassifierPrecision.tolerance n m (T-2*(D^2*C)) D C hD hC
  rw [tf] at tol
  have haer : 2*(a0:ℝ) ≤ (e:ℝ) := by exact_mod_cast tol
  have hsquare := sq_le_sq₀ (mul_nonneg (by norm_num) ha0) (show (0:ℝ)≤e by exact_mod_cast hde.1.le) |>.2 haer
  have hcost : (lam:ℝ)*(a0:ℝ)^2 ≤ (lam:ℝ)*(e:ℝ)^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsquare (show (0:ℝ)≤lam by exact_mod_cast hl0.le),mul_nonneg (show (0:ℝ)≤lam by exact_mod_cast hl0.le) (sq_nonneg (a0:ℝ))]
  have hxB := spernerRationalQPFeasible_realDual v weight M x hxf
  rw [hy] at rg
  have near := PriceClassify.close (Interval.toReal v) (PriceKKT.selectedWeight rho w) lo hi lam M e
    (by exact_mod_cast hle) (by exact_mod_cast hl0) (by exact_mod_cast hde.1.le) z (ShortPrices.realPrice x) hz hxB opt (rg.le.trans hcost)
  rw [←hy] at near
  have hcx (i) : |x.xi i-y.xi i| ≤ e := by
    have h : |(x.xi i:ℝ)-(y.xi i:ℝ)| ≤ (e:ℝ) := near.1 i
    exact_mod_cast h
  have hcp (g) : |x.price g-y.price g| ≤ e := by
    have h : |(x.price g:ℝ)-(y.price g:ℝ)| ≤ (e:ℝ) := near.2 g
    exact_mod_cast h
  have rhs (r) := spernerQPRhs_den_le_concrete_height v rho M lam w H hn hm hv hr hM hl hw r
  let mask := spernerQPPaddedDetectedMask v rho M w x D C
  have eq : mask=PriceMaskLP.tightMask v rho M w z := by
    funext r
    apply Bool.eq_iff_iff.mpr
    rw [←hy,ShortPrices.mask_eq v rho M w y hyc r]
    exact PriceClassify.detected v rho M w x y D C e hD hC hde.1.le hde.2 hyf hyc hyd rhs hcx hcp r
  have fq := PriceMaskLP.feasible v lo hi rho M lam w hMp.le hl0.le hle z hz opt
  rw [←eq] at fq
  obtain ⟨u,du,hsecond,hweak⟩ := PriceMaskLP.solve_mask v lo hi rho M lam w mask fq
  exact ⟨a,d,hfirst,u,du,hsecond,PriceMaskSound.optimal v lo hi rho M lam w mask (PriceMaskLP.read u) hMp.le hl0.le hle hweak⟩

set_option maxHeartbeats 1300000 in
theorem correct {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho V lam : ℚ) (w : Fin n → ℚ)
    (H : ℕ) (hn : n ≤ H) (hm : m ≤ H) (hlo : Height lo H) (hhi : Height hi H)
    (hv : ∀ i g, Height (v i g) H) (hr : Height rho H) (hM : Height (4*V+1) H) (hl : Height lam H)
    (hw : ∀ i, Height (w i) H) (hV : 0 ≤ V) (hl0 : 0 < lam) (hle : lo ≤ hi)
    (hwv : ∀ i g, |spernerRationalWeight n rho w i*v i g| ≤ V) :
    let M := 4*V+1
    let C := 4*H^6
    let D := PriceMaskBits.denCap (PriceKKTData.bitCap n m H)
    let T := ClassifierPrecision.height H D C
    let k := FoldedPricePrecision.depth n m T
    let weight := spernerRationalWeight n rho w
    let P := FoldedObjective.program k v weight lo hi M lam
    ∃ a : FoldedPriceProgram.Vector n m k, ∃ d : Fin (FoldedPriceProgram.constraints n m k) → ℚ,
      solve (encodeProgram P)=encodeCertificate (.optimal a d) ∧
      let mask := spernerQPPaddedDetectedMask v rho M w (FoldedPriceProgram.unpack M a).original D C
      let Q := PriceKKTData.program v lo hi rho M lam w mask
      ∃ x : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ, ∃ u : Fin (spernerQPPaddedKKTRowCount n m) → ℚ,
        solve (encodeProgram Q)=encodeCertificate (.optimal x u) ∧
        let z := spernerQPRealVectorDual (PriceMaskSound.vector (PriceMaskLP.read x))
        z ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M ∧
        ∀ y ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M,
          regularized lo hi lam z ≤ regularized lo hi lam y := by
  let D := PriceMaskBits.denCap (PriceKKTData.bitCap n m H)
  let C := 4*H^6
  let T := ClassifierPrecision.height H D C
  exact at_height v lo hi rho V lam w H T (by dsimp [T,ClassifierPrecision.height]; omega)
    (by dsimp [T,ClassifierPrecision.height,D,C]; omega) hn hm hlo hhi hv hr hM hl hw hV hl0 hle hwv

end FairDivision.FE.MixedManna.Interval.TwoPriceQueries
