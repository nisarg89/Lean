import EF1FPO.StronglyPolynomial.GridOperandWidth
import EF1FPO.StronglyPolynomial.TrialReplayBounds

/-! One scalar envelope for the entire powered-grid native solve. It bounds the
controller's logarithmic scalars and the original input factors and products. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridCapacity
open OAI.Optimization.LinearProgramming RAM Polynomial
open V5NativeShortQuery (capM)
open GridOperandWidth (leafHeight leafWidth)
open V5ReplayPairRAM.TrialReplay (pairWidth)

noncomputable def scalar : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  let h := x*((6*x+1)*(x+1)+2)
  let v := 3+2*h
  let r := 3*x+1
  6*x+7 + V5EllipsoidNativeSearch.widthPolynomial + C (2^32)*x^7 +
    (3+2*(5+x+r*r+r*(r+2*(x+1)+1)+(x+1))) +
    v + (3+2*(v+(v*(x+1)+x)*(x+2))) + (3+2*v*x) +
    (3+2*(h*(x+1)*(x+3))) + (3+2*((x+1)*x)) + (3+2*h*x) + (3+2*x)

structure Width (D n m X L Y W : ℕ) : Prop where
  controller : 6*X+7 ≤ W
  search : V5EllipsoidNativeSearch.widthPolynomial.eval Y ≤ W
  short : V5ShortTrialEnvelope.budget X ≤ W
  launch : V5NativeSearchSetup.quotaWidth D (capM n) ≤ W
  leaves : leafWidth n L ≤ W
  cut : V5CutoffRAM.width (leafWidth n L) m (n+1) ≤ W
  read : V5ExactPathProductsRAM.width (leafWidth n L) n ≤ W
  bids : V5PoweredBidsRAM.bits n (leafHeight n L*(n+1)) ≤ W
  pair : ∀ k, V5ShortScaleRAM.height D k ≤ Y → pairWidth n D k (leafHeight n L) ≤ W

theorem width (D n m X L Y W : ℕ) (dim : D≤Y) (normal : capM n≤Y) (goods : m≤Y) (work : X≤Y) (input : L≤Y)
    (wide : scalar.eval Y≤W) : Width D n m X L Y W := by
  let H := leafHeight Y Y
  let V := leafWidth Y Y
  let R := 3*Y+1
  have evaluated : 6*Y+7 + V5EllipsoidNativeSearch.widthPolynomial.eval Y + 2^32*Y^7 +
      (3+2*(5+Y+R*R+R*(R+2*(Y+1)+1)+(Y+1))) +
      V + (3+2*(V+(V*(Y+1)+Y)*(Y+2))) + (3+2*V*Y) +
      (3+2*(H*(Y+1)*(Y+3))) + (3+2*((Y+1)*Y)) + (3+2*H*Y) + (3+2*Y) ≤ W := by
    simpa only [scalar,H,V,R,leafHeight,leafWidth,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_ofNat,
      Polynomial.eval_one] using wide
  have hn : n≤Y := by unfold capM at normal; omega
  have hH : leafHeight n L ≤ H := by unfold H leafHeight; gcongr
  have hV : leafWidth n L ≤ V := by unfold V leafWidth; gcongr
  have hp : V5ShortTrialEnvelope.budget X ≤ 2^32*Y^7 := by unfold V5ShortTrialEnvelope.budget; gcongr
  have launch : V5NativeSearchSetup.quotaWidth D (capM n) ≤
      3+2*(5+Y+R*R+R*(R+2*(Y+1)+1)+(Y+1)) := by
    unfold V5NativeSearchSetup.quotaWidth V5NativeSearchSetup.expCap V5EllipsoidSqrtBounds.budgetExponent R
    dsimp only
    gcongr
  have cut : V5CutoffRAM.width (leafWidth n L) m (n+1) ≤ 3+2*(V+(V*(Y+1)+Y)*(Y+2)) := by
    unfold V5CutoffRAM.width
    have reg : n+1+1 ≤ Y+2 := by omega
    gcongr
  have read : V5ExactPathProductsRAM.width (leafWidth n L) n ≤ 3+2*V*Y := by
    unfold V5ExactPathProductsRAM.width
    calc
      _ ≤ 3+2*(V*Y) := by gcongr
      _ = _ := by ring
  have bids : V5PoweredBidsRAM.bits n (leafHeight n L*(n+1)) ≤ 3+2*(H*(Y+1)*(Y+3)) := by
    unfold V5PoweredBidsRAM.bits
    gcongr
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro k size
  unfold pairWidth
  apply max_le
  · have head : 3+2*((V5ShortScaleRAM.height D k+1)*(capM n)) ≤ 3+2*((Y+1)*Y) := by gcongr
    omega
  · apply max_le
    · have tail : 3+2*(leafHeight n L*(capM n)) ≤ 3+2*H*Y := by
        calc
          _ ≤ 3+2*(H*Y) := by gcongr
          _ = _ := by ring
      omega
    · omega
end EF1FPO.StronglyPolynomial.GridCapacity
