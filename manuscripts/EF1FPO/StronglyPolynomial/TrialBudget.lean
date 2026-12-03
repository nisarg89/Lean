import EF1FPO.StronglyPolynomial.AmbientEndpointPass
import EF1FPO.StronglyPolynomial.RuntimeWorkspace
import EF1FPO.StronglyPolynomial.TightPathsRAM

/-! One dimension-only envelope for all native integer contraction trials and
their fixed block clocks in either solver. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace EF1FPO.StronglyPolynomial.SolverResidence

open V5NativeShortQuery (budget capM)

structure TrialBudget (D n X A d W : ℕ) : Prop where
  agents : n ≤ X
  dimension : D ≤ X
  controls : 3+2*n ≤ W
  round : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n),
    let e := V5ShortScaleRAM.gridAt D k
    k ≤ X ∧ e ≤ X ∧ V5ShortScaleRAM.bias n D k e ≤ X ∧ V5ShortScaleRAM.outputPrec D k e ≤ X ∧
    budget A d n D k ≤ X ∧ V5NativeShortPoint.integerWidth D k e n (budget A d n D k) ≤ W

end EF1FPO.StronglyPolynomial.SolverResidence

namespace EF1FPO.StronglyPolynomial.TrialBudget

noncomputable section

open OAI.Optimization.LinearProgramming RAM OracleSpec
open Polynomial
open RuntimeWorkspace (dimension levelCount)
open V5NativeShortQuery (capM budget)
open V5EllipsoidNativeSearch (horizon horizonPolynomial limit gridPolynomial statePolynomial)

def dimensions : Polynomial ℕ :=
  let z := X+1
  z*(4*z*z+4*z+1)+z*z*z+2*z+4

def rounds : Polynomial ℕ := horizonPolynomial.comp dimensions
def grid : Polynomial ℕ := gridPolynomial.comp dimensions
def states : Polynomial ℕ := statePolynomial.comp dimensions
def precision : Polynomial ℕ := grid + states + dimensions + 4
def packets (A d : ℕ) : Polynomial ℕ := C A*(dimensions+2*precision+1)^d

def envelope (A d : ℕ) : Polynomial ℕ :=
  dimensions+rounds+grid+states+precision+packets A d

protected theorem monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial n a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    gcongr

local macro "eval_nat_poly" : tactic =>
  `(tactic| simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_comp])

theorem dimensions_le (g : Bool) (n m : ℕ) :
    dimension g n m ≤ dimensions.eval (n+m) ∧ n ≤ dimensions.eval (n+m) ∧ capM n ≤ dimensions.eval (n+m) := by
  let z := n+m+1
  have hn : n ≤ z := by dsimp [z]; omega
  have hm : m ≤ z := by dsimp [z]; omega
  have hc : levelCount g n ≤ 4*z*z+4*z+1 := by
    cases g
    · simp [levelCount]
    · simp only [levelCount,ite_true]
      gcongr
  have a := Nat.mul_le_mul hn hc
  have b := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hm
  unfold dimensions dimension capM
  eval_nat_poly
  change 2+n*levelCount g n+n*n*m ≤ z*(4*z*z+4*z+1)+z*z*z+2*z+4 ∧
    n ≤ z*(4*z*z+4*z+1)+z*z*z+2*z+4 ∧
    2*n+2 ≤ z*(4*z*z+4*z+1)+z*z*z+2*z+4
  omega

private theorem limit_le (D M N : ℕ) (hD : D ≤ N) (hM : M ≤ N) :
    limit D M ≤ horizonPolynomial.eval N := by
  unfold limit V5EllipsoidSqrtBounds.stepLimit V5EllipsoidSqrtBounds.budgetExponent horizonPolynomial
  dsimp only
  eval_nat_poly
  gcongr

structure Bound (D n X A d : ℕ) : Prop where
  dim : D ≤ X
  agents : n ≤ X
  normal : capM n ≤ X
  count : horizon D (capM n) ≤ X
  round : ∀ j < horizon D (capM n),
    let e := V5ShortScaleRAM.gridAt D j
    j ≤ X ∧ e ≤ X ∧ V5ShortScaleRAM.height D j ≤ X ∧ V5ShortScaleRAM.capExp D j e ≤ X ∧
      V5ShortScaleRAM.bias n D j e ≤ X ∧ V5ShortScaleRAM.outputPrec D j e ≤ X ∧ budget A d n D j ≤ X

theorem bound (g : Bool) (n m A d X : ℕ) (hx : (envelope A d).eval (n+m) ≤ X) :
    Bound (dimension g n m) n X A d := by
  let D := dimension g n m
  let M := capM n
  let w := n+m
  let N := dimensions.eval w
  let h := rounds.eval w
  let e := grid.eval w
  let s := states.eval w
  let p := precision.eval w
  let b := (packets A d).eval w
  have hx' : N+h+e+s+p+b ≤ X := by simpa only [envelope,Polynomial.eval_add] using hx
  obtain ⟨hd,hn,hm⟩ := dimensions_le g n m
  change D ≤ N at hd
  change n ≤ N at hn
  change M ≤ N at hm
  have Hlim : horizon D M ≤ limit D M := V5ShortTrialEnvelope.sign_horizon D M
  have lim : limit D M ≤ h := by simpa [h,rounds,N] using limit_le D M N hd hm
  have HG : e = 2*h+3*N+9 := by unfold e grid gridPolynomial h rounds N; eval_nat_poly
  have HS : s = 60+6*h+14*N := by unfold s states statePolynomial h rounds N; eval_nat_poly
  have HP : p=e+s+N+4 := by simp only [p,precision,Polynomial.eval_add,Polynomial.eval_ofNat,e,s,N]
  have HB : b=A*(N+2*p+1)^d := by unfold b packets p N; eval_nat_poly
  have nx : N ≤ X := by omega
  have hxH : h ≤ X := by omega
  have ex : e ≤ X := by omega
  have sx : s ≤ X := by omega
  have esx : e+s ≤ X := by omega
  have px : p ≤ X := by omega
  have bx : b ≤ X := by omega
  refine ⟨hd.trans nx,hn.trans nx,hm.trans nx,Hlim.trans (lim.trans hxH),?_⟩
  intro j hj
  let pow := V5ShortScaleRAM.gridAt D j
  let H := V5ShortScaleRAM.height D j
  let E := V5ShortScaleRAM.capExp D j pow
  let C := V5ShortScaleRAM.scale D j pow
  change j < horizon D M at hj
  have hj' : j ≤ h := hj.le.trans (Hlim.trans lim)
  have pows : V5ShortScaleRAM.gridAt D j ≤ e := by
    cases j with
    | zero => simp [V5ShortScaleRAM.gridAt]
    | succ j =>
      change (2*j+2)+(2*D+4)+D+3 ≤ e
      omega
  have heights : V5ShortScaleRAM.height D j ≤ s := by
    change 60+6*j+14*D ≤ s
    omega
  have exps : E ≤ e+s := by
    change V5ShortScaleRAM.gridAt D j+V5ShortScaleRAM.height D j ≤ _
    exact Nat.add_le_add pows heights
  have expPrec : E+3 ≤ p := by omega
  have bs : V5TrialDriver.biasBits n C ≤ p :=
    (V5ShortTrialEnvelope.bias_le (C:=C) (L:=E) (le_refl _)).trans (by omega)
  have ks : V5TrialDriver.outputBits C ≤ p := by
    have eq := (V5ShortScaleRAM.exact_precisions (n:=1) (D:=D) (j:=j) (p:=pow) (by decide)).2
    change E+3 = V5TrialDriver.outputBits C at eq
    rw [← eq]
    exact expPrec
  have l : budget A d n D j ≤ b := by
    rw [HB]
    change A*(n+V5TrialDriver.biasBits n C+V5TrialDriver.outputBits C+1)^d ≤ _
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  have bias : V5ShortScaleRAM.bias n D j pow ≤ p := by
    change E+4+Nat.clog 2 n ≤ p
    have nlog : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega
  exact ⟨hj'.trans hxH,pows.trans ex,heights.trans sx,exps.trans esx,bias.trans px,expPrec.trans px,l.trans bx⟩

theorem exists_ambient (A d : ℕ) : ∃ C e, ∀ g (x n m : ℕ), n+m ≤ 2*(x+1) →
    Bound (dimension g n m) n (RAM.polyBound C e x) A d := by
  obtain ⟨C,e,h⟩ := EndpointPass.Ambient.polynomial_twice (envelope A d)
  exact ⟨C,e,fun g x n m hm => bound g n m A d _ ((TrialBudget.monotone _ hm).trans (h x))⟩

theorem integer_width (D n X A d k W : ℕ) (h : Bound D n X A d)
    (hk : k < horizon D (capM n)) (wide : 6*X+7 ≤ W) :
    V5NativeShortPoint.integerWidth D k (V5ShortScaleRAM.gridAt D k) n (budget A d n D k) ≤ W := by
  obtain ⟨_,_,_,hexp,_,_,hB⟩ := h.round k hk
  have hm := max_le hexp h.agents
  unfold V5NativeShortPoint.integerWidth V5ShortScaleRAM.width V5TrialOutputRAM.width
  exact max_le (by omega) (by omega)

theorem actual (g : Bool) (n m X A d W : ℕ) (h : Bound (dimension g n m) n X A d)
    (wide : 6*X+7 ≤ W) : SolverResidence.TrialBudget (dimension g n m) n X A d W := by
  have hn : n ≤ X := h.agents
  refine ⟨hn,h.dim,by omega,?_⟩
  intro k hk
  obtain ⟨steps,exp,_,_,b,p,packet⟩ := h.round k hk
  exact ⟨steps,exp,b,p,packet,integer_width (dimension g n m) n X A d k W h hk wide⟩

theorem reader_width (D n X A d k : ℕ) (h : Bound D n X A d)
    (hk : k < horizon D (capM n)) :
    V5TightPathsRAM.width (n+V5ShortScaleRAM.gridAt D k+V5ShortScaleRAM.height D k) ≤ 6*X+5 := by
  obtain ⟨_,pow,short,_,_,_,_⟩ := h.round k hk
  have hn := h.agents
  unfold V5TightPathsRAM.width
  omega

def pointClock (p : BitProgram) (row : Polynomial ℕ) : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  let dispatcher := row + (5+(7*(x+1)+25)+(4*x+15))
  let cold := (9*(3*x)+31) +
    (C (p.stackCount+3) + ((18*(3*x+3)+10) +
      (((C (2*p.states+64)+(dispatcher+4))*x+2)+(13*x+7))))
  54*x+32 + (cold + (16*x+4*x+33+x*(7*(x+2)+16)))

theorem integer_clock (p : BitProgram) (row : Polynomial ℕ) (factor D n X A d k : ℕ)
    (h : Bound D n X A d) (hnPos : 0 < n) (hk : k < horizon D (capM n)) (hr : factor ≤ row.eval X) :
    V5NativeShortPoint.integerClock p factor D k (V5ShortScaleRAM.gridAt D k) n (budget A d n D k) ≤ (pointClock p row).eval X := by
  let j := V5ShortScaleRAM.gridAt D k
  let E := V5ShortScaleRAM.capExp D k j
  let B := budget A d n D k
  obtain ⟨hiter,hgrid,_,hexp,_,_,hB⟩ := h.round k hk
  have hd := h.dim
  have hn := h.agents
  have hgrid' : j ≤ X := hgrid
  have hexp' : E ≤ X := hexp
  have hB' : B ≤ X := hB
  have hlog : Nat.clog 2 n ≤ X := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hn
  have short : V5ShortScaleRAM.cost D k j n ≤ 54*X+32 := by
    change 25*D+9*k+8*j+4*E+4*n+4*Nat.clog 2 n+32≤_
    omega
  have out : V5TrialOutputRAM.clock n B E ≤ 16*X+4*X+33+X*(7*(X+2)+16) := by
    unfold V5TrialOutputRAM.clock
    gcongr
  have tB : V5TrialDriver.biasBits n (2^E) ≤ X :=
    (V5ShortScaleRAM.exact_precisions (D:=D) (j:=k) (p:=j) hnPos).1 ▸ (h.round k hk).2.2.2.2.1
  have tP : V5TrialDriver.outputBits (2^E) ≤ X :=
    (V5ShortScaleRAM.exact_precisions (D:=D) (j:=k) (p:=j) hnPos).2 ▸ (h.round k hk).2.2.2.2.2.1
  have n3 : n+V5TrialDriver.biasBits n (2^E)+V5TrialDriver.outputBits (2^E) ≤ 3*X := by omega
  unfold V5NativeShortPoint.integerClock V5NativeShortPoint.clock
  unfold pointClock
  dsimp only
  eval_nat_poly
  apply Nat.add_le_add short (Nat.add_le_add ?_ out)
  unfold V5BoundedNativeTrial.nativeClock V5NativeGridCodec.charge
  gcongr

end

end EF1FPO.StronglyPolynomial.TrialBudget
