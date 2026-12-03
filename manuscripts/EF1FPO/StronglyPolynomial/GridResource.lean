import EF1FPO.StronglyPolynomial.GridClock
import EF1FPO.StronglyPolynomial.GridCapacity
import EF1FPO.StronglyPolynomial.GridNativeReadout
import EF1FPO.StronglyPolynomial.SolverAllocation
import EF1FPO.StronglyPolynomial.GridFactors

/-! Dimension bounds for the actual powered-grid call, and its independent
binary-word envelope. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridResource
open OAI.Optimization.LinearProgramming RAM OracleSpec Polynomial
open V5NativeShortQuery (capM budget)
open RuntimeWorkspace (limitCap dimension)

noncomputable def monomialBound (c e : ℕ) : Polynomial ℕ := C c*(X+1)^e
noncomputable def scale (a b C e : ℕ) : Polynomial ℕ :=
  X+1+monomialBound a b+3*monomialBound C e

noncomputable def loading : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  let low := 3+(4*(x+1)+3)+(6*(4*x*(x+1))+4)
  let levels := 4+(4*(2*x)+3)+x*(low+3)
  let rival := x*((4*(x+1)+3)+14+3)+3
  let gains := 5+x*(x*(rival+3)+4+3)
  8*x+16+levels+gains

noncomputable def launching : Polynomial ℕ :=
  V5NativeSearchSetup.timePolynomial.comp (3*X)+9*V5EllipsoidNativeSearch.horizonPolynomial+18

noncomputable def overhead : Polynomial ℕ := 100+30*X+4*X^2

noncomputable def elapsed (p : BitProgram) (A d C e : ℕ) : Polynomial ℕ :=
  V5ParametricBudgetRAM.setupPoly SolverAllocation.budgetPorts C e+RuntimeWorkspace.clock true+loading+
    launching+V5NativeExactReadout.timePoly (GridClock.trial p A d)+overhead

local macro "eval_nat" : tactic =>
  `(tactic| simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_comp])

theorem dominates (a b C e N M X : ℕ) (x : N+M≤X) :
    X ≤ (scale a b C e).eval X ∧ RAM.polyBound a b X ≤ (scale a b C e).eval X ∧
    3*RAM.polyBound C e (N+M) ≤ (scale a b C e).eval X := by
  unfold scale monomialBound RAM.polyBound
  eval_nat
  have h : C*(N+M+1)^e ≤ C*(X+1)^e :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ x) _)
  omega

theorem raise {D n R T A d : ℕ} (bounded : TrialBudget.Bound D n R A d) (le : R≤T) :
    TrialBudget.Bound D n T A d := by
  refine ⟨bounded.dim.trans le,bounded.agents.trans le,bounded.normal.trans le,bounded.count.trans le,?_⟩
  intro k hk
  obtain ⟨a,b,c,d,e,f,g⟩ := bounded.round k hk
  exact ⟨a.trans le,b.trans le,c.trans le,d.trans le,e.trans le,f.trans le,g.trans le⟩

theorem load_le (n m Y : ℕ) (hn : n≤Y) (hm : m≤Y) :
    GridFactors.clock n m ≤ loading.eval Y := by
  unfold GridFactors.clock V5GridLevelsRAM.cost V5GridLevelsRAM.rowCost V5GridLevelsRAM.powCost
    V5GridLevelsRAM.ladderCost V5Grid.radius V5Grid.exponent V5GridGainsRAM.cost V5GridGainsRAM.costAt
    V5GridGainsRAM.rowCostAt V5GridGainsRAM.rivalCostAt V5GridGainsRAM.entryCostAt loading
  eval_nat
  have radius : 2*(2*n*(n+1)) ≤ 4*Y*(Y+1) := by
    calc
      _ = 4*n*(n+1) := by ring
      _ ≤ _ := by gcongr
  have power : V5GridLevelsRAM.powCost (n+1) ≤ 4*(Y+1)+3 := by
    unfold V5GridLevelsRAM.powCost
    omega
  gcongr

theorem launch_le (D n Y : ℕ) (d : D≤Y) (m : capM n≤Y) :
    V5NativeSearchSetup.timePolynomial.eval (D+capM n+n)+9*V5EllipsoidNativeSearch.limit D (capM n)+18 ≤
      launching.eval Y := by
  have hn : n≤Y := by unfold capM at m; omega
  have lim : V5EllipsoidNativeSearch.limit D (capM n) ≤ V5EllipsoidNativeSearch.horizonPolynomial.eval Y := by
    unfold V5EllipsoidNativeSearch.limit V5EllipsoidSqrtBounds.stepLimit V5EllipsoidSqrtBounds.budgetExponent
      V5EllipsoidNativeSearch.horizonPolynomial
    dsimp only
    eval_nat
    gcongr
  have pre := TrialBudget.monotone V5NativeSearchSetup.timePolynomial
    (show D+capM n+n ≤ 3*Y by omega)
  change V5NativeSearchSetup.timePolynomial.eval _ ≤ V5NativeSearchSetup.timePolynomial.eval _ at pre
  unfold launching
  eval_nat
  omega

theorem overhead_le (n m Y : ℕ) (hn : n≤Y) (hm : m≤Y) :
    (4*n+3)+2+18+(7*n+5)+19+(4*(n+n*m+m)+40) ≤ overhead.eval Y := by
  unfold overhead
  eval_nat
  have mn := Nat.mul_le_mul hn hm
  rw [pow_two]
  omega

theorem read_budget (p : BitProgram) (A d R D n Y B W : ℕ) (J : Instance)
    (dims : n+D≤Y) (normal : capM n≤Y) (a : n≤Y) (b : J.m≤Y) (jn : J.n=n)
    (work : R≤Y) (cap : limitCap D n≤Y)
    (width : V5EllipsoidNativeSearch.widthPolynomial.eval Y≤W)
    (product : V5ExactPathProductsRAM.width B n≤W) :
    V5NativeExactReadout.ResidentBudget n D Y
      (GridNativeReadout.callClock A d R ((TrialBudget.pointClock p GridClock.row).eval Y) D n)
      B W (GridClock.trial p A d) := by
  refine ⟨dims,normal,?_,width,product⟩
  have hd : D≤Y := (Nat.le_add_left _ _).trans dims
  have pre : (TrialPreparation.clockPolynomial A d).eval R ≤ (TrialPreparation.clockPolynomial A d).eval Y :=
    TrialBudget.monotone _ work
  have cut := GridClock.extraction_le n D Y a hd
  have replay := GridClock.replay_le n D Y a hd normal
  simp only [GridNativeReadout.callClock,GridClock.trial,Polynomial.eval_add,Polynomial.eval_ofNat,
    Polynomial.eval_mul,Polynomial.eval_X]
  omega

end EF1FPO.StronglyPolynomial.GridResource
