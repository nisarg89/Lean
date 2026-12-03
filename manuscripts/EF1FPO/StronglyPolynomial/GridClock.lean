import EF1FPO.StronglyPolynomial.GridTrialRows
import EF1FPO.StronglyPolynomial.SolverResidence
import EF1FPO.StronglyPolynomial.ReplayPlacement

/-! Dimension-only bounds for the existing grid row and trial tick formulas. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridClock
open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec Polynomial
open V5NativeShortQuery (capM)

noncomputable def row : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  let k := 4*x*x+4*x+1
  let cut := 25+x*(24+(6+20*x)+(4+4*(x+1)))
  let level := 7+x*(13+35*x)+cut
  let cell := 100+x*(x*(4*x+20)+6*x+10*k+60)+20*x+10*k+
    (6+x*(x*(32+9*x)+16))+(18+k*(level+13))
  13*x+10+x*(cell+292*x+48)

noncomputable def roster (b : Polynomial ℕ) : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  (x*(b+5)+2)+(x*(x*(b+10)+5)+2)+(x*(b+8)+2)

noncomputable def extract : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  (19+10*x+2*(6+x*(12+4*(x+1)))+3)+
    ((9+x*(19+(4+18*x)+x*(11+18*x)))+(19+x*(7+(x*(x+1)*x*33+7)+(15*x+22))))

noncomputable def trial (p : BitProgram) (A d : ℕ) : Polynomial ℕ :=
  2+(TrialPreparation.clockPolynomial A d+TrialBudget.pointClock p row+extract+
    roster (roster (46*X+51))+(12*X+123))

local macro "eval_poly" : tactic =>
  `(tactic| simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_C])

theorem row_le (J : Instance) (N B : ℕ) (n : J.n≤B) (m : J.m≤B) (space : N≤B) :
    ShortRows.clock J.n N (GridCell.clock J) ≤ row.eval B := by
  have hk : V5GridLevelsRAM.span J.n ≤ 4*B*B+4*B+1 := by
    have h : V5GridLevelsRAM.span J.n = 4*J.n*J.n+4*J.n+1 := by
      unfold V5GridLevelsRAM.span V5Grid.radius V5Grid.exponent
      ring
    rw [h]
    gcongr
  unfold ShortRows.clock GridCell.clock RivalRecords.count V5GridRowsRAM.count
    V5RivalLevelsRAM.cost V5RivalLevelsRAM.prepareCost V5CutoffRAM.cost V5CutoffRAM.scanCost
    V5CutoffRAM.productCost row
  dsimp only
  eval_poly
  simp only [Bool.false_eq_true,ite_false]
  have hc : J.m*20 ≤ 20*B := by rw [Nat.mul_comm J.m 20]; gcongr
  gcongr <;> decide

theorem extraction_le (n D B : ℕ) (hn : n≤B) (hD : D≤B) :
    (ReplayRewire.clock D n+3)+V5TightPathsRAM.Reader.cost n D ≤ extract.eval B := by
  unfold ReplayRewire.clock V5NativeSearchSetup.pathCost V5TightPathsRAM.Reader.cost
    V5TightPathsRAM.Universal.clock V5TightPathsRAM.Universal.numEdges V5TightPathsRAM.clock extract
  eval_poly
  gcongr

theorem replay_le (n D B : ℕ) (hn : n≤B) (hD : D≤B) (hM : capM n≤B) :
    V5ReplayRosterRAM.cost n D (V5ReplayPairRAM.cost D (capM n)) ≤
      (roster (roster (46*X+51))).eval B := by
  have hp : V5ReplayPairRAM.cost D (capM n) ≤ 46*B+51 := by
    unfold V5ReplayPairRAM.cost
    have h₁ := Nat.mul_le_mul_left 21 hD
    have h₂ := Nat.mul_le_mul_left 25 hM
    omega
  unfold V5ReplayRosterRAM.cost
  have mono : ∀ {d n b D₀ N₀ B₀ : ℕ}, d≤D₀ → n≤N₀ → b≤B₀ →
      V5ReplayRosterRAM.rosterCost n d b ≤ V5ReplayRosterRAM.rosterCost N₀ D₀ B₀ := by
    intro d n b D₀ N₀ B₀ hd hn hb
    unfold V5ReplayRosterRAM.rosterCost
    gcongr
  have h := mono hD hn (mono hD hn hp)
  simpa only [roster,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
    V5ReplayRosterRAM.rosterCost] using h
end EF1FPO.StronglyPolynomial.GridClock
