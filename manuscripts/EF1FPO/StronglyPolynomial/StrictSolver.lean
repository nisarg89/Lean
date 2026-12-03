import EF1FPO.StronglyPolynomial.StrictBudget
import EF1FPO.StronglyPolynomial.StrictSolve

/-! Choose uniform bounds for the fixed native strict decision program. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictCall

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open RuntimeWorkspace
open NativePrimitiveNames (strictCount gainCount)
open V5RamSize (Height)
open V5ParametricBracketRAM (Slot)

theorem exists_run (arenaC arenaE : ℕ) :
    ∃ (C e : ℕ) (T Wd B H : Polynomial ℕ), (fragment C e).FixedAccess ∧
      (∀ x n m : ℕ, n+m ≤ 2*(x+1) →
        EF1FPO.StronglyPolynomial.TrialBudget.Bound (RuntimeWorkspace.dimension false n m) n (B.eval x)
          ExactController.coefficient ExactController.degree) ∧
      (∀ x m vBits u v : ℕ, m≤x → u≤vBits → v≤vBits →
        u+(v*(m+1)+m) ≤ H.eval (x+vBits+1)) ∧
      ∀ (J : Instance) (d : V5DecisionAlgorithm.Input J) (f : V5Localize.Factors J)
        (i : J.Agent) (N M X vBits W cap : ℕ) (q : ℚ) (slot : Option ℕ) (s : Mem),
      ∀ (matched : d.Matches f), Reachable J d i N M cap s → N+M ≤ X →
      max cap (RuntimeWorkspace.factorBase (s.index 46) J.n) ≤ RAM.polyBound arenaC arenaE X →
      (∀ j g, ratBits (J.v j g) ≤ vBits) → (∀ j, ratBits (d.rho j) ≤ vBits) → ratBits d.phi ≤ vBits →
      512 ≤ cap → 0<q → Height (2*H.eval (X+vBits+1)+2) q → s.data bracket.query=q → Slot bracket s slot →
      Wd.eval (X+vBits+1) ≤ W → V5ParametricBracketRAM.Safe W s →
      ∃ t v h, (fragment C e).Run (fun z => ratBits z ≤ W) s (T.eval X) t ∧
        Result matched i q slot (B.eval X) (H.eval (X+vBits+1)) cap s t v h := by
  classical
  obtain ⟨C,e,Y,T,Wd,B,bound,limits⟩ := StrictBudget.exists_limits arenaC arenaE
  refine ⟨C,e,T,Wd,B,rootHeight,fixedAccess C e,bound,rootHeight_bound,?_⟩
  intro J d f i N M X vBits W cap q slot s matched reach publicDim physical val rho phi
    capHigh pos hq query mode safeWidth safe
  have main : strictCount J = dimension false J.n J.m := by
    simp [strictCount,gainCount,dimension,levelCount]
  have valAddress : s.index 11 ≤ s.index 46 :=
    (Nat.le_add_right _ _).trans (reach.valueRoom.trans ((Nat.le_add_right _ _).trans reach.centersRoom))
  have rhoAddress : s.index 13 ≤ s.index 46 :=
    (Nat.le_add_right _ _).trans (reach.rhoRoom.trans ((Nat.le_add_right _ _).trans reach.centersRoom))
  have centerAddress : s.index 45 ≤ s.index 46 := (Nat.le_add_right _ _).trans reach.centersRoom
  obtain ⟨l⟩ := limits J N M X vBits W cap s reach.dimensions.1 reach.dimensions.2 publicDim
    physical valAddress rhoAddress centerAddress safeWidth
  let Hw := StrictBudget.Hgate X vBits
  let H := rootHeight.eval (X+vBits+1)
  let Xw := RAM.polyBound C e (N+M)
  have wq : Height Hw q := hq.mono (Nat.le_add_right _ _)
  have hv : vBits ≤ Hw := Nat.le_add_left _ _
  have rounds : StrictRound.Limits J Xw l.inner vBits (B.eval X) H W l.point := by
    refine ⟨?_,?_,l.innerSpace,l.storageWidth,?_,?_,l.actualRoot,?_,?_⟩
    · rw [main]
      exact l.innerBound
    · rw [main]
      exact l.prepares
    · exact (show 3+2*Xw ≤ 6*Xw+7 by omega).trans l.normWidth
    · exact (show 6*Xw+5 ≤ 6*Xw+7 by omega).trans l.normWidth
    · rw [main]
      intro k hk
      exact (l.innerBound.round k hk).2.2.2.2.2.2.trans l.history
    · rw [main]
      exact l.pointTime
  have receipt : StrictSolve.Limits J C e N M l.inner (Y.eval X) vBits Hw (B.eval X) H W (T.eval X)
      l.point s := by
    refine ⟨l.work,l.factorWidth,?_,?_,l.gateWidth,l.recordedWidth,hv,?_,l.productWidth,l.squareWidth,rounds,?_⟩
    · rw [main]
      exact l.quotaWidth
    · rw [main]
      exact l.matrixWidth
    · rw [main]
      exact l.pairWidth
    · rw [main]
      simpa only [StrictRound.clock,StrictBudget.roundClock,StrictBudget.capTime,StrictBudget.A,StrictBudget.d,
        Nat.add_assoc] using l.clock
  exact StrictSolve.run J d f matched i N M C e l.inner (Y.eval X) vBits Hw (B.eval X) H W cap
    (T.eval X) l.point q slot s reach val rho phi capHigh pos wq query mode safe receipt

end EF1FPO.StronglyPolynomial.StrictCall
