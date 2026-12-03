import EF1FPO.StronglyPolynomial.SolverResidence

/-! Keep the actual trial entry as the source of the preparation receipt. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictPrepare

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem layout)
open V5NativeShortQuery (System Roster source centre budget capM Snap saved)
open V5NativeGridCodec (CodecSafe WidthPredicate)
open V5EllipsoidNativeSearch (ports Ready horizon)
open V5EllipsoidLoopRAM (Active)
open RuntimeWorkspace

theorem run {D n : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (F m X A d W k : ℕ) (allocated loaded anchor s : Mem) (hn : 0<n)
    (launch : SolverLaunch.Ready F D n m X allocated loaded anchor)
    (apart : limitCap D n < F) (bounds : SolverResidence.TrialBudget D n X A d W)
    (hk : k<horizon D (capM n)) (active : Active ports (horizon D (capM n)) k s)
    (ready : Ready r (source G R) (layout D) k s)
    (home : SolverResidence.Resident F D n m anchor s) (safe : CodecSafe W s) :
    ∃ t, (TrialPreparation.fragment A d).Run (WidthPredicate W) (saved s)
      ((TrialPreparation.clockPolynomial A d).eval X) t ∧
      TrialPreparation.Result (n:=n) (centre r G R k) (callback F D n m X) k (budget A d n D k) W
        (stableScalars F D n m) (saved s) t ∧
      SolverResidence.PointReady r G R F m X A d W anchor t := by
  let a := saved s
  have same (j : ℕ) (h110 : j ≠ 110) (h112 : j ≠ 112) : a.index j=s.index j := by
    simp [a,saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,h110,h112]
  have carry (j : ℕ) (hj : j∈stableIndices) (h110 : j ≠ 110) (h112 : j ≠ 112) :
      a.index j=anchor.index j :=
    (same j h110 h112).trans (home.index j hj)
  have safeA : CodecSafe W a := safe
  have activeA : Active ports (horizon D (capM n)) k a :=
    ⟨(same 86 (by decide) (by decide)).trans active.iter,
      (same 87 (by decide) (by decide)).trans active.stop,
      (same 88 (by decide) (by decide)).trans active.zero⟩
  have snap : Snap (horizon D (capM n)) k a := by
    simpa [a,Snap,saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop] using
      And.intro active.iter active.stop
  have dim : a.index 0 = D := (same 0 (by decide) (by decide)).trans ready.1.1
  have grid : a.index 41 = V5EllipsoidSqrtBounds.gridExponent D k :=
    (same 41 (by decide) (by decide)).trans ready.1.2.2.2.2.2.2.2.2.1
  have atC : a.index 6 = (layout D).c := (same 6 (by decide) (by decide)).trans ready.1.2.2.2.2.1
  have centerHigh : 65 ≤ (layout D).c := by
    unfold layout V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  have center (i : Fin D) : a.data (a.index 6+i.val) = centre r G R k i := by
    rw [atC]
    exact congrFun ready.2.2 i
  obtain ⟨ki,gi,bi,pi,ctr,wide⟩ := bounds.round k hk
  have nAt := (carry 76 (by change 76 ∈ stableIndexList; decide) (by decide) (by decide)).trans launch.agents
  have raw := RuntimeWorkspace.raw _ apart ctr atC
    ((carry 66 (by change 66 ∈ stableIndexList; decide) (by decide) (by decide)).trans launch.sender)
    ((carry 68 (by change 68 ∈ stableIndexList; decide) (by decide) (by decide)).trans launch.receiver) nAt
    ((carry 82 (by change 82 ∈ stableIndexList; decide) (by decide) (by decide)).trans launch.costs)
  obtain ⟨t,execute,result⟩ := TrialPreparation.prepare_step (centre r G R k) (callback F D n m X)
     (stableScalars F D n m) a hn raw safeA activeA snap dim grid (atC.symm ▸ centerHigh)
     center bounds.controls wide
  exact ⟨t,execute.mono (TrialPreparation.clock_le A d n D k X a bounds.agents bounds.dimension ki gi bi pi nAt),
    result,k,hk,s,ready,home,result⟩

end EF1FPO.StronglyPolynomial.StrictPrepare
