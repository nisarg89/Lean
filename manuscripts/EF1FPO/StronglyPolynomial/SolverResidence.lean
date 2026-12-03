import EF1FPO.StronglyPolynomial.TrialBudget
import EF1FPO.StronglyPolynomial.PreparedTrialState
import EF1FPO.StronglyPolynomial.SolverLaunch

/-! Exact resident space after SolverLaunch. Reuse fixed Work and the audited
scalar/index frames; the only data indexed by iteration is the proof receipt. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.SolverResidence
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (Mem layout)
open V5NativeShortQuery (System Roster source centre budget capM Prepare)
open RuntimeWorkspace

def Resident (F D n m : ℕ) (anchor s : Mem) : Prop :=
  V5EllipsoidLoopRAM.Frame (stableScalars F D n m) stableIndices anchor s

theorem initial (F D n m : ℕ) (anchor : Mem) : Resident F D n m anchor anchor := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem follows (F D n m : ℕ) (anchor : Mem) :
    V5EllipsoidNativeSearch.FollowsFrame (stableScalars F D n m) stableIndices
      (Resident F D n m anchor) := by
  intro s t frame old
  exact ⟨fun i hi => (frame.scalar i hi).trans (old.scalar i hi),
    fun i hi => (frame.index i hi).trans (old.index i hi)⟩

def PointReady {D n : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (F m X A d W : ℕ) (anchor t : Mem) : Prop :=
  ∃ k < V5EllipsoidNativeSearch.horizon D (capM n), ∃ s,
    V5EllipsoidNativeSearch.Ready r (source G R) (layout D) k s ∧ Resident F D n m anchor s ∧
    TrialPreparation.Result (n := n) (centre r G R k) (callback F D n m X) k (budget A d n D k) W
      (stableScalars F D n m) (V5NativeShortQuery.saved s) t

theorem prepare {D n : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (F m X A d W : ℕ) (allocated loaded anchor : Mem) (hn : 0<n)
    (launch : SolverLaunch.Ready F D n m X allocated loaded anchor)
    (apart : limitCap D n < F) (bounds : TrialBudget D n X A d W) :
    Prepare r G R (layout D) (callback F D n m X) A d W ((TrialPreparation.clockPolynomial A d).eval X)
      (stableScalars F D n m) (Resident F D n m anchor) (PointReady r G R F m X A d W anchor)
      (TrialPreparation.fragment A d) := by
  have centerHigh : 65 ≤ (layout D).c := by
    unfold layout V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  apply TrialPreparation.prepare_of_active_receipt r G R (layout D) (callback F D n m X)
    A d W ((TrialPreparation.clockPolynomial A d).eval X) (stableScalars F D n m)
    (Resident F D n m anchor) (PointReady r G R F m X A d W anchor) hn bounds.controls centerHigh
  intro k hk s _ geometry home
  obtain ⟨ki,gi,bi,pi,ctr,wide⟩ := bounds.round k hk
  have carry (j : ℕ) (hj : j ∈ stableIndices) (h110 : j ≠ 110) (h112 : j ≠ 112) :
      (V5NativeShortQuery.saved s).index j=anchor.index j := by
    simpa [V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,h110,h112] using home.index j hj
  have h6 : (V5NativeShortQuery.saved s).index 6=(layout D).c :=
    geometry.1.2.2.2.2.1
  have nAt := (carry 76 (by simp [RuntimeWorkspace.stableIndices,RuntimeWorkspace.stableIndexList]) (by decide) (by decide)).trans launch.agents
  exact ⟨RuntimeWorkspace.raw _ apart ctr h6
    ((carry 66 (by simp [RuntimeWorkspace.stableIndices,RuntimeWorkspace.stableIndexList]) (by decide) (by decide)).trans launch.sender)
    ((carry 68 (by simp [RuntimeWorkspace.stableIndices,RuntimeWorkspace.stableIndexList]) (by decide) (by decide)).trans launch.receiver) nAt
    ((carry 82 (by simp [RuntimeWorkspace.stableIndices,RuntimeWorkspace.stableIndexList]) (by decide) (by decide)).trans launch.costs),
    wide,TrialPreparation.clock_le A d n D k X _ bounds.agents bounds.dimension ki gi bi pi nAt,
    fun t result => ⟨k,hk,s,geometry,home,result⟩⟩

end EF1FPO.StronglyPolynomial.SolverResidence
