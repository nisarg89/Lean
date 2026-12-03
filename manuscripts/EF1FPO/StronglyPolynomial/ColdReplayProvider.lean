import EF1FPO.StronglyPolynomial.ColdGeometry
import EF1FPO.StronglyPolynomial.ConcreteExtraction

/-! The common solver launch and saved integer-point receipt supply every
physical word needed by the native path reader. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace EF1FPO.StronglyPolynomial.ColdReplayProvider

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem layout factor)
open V5NativeShortQuery (System source centre Snap capM budget)
open V5ReplayPairRAM.TrialReplay (roster ColdAt pairWidth pair_width)
open RuntimeWorkspace
open V5RamSize (Height)

theorem at_point {n D F goods X A d W H : ℕ} (r : Fin D → ℚ) (G : System n D)
    (alloc loaded anchor : Mem) (launch : SolverLaunch.Ready F D n goods X alloc loaded anchor)
    (forest : alloc.index 604=forestBase F D n) (edges : alloc.index 606=edgeBase F D n)
    (apart : limitCap D n < F) (dim : 2 ≤ D) (positive : ∀ e, 0 < r e)
    (vals : ∀ e, anchor.data (factor F e.val)=r e) (heights : ∀ e, Height H (r e))
    (bound : TrialBudget.Bound D n X A d) (readerWide : 6*X+5 ≤ W)
    (pairWide : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), pairWidth n D k H ≤ W)
    (k : ℕ) (hk : k < V5EllipsoidNativeSearch.horizon D (capM n)) (entry v : Mem)
    (z : Fin D → ℤ) (y : GridNumerator n)
    (point : SolverResidence.PointReady r G (roster n D) F goods X A d W anchor entry)
    (snap : Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v)
    (solved : V5NativeShortPoint.IntegerCenterResult G id (centre r G (roster n D) k)
      (V5ShortScaleRAM.gridAt D k) (callback F D n goods X) entry v z y) :
    ColdAt r G F W anchor.index k v := by
  obtain ⟨j,_,s,ready,home,prep⟩ := point
  have same : v.index 110=entry.index 110 :=
    solved.framedIndex 110 (by change 110 ∈ savedSlots; decide) (by simp [V5ShortScaleRAM.IndexScratch])
  have jKey : entry.index 110=j := prep.point.controls.1
  have eq : j=k := jKey.symm.trans (same.symm.trans snap.1)
  rw [eq] at ready prep
  have read (j : ℕ) (h : j∈stableIndexList) : s.index j=anchor.index j := home.index j h
  have before : PreparedTrialState.Before F D n k s := by
    refine ⟨ready.1,(read 76 (by decide)).trans launch.agents,(read 236 (by decide)).trans launch.factorAt,
      (read 604 (by decide)).trans ((launch.ports 604 (by decide)).trans forest),
      (read 606 (by decide)).trans ((launch.ports 606 (by decide)).trans edges),?_⟩
    exact ⟨(read 610 (by decide)).trans launch.aliases.factor,(read 666 (by decide)).trans launch.aliases.primitive,
      (read 612 (by decide)).trans launch.aliases.left,(read 614 (by decide)).trans launch.aliases.right,
      (read 600 (by decide)).trans launch.aliases.headerLeft,(read 602 (by decide)).trans launch.aliases.headerRight,
      (read 616 (by decide)).trans launch.aliases.rowLeft,(read 618 (by decide)).trans launch.aliases.rowRight,
      (read 660 (by decide)).trans launch.aliases.primEnd,(read 662 (by decide)).trans launch.aliases.leftEnd,
      (read 664 (by decide)).trans launch.aliases.rightEnd,(read 668 (by decide)).trans launch.aliases.output⟩
  have costAt : s.index 82=costs F D n := (read 82 (by decide)).trans launch.costs
  have capAt : s.index 71=limitCap D n := (read 71 (by decide)).trans launch.capAt
  have capHigh : 1024 ≤ limitCap D n := by
    unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base
    simp only [layout,V5NativeSearchSetup.matrixOrigin]
    omega
  have high : 1024 ≤ F := by omega
  have hLimit : k ≤ V5EllipsoidNativeSearch.limit D (capM n) :=
    hk.le.trans (V5ShortTrialEnvelope.sign_horizon D (capM n))
  have hGeo := ColdGeometry.geometry r G anchor entry s v dim positive apart hLimit launch.work.layout
    costAt capAt ready home prep z y solved
  have hCold := PreparedTrialState.cold before prep solved
  have norm : v.index 324=(layout D).a := hCold.rewire.signed
  have ybase : v.index 74=entry.index 74 := solved.framedIndex 74 (by change 74 ∈ savedSlots; decide) (by simp [V5ShortScaleRAM.IndexScratch])
  have yhigh : 340 ≤ v.index 74 := by
    rw [ybase,prep.replyBase]
    change 340 ≤ send F D n goods+2*budget A d n D k+1+n
    unfold send edgeBase forestBase V5NativeSearchSetup.endAddr
    omega
  have cbase : entry.index 82=costs F D n := prep.costBase.trans costAt
  have chigh : 340 ≤ v.index 82 := by rw [solved.costBase,cbase]; unfold costs; omega
  have fac (e : Fin D) : v.data (factor F e.val)=r e := by
    have lo := e.isLt
    have hi : factor F e.val < send F D n goods := by
      unfold factor send edgeBase forestBase V5NativeSearchSetup.endAddr
      omega
    have apartCost : V5ShortScaleRAM.Outside (entry.index 82) D (factor F e.val) := by
      rw [cbase]
      unfold factor costs
      exact .inl (by omega)
    have same := PreparedTrialState.scalar prep solved (factor F e.val) (by unfold factor; omega) hi apartCost
    have keepRatio : factor F e.val∈stableScalars F D n goods := by
      apply Or.inr; apply Or.inl
      unfold factor
      omega
    exact same.trans ((home.scalar _ keepRatio).trans (vals e))
  exact ⟨hCold,norm,hGeo,yhigh,chigh,fac,(TrialBudget.reader_width D n X A d k bound hk).trans readerWide,
    pair_width r G k H W dim positive heights (pairWide k hk)⟩

end EF1FPO.StronglyPolynomial.ColdReplayProvider
