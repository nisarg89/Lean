import EF1FPO.StronglyPolynomial.RuntimeWorkspace
import EF1FPO.StronglyPolynomial.ReplaySetupBridge

/-! Reuse gate: TrialPreparation.Result.stable/high and IntegerCenterResult.framedIndex
transport the actual even aliases through the bit controller. SearchEntry.Aliases names the
physical entry. ReplaySetupBridge.Cold consumes precisely the transported fields. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.PreparedTrialState
open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem layout)
open RuntimeWorkspace (callback forestBase edgeBase)
open V5ReplayPairRAM.TrialReplay.Layout (Cold)
open V5NativeShortQuery (System)

structure Before (F D n k : ℕ) (s : Mem) : Prop where
  geometry : V5EllipsoidStepRAM.Addresses D (2*n+2) k (layout D) s
  agents : s.index 76=n
  factors : s.index 236=F
  forest : s.index 604=forestBase F D n
  edges : s.index 606=edgeBase F D n
  aliases : SearchEntry.Aliases D n F s

theorem cold_index {F D n m X k B W : ℕ} {G : System n D} {q : Fin D → ℚ} {S : Set ℕ}
    {s a u : Mem} {z : Fin D → ℤ} {y : GridNumerator n}
    (prepared : TrialPreparation.Result (n := n) q (callback F D n m X) k B W S
      (V5NativeShortQuery.saved s) a)
    (solved : V5NativeShortPoint.IntegerCenterResult G id q (V5ShortScaleRAM.gridAt D k)
      (callback F D n m X) a u z y)
    (j : ℕ) (save : j ∈ RuntimeWorkspace.savedSlots) (scale : ¬ V5ShortScaleRAM.IndexScratch j)
    (read : (j < 350 ∧ j ∉ TrialPreparation.frameSlots) ∨ (450 ≤ j ∧ j ≠ 110 ∧ j ≠ 112)) :
    u.index j = (ShortPacking.preparedHeaders (V5NativeShortQuery.saved s)).index j := by
  have stable := solved.framedIndex j save scale
  rcases read with ⟨lo,free⟩|⟨hi,h110,h112⟩
  · exact stable.trans (prepared.stable j lo free)
  · have h320 : j ≠ 320 := by omega
    have h322 : j ≠ 322 := by omega
    have h324 : j ≠ 324 := by omega
    have h326 : j ≠ 326 := by omega
    have h328 : j ≠ 328 := by omega
    have h330 : j ≠ 330 := by omega
    have h332 : j ≠ 332 := by omega
    have h334 : j ≠ 334 := by omega
    have h336 : j ≠ 336 := by omega
    have h338 : j ≠ 338 := by omega
    have h340 : j ≠ 340 := by omega
    have h342 : j ≠ 342 := by omega
    have h344 : j ≠ 344 := by omega
    have h346 : j ≠ 346 := by omega
    simpa [ShortPacking.preparedHeaders, ShortPacking.saveOps, ShortPacking.geometrySave,
      Boot.applyOps, Boot.AddressOp.apply, V5NativeShortQuery.saved, V5NativeShortQuery.snapIter,
      V5NativeShortQuery.snapStop, h110,h112,h320,h322,h324,h326,h328,h330,h332,h334,h336,
      h338,h340,h342,h344,h346] using stable.trans (prepared.high j hi)

theorem cold {F D n m X k B W : ℕ} {G : System n D} {q : Fin D → ℚ} {S : Set ℕ}
    {s a u : Mem} {z : Fin D → ℤ} {y : GridNumerator n} (before : Before F D n k s)
    (prepared : TrialPreparation.Result (n := n) q (callback F D n m X) k B W S
      (V5NativeShortQuery.saved s) a)
    (solved : V5NativeShortPoint.IntegerCenterResult G id q (V5ShortScaleRAM.gridAt D k)
      (callback F D n m X) a u z y) :
    Cold n D F u := by
  have c0 : s.index 0=D := before.geometry.1
  have ca : s.index 4=(layout D).a := before.geometry.2.2.1
  have cc : s.index 6=(layout D).c := before.geometry.2.2.2.2.1
  have e0 := cold_index prepared solved 320 (by decide)
    (by simp [V5ShortScaleRAM.IndexScratch]) (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
  have ea := cold_index prepared solved 324 (by decide)
    (by simp [V5ShortScaleRAM.IndexScratch]) (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
  have ec := cold_index prepared solved 328 (by decide)
    (by simp [V5ShortScaleRAM.IndexScratch]) (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
  have en := cold_index prepared solved 76 (by decide)
    (by simp [V5ShortScaleRAM.IndexScratch]) (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
  have ef := cold_index prepared solved 236 (by decide)
    (by simp [V5ShortScaleRAM.IndexScratch]) (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
  have hi (j : ℕ) (hj : 450 ≤ j) (save : j ∈ RuntimeWorkspace.savedSlots) : u.index j=s.index j := by
    have kr := solved.framedIndex j save (by unfold V5ShortScaleRAM.IndexScratch; omega)
    have ks := prepared.high j hj
    simpa [V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,
      show j ≠ 110 by omega, show j ≠ 112 by omega] using kr.trans ks
  have h0 : u.index 320=D := by
    simpa [ShortPacking.preparedHeaders,ShortPacking.saveOps,ShortPacking.geometrySave,Boot.applyOps,
      Boot.AddressOp.apply,V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop] using e0.trans c0
  have ha : u.index 324=(layout D).a := by
    simpa [ShortPacking.preparedHeaders,ShortPacking.saveOps,ShortPacking.geometrySave,Boot.applyOps,
      Boot.AddressOp.apply,V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop] using ea.trans ca
  have hc : u.index 328=(layout D).c := by
    simpa [ShortPacking.preparedHeaders,ShortPacking.saveOps,ShortPacking.geometrySave,Boot.applyOps,
      Boot.AddressOp.apply,V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop] using ec.trans cc
  have hn : u.index 76=n := by
    simpa [ShortPacking.preparedHeaders,ShortPacking.saveOps,ShortPacking.geometrySave,Boot.applyOps,
      Boot.AddressOp.apply,V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop] using en.trans before.agents
  have hf : u.index 236=F := by
    simpa [ShortPacking.preparedHeaders,ShortPacking.saveOps,ShortPacking.geometrySave,Boot.applyOps,
      Boot.AddressOp.apply,V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop] using ef.trans before.factors
  refine ⟨⟨h0,ha,hc,hn,hf,(hi 666 (by decide) (by decide)).trans before.aliases.primitive,
    (hi 612 (by decide) (by decide)).trans before.aliases.left,
    (hi 614 (by decide) (by decide)).trans before.aliases.right,
    (hi 600 (by decide) (by decide)).trans before.aliases.headerLeft,
    (hi 602 (by decide) (by decide)).trans before.aliases.headerRight,
    (hi 616 (by decide) (by decide)).trans before.aliases.rowLeft,
    (hi 618 (by decide) (by decide)).trans before.aliases.rowRight⟩,
    (hi 604 (by decide) (by decide)).trans before.forest,
    (hi 606 (by decide) (by decide)).trans before.edges,
    (hi 610 (by decide) (by decide)).trans before.aliases.factor, ?_⟩
  constructor
  · have he := (hi 660 (by decide) (by decide)).trans before.aliases.primEnd
    simpa [V5ReplayPairRAM.TrialReplay.Layout.tape,V5NativeSearchSetup.primitive,
      show F+2*D=F+D+D by omega] using he
  · exact ⟨(hi 662 (by decide) (by decide)).trans before.aliases.leftEnd,
      (hi 664 (by decide) (by decide)).trans before.aliases.rightEnd⟩


theorem scalar {F D n m X k B W : ℕ} {G : System n D} {q : Fin D → ℚ} {S : Set ℕ}
    {s a u : Mem} {z : Fin D → ℤ} {y : GridNumerator n}
    (prepared : TrialPreparation.Result (n := n) q (callback F D n m X) k B W S
      (V5NativeShortQuery.saved s) a)
    (solved : V5NativeShortPoint.IntegerCenterResult G id q (V5ShortScaleRAM.gridAt D k)
      (callback F D n m X) a u z y)
    (j : ℕ) (lo : 65 ≤ j) (hi : j < RuntimeWorkspace.send F D n m)
    (away : V5ShortScaleRAM.Outside (a.index 82) D j) :
    u.data j = s.data j := by
  exact (solved.framedData j (by change 64 ≤ j; omega) hi (by omega) away).trans
    (prepared.data j (by omega) (by omega))

end EF1FPO.StronglyPolynomial.PreparedTrialState
