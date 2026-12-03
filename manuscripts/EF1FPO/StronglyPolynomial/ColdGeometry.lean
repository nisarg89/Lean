import EF1FPO.StronglyPolynomial.SolverResidence
import EF1FPO.StronglyPolynomial.ReplayLiveWidth

/-! Give the actual snapshot and scalar transfer for the live native search
window through the integer controller. ReplayLiveWidth supplies the numerical bound. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.ColdGeometry

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem layout base)
open V5NativeShortQuery (System source centre capM budget)
open V5TightPathsRAM.Reader (roster)
open V5ReplayPairRAM.TrialReplay (Geometry)
open RuntimeWorkspace
open ShortPacking (geometrySave preparedHeaders restoredHeaders)

theorem restore_port (m : Mem) (p : ℕ × ℕ) (hp : p ∈ geometrySave) :
    (restoredHeaders m).index p.1 = m.index p.2 := by
  simp only [geometrySave,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem snapshot_port (m : Mem) (p : ℕ × ℕ) (hp : p ∈ geometrySave) :
    (preparedHeaders (V5NativeShortQuery.saved m)).index p.2 = m.index p.1 := by
  simp only [geometrySave,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 3500000 in
theorem geometry {D n F goods X A d W k : ℕ}
    (r : Fin D → ℚ) (G : System n D) (anchor a s u : Mem)
    (dim : 2 ≤ D) (positive : ∀ e, 0 < r e)
    (apart : limitCap D n < F)
    (kLimit : k ≤ V5EllipsoidNativeSearch.limit D (capM n))
    (valid : (layout D).Valid D)
    (atCost : s.index 82=costs F D n) (atCap : s.index 71=limitCap D n)
    (old : V5EllipsoidNativeSearch.Ready r (source G (roster n D)) (layout D) k s)
    (home : SolverResidence.Resident F D n goods anchor s)
    (prepared : TrialPreparation.Result (n := n) (centre r G (roster n D) k) (callback F D n goods X)
      k (budget A d n D k) W (stableScalars F D n goods) (V5NativeShortQuery.saved s) a)
    (z : Fin D → ℤ) (y : GridNumerator n)
    (solved : V5NativeShortPoint.IntegerCenterResult G id (centre r G (roster n D) k)
      (V5ShortScaleRAM.gridAt D k) (callback F D n goods X) a u z y) :
    Geometry r G (layout D) (base D (capM n) n (V5EllipsoidNativeSearch.limit D (capM n))) (limitCap D n)
      k stableIndices anchor.index u := by
  let geo := layout D
  let cap := limitCap D n
  let bound := base D (capM n) n (V5EllipsoidNativeSearch.limit D (capM n))
  let v := restoredHeaders u
  have dataV : v.data=u.data := Boot.ops_data ShortPacking.restoreOps u
  have writes : (Boot.program ShortPacking.restoreOps).indexWritesBelow 72 = true := by decide
  have restoredFrame (j : ℕ) (hj : 72 ≤ j) : v.index j = u.index j :=
    (Boot.ops_spec (fun _ : ℚ => True) ShortPacking.restoreOps u (fun _ => trivial)).index_frame writes hj
  have capacity : geo.C ≤ cap := by
    unfold cap limitCap V5NativeSearchSetup.cap base geo layout V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  have inRange (i : ℕ) (hi : i ≤ cap) : i < send F D n goods := by
    unfold send edgeBase forestBase V5NativeSearchSetup.endAddr
    omega
  have costBase : a.index 82 = costs F D n := prepared.costBase.trans atCost
  have frameData (j : ℕ) (lo : 65 ≤ j) (hi : j ≤ cap) : v.data j=s.data j := by
    rw [dataV]
    apply PreparedTrialState.scalar prepared solved j lo (inRange j hi)
    left
    unfold costs at costBase
    omega
  have snap (p : ℕ × ℕ) (hp : p ∈ geometrySave) (hs : p.2 ∈ savedSlots)
      (hc : ¬ V5ShortScaleRAM.IndexScratch p.2) (hl : p.2 < 350)
      (hf : p.2 ∉ TrialPreparation.frameSlots) : u.index p.2=s.index p.1 :=
    (PreparedTrialState.cold_index prepared solved _ hs hc (.inl ⟨hl,hf⟩)).trans (snapshot_port s p hp)
  have restored (p : ℕ × ℕ) (hp : p ∈ geometrySave) (hs : p.2 ∈ savedSlots)
      (hc : ¬ V5ShortScaleRAM.IndexScratch p.2) (hl : p.2 < 350)
      (hf : p.2 ∉ TrialPreparation.frameSlots) : v.index p.1=s.index p.1 :=
    (restore_port u p hp).trans (snap p hp hs hc hl hf)
  have at0 := restored (0,320) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at3 := restored (3,322) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at4 := restored (4,324) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at5 := restored (5,326) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at6 := restored (6,328) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at7 := restored (7,330) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at8 := restored (8,332) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at40 := restored (40,334) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at41 := restored (41,336) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at42 := restored (42,338) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at43 := restored (43,340) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at44 := restored (44,342) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at71 := restored (71,344) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have at69 := restored (69,346) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])
  have a3 : v.index 3=geo.A := at3.trans old.1.2.1
  have a5 : v.index 5=geo.u := at5.trans old.1.2.2.2.1
  have a6 : v.index 6=geo.c := at6.trans old.1.2.2.2.2.1
  have a7 : v.index 7=geo.C := at7.trans old.1.2.2.2.2.2.1
  have a344 : v.index 344=cap :=
    (restoredFrame 344 (by decide)).trans ((snap (71,344) (by decide) (by decide) (by simp [V5ShortScaleRAM.IndexScratch]) (by decide) (by simp [TrialPreparation.frameSlots])).trans atCap)
  have addresses : V5EllipsoidStepRAM.Addresses D (capM n) k geo v := by
    simpa only [V5EllipsoidStepRAM.Addresses,at0,at3,at4,at5,at6,at7,at8,at40,at41,at42,at43,at44] using old.1
  have high : 1024 ≤ geo.A := le_rfl
  have order₁ : geo.A+D*D=geo.a := rfl
  have order₂ : geo.a+D=geo.u := rfl
  have order₃ : geo.u+D=geo.c := rfl
  have order₄ : geo.c+D=geo.C := rfl
  have order₅ : geo.C+D=geo.S := rfl
  have matrix : V5EllipsoidStepRAM.matrix D geo v=V5EllipsoidStepRAM.matrix D geo s := by
    funext i j
    have ij := Nat.mul_le_mul_right D i.isLt
    rw [Nat.succ_mul] at ij
    have h := j.isLt
    exact frameData (geo.A+i.val*D+j.val) (by omega) (by omega)
  have center : V5EllipsoidStepRAM.center D geo v=V5EllipsoidStepRAM.center D geo s := by
    funext i
    have hi := i.isLt
    exact frameData (geo.c+i.val) (by omega) (by omega)
  have now : V5EllipsoidNativeSearch.Ready r (source G (roster n D)) geo k v :=
    ⟨addresses,matrix.trans old.2.1,center.trans old.2.2⟩
  have numeric : ShortPacking.LowLayout v cap :=
    ⟨by omega,by omega,by omega,by omega,by omega,a344⟩
  have slots (j : ℕ) (h : j ∈ stableIndices) : v.index j=anchor.index j := by
    let low := fun i => i=66 ∨ i=68 ∨ i=76 ∨ i=82 ∨ i=96 ∨ i=104 ∨ i=236 ∨ i=244 ∨ i=246
    have cert : stableIndexList.all (fun i => decide (i=69 ∨ i=71 ∨ low i ∨ (450 ≤ i ∧ i ∈ savedSlots))) = true := by decide
    have oc := of_decide_eq_true (List.all_eq_true.mp cert j h)
    have keep : v.index j=s.index j := by
      rcases oc with rfl|rfl|t|⟨hj,hs⟩
      · exact at69
      · exact at71
      · rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have seen : v.index 66=u.index 66 := rfl
          have keep : u.index 66=s.index 66 := PreparedTrialState.cold_index prepared solved 66
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
        · have seen : v.index 68=u.index 68 := rfl
          have keep : u.index 68=s.index 68 := PreparedTrialState.cold_index prepared solved 68
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
        · have seen : v.index 76=u.index 76 := rfl
          have keep : u.index 76=s.index 76 := PreparedTrialState.cold_index prepared solved 76
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
        · have seen : v.index 82=u.index 82 := rfl
          have keep : u.index 82=s.index 82 := PreparedTrialState.cold_index prepared solved 82
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
        · have seen : v.index 96=u.index 96 := rfl
          have keep : u.index 96=s.index 96 := PreparedTrialState.cold_index prepared solved 96
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
        · have seen : v.index 104=u.index 104 := rfl
          have keep : u.index 104=s.index 104 := PreparedTrialState.cold_index prepared solved 104
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
        · have seen : v.index 236=u.index 236 := rfl
          have keep : u.index 236=s.index 236 := PreparedTrialState.cold_index prepared solved 236
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
        · have seen : v.index 244=u.index 244 := rfl
          have keep : u.index 244=s.index 244 := PreparedTrialState.cold_index prepared solved 244
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
        · have seen : v.index 246=u.index 246 := rfl
          have keep : u.index 246=s.index 246 := PreparedTrialState.cold_index prepared solved 246
            (by decide) (by simp [V5ShortScaleRAM.IndexScratch])
            (.inl ⟨by decide,by simp [TrialPreparation.frameSlots]⟩)
          exact seen.trans keep
      · have hs1 := solved.framedIndex j hs (by unfold V5ShortScaleRAM.IndexScratch; omega)
        have hs2 := prepared.high j hj
        have rs := (restoredFrame j (by omega)).trans (hs1.trans hs2)
        simpa [V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,
          show j ≠ 110 by omega,show j ≠ 112 by omega] using rs
    exact keep.trans (home.index _ h)
  have short (j : ℕ) (hj : j ≤ V5EllipsoidNativeSearch.indexCap) : v.index j ≤ bound := by
    change j ≤ 44 at hj
    obtain ⟨d,a,a',e,c,c',s,h,g,v',w,z⟩ := addresses
    have hGrid : V5EllipsoidSqrtBounds.gridExponent D k ≤
        V5EllipsoidSqrtBounds.gridExponent D (V5EllipsoidNativeSearch.limit D (capM n)) := by
      unfold V5EllipsoidSqrtBounds.gridExponent
      omega
    by_cases dead : ShortPacking.dead j
    · exact (ShortPacking.restored_dead u j dead).trans_le (Nat.zero_le _)
    · unfold ShortPacking.dead at dead
      have eq : j=0 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 := by omega
      change v.index j ≤ geo.S+D*D+V5EllipsoidSqrtBounds.rootExponent D (capM n)+
        V5EllipsoidSqrtBounds.gridExponent D (V5EllipsoidNativeSearch.limit D (capM n))+
        V5EllipsoidStepRAM.bracketExp D (capM n)+V5EllipsoidStepRAM.accuracyExp D+
        D+capM n+n+V5EllipsoidNativeSearch.limit D (capM n)+512
      rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  exact ⟨by change 310 < 1024; decide,numeric,valid,now,slots,short,fun j _ h hn =>
    V5ReplayPairRAM.TrialReplay.live_width r G k v dim positive now j h hn⟩

end EF1FPO.StronglyPolynomial.ColdGeometry
