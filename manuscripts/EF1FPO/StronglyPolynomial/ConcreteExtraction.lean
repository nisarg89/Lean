import EF1FPO.StronglyPolynomial.TrialReplayBounds
import EF1FPO.StronglyPolynomial.ExtractionWidth

/-! Rewire the actual cold point, extract its short paths, and install the
symbolic search state required by the common replay service. -/

set_option autoImplicit false
namespace EF1FPO.V5ReplayPairRAM.TrialReplay

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeShortQuery (System centre Snap snapIter snapStop capM)
open V5NativeSearchSetup (layout factor head hdr)
open V5TightPathsRAM (ScalarWrite row)
open EF1FPO.StronglyPolynomial
open RuntimeWorkspace (limitCap stableScalars stableIndices stability)
open ShortPacking (restoredHeaders restoreOps)
open V5RamSize (Height)

structure ColdAtFor {n D : ℕ} (I : Set ℕ) (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (anchor : ℕ → ℕ) (k : ℕ) (v : Mem) : Prop where
  storage : Layout.Cold n D F v
  normal : v.index 324 = (layout D).a
  geometry : StateFor I r G anchor k v
  valueBase : 340 ≤ v.index 74
  costBase : 340 ≤ v.index 82
  factors : ∀ e : Fin D, v.data (factor F e.val) = r e
  readerWidth : V5TightPathsRAM.width (n+V5ShortScaleRAM.gridAt D k+V5ShortScaleRAM.height D k) ≤ W
  pairWidth : ∃ H Q K, Width r (centre r G (roster n D) k) (capM n) H Q K W

abbrev ColdAt {n D : ℕ} := @ColdAtFor n D stableIndices

structure TrackedCold {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (anchor : ℕ → ℕ) (k : ℕ) (v : Mem) : Prop where
  cold : ColdAt r G F W anchor k v
  recorder : ∀ j, j=686 ∨ j=688 → v.index j = anchor j

theorem cold_geometry {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (anchor : ℕ → ℕ) (k : ℕ) (v : Mem) (cold : TrackedCold r G F W anchor k v) :
    StateFor trackedIndices r G anchor k v := by
  refine { cold.cold.geometry with held := ?_ }
  intro j watched
  rcases watched with stable | extra
  · exact cold.cold.geometry.held _ stable
  · have run := Boot.ops_spec (fun _ : ℚ => True) restoreOps v (fun _ => trivial)
    have static : (Boot.program restoreOps).indexWritesBelow 72 = true := by decide
    change j=686 ∨ j=688 at extra
    exact (run.index_frame static (by omega)).trans (cold.recorder j extra)

private theorem restored_three (m : Mem) :
    (restoredHeaders m).index 0 = m.index 320 ∧
    (restoredHeaders m).index 4 = m.index 324 ∧ (restoredHeaders m).index 6 = m.index 328 := by
  let zeroOps := ShortPacking.deadPorts.map (fun j => Boot.AddressOp.set j 0)
  let rest := ShortPacking.geometrySave.map (fun (dst,src) => Boot.AddressOp.copy dst src)
  let z := Boot.applyOps zeroOps m
  have eq : restoredHeaders m = Boot.applyOps rest z := by
    unfold restoredHeaders restoreOps Boot.applyOps
    rw [List.foldl_append]
    rfl
  have ev := Boot.ops_spec (fun _ : ℚ => True) zeroOps m (fun _ => trivial)
  have static : (Boot.program zeroOps).indexWritesBelow 72 = true := by decide
  have f (i : ℕ) (h : 72 ≤ i) : z.index i = m.index i := ev.index_frame static h
  rw [eq]
  change (Boot.applyOps rest z).index 0 = m.index 320 ∧
    (Boot.applyOps rest z).index 4 = m.index 324 ∧ (Boot.applyOps rest z).index 6 = m.index 328
  simp [rest,ShortPacking.geometrySave,Boot.applyOps,Boot.AddressOp.apply,
    f 320 (by decide),f 324 (by decide),f 328 (by decide)]

private theorem keep_reader {n D F B W : ℕ} (u v : Mem) (ports : Layout.PortsAt n D F u)
    (read : V5TightPathsRAM.Reader.Ready u (Layout.tape n D F) B W)
    (frame : V5TightPathsRAM.Reader.IndexEffect (n:=n) (D:=D) u v)
    (j : ℕ) (bound : j < F+2*D+2*n) (count : j ≠ 608) (outside : j < 620 ∨ 659 < j) :
    v.index j = u.index j := by
  let A := V5TightPathsRAM.Reader.A
  let R := V5TightPathsRAM.Reader.R
  have top : F+2*D+2*n ≤ Layout.forest n D F := by
    have h := (Layout.native_ranges F D n).2.2.2.2
    exact (by omega)
  have forest : u.index 604 = Layout.forest n D F := ports.region.1
  have wires : u.index 606 = Layout.forest n D F+3*(n+1) := ports.region.2
  apply frame j
  · rintro (e|e)
    · change (648 ≤ j ∧ j ≤ 659) ∨ j=608 at e
      omega
    · change u.index 606 ≤ j ∧ j<_ at e
      omega
  · unfold V5TightPathsRAM.IndexWrite
    rw [ports.dims.1]
    rintro (e|e|⟨b,i,e|e⟩)
    · change 620 ≤ j ∧ j ≤ 646 at e
      omega
    · change u.index 604 ≤ j ∧ j < u.index 604+3*(n+1) at e
      omega
    · rw [read.headers b i] at e
      change j = hdr F D n b i.val+1 at e
      have h := Layout.hdr_band F D n b i
      omega
    · rw [read.heads b i] at e
      change head F D n b i.val < j ∧ j ≤ head F D n b i.val+n at e
      have h := (Layout.head_band F D n b i 0 (Nat.zero_le _)).1
      omega

theorem extract_region {n D : ℕ} (I : Set ℕ) (eligible : IndexRegion I) (r : Fin D → ℚ) (G : System n D)
    (F W : ℕ) (L : V5NativeCallback.Layout) (S : Set ℕ) (anchor : ℕ → ℕ) (pointReady : Mem → Prop)
    (apart : limitCap D n < F) (dim : 2 ≤ D) (positive : ∀ e, 0 < r e)
    (held : ∀ j ∈ S, limitCap D n < j)
    (provide : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ entry v z y,
      pointReady entry → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v →
      V5NativeShortPoint.IntegerCenterResult G id (centre r G (roster n D) k)
        (V5ShortScaleRAM.gridAt D k) L entry v z y → ColdAtFor I r G F W anchor k v) :
    V5NativeShortQuery.Extract r G (roster n D) L (Layout.tape n D F) 260 W
      ((ReplayRewire.clock D n+3)+V5TightPathsRAM.Reader.cost n D) S pointReady
      (ReplayReadyFor I r G F W anchor) (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment) := by
  let tape := Layout.tape n D F
  let R := V5TightPathsRAM.Reader.R
  have cap : 1024 ≤ (layout D).A ∧ (layout D).a+D ≤ limitCap D n := by
    unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base layout V5NativeSearchSetup.matrixOrigin
    simp only [layout,V5NativeSearchSetup.matrixOrigin]
    omega
  have aAbove : 1024 ≤ (layout D).a := by change 1024 ≤ 1024+D*D; omega
  have large : 1024 ≤ F := by omega
  have separation : (layout D).a+D ≤ F := by omega
  have capAbove : 1024 ≤ limitCap D n := by omega
  apply V5TightPathsRAM.TrialExtraction.extract
  refine ⟨fun j hj h => ?_,?_⟩
  · change 336 ≤ j ∧ j ≤ 339 at h
    have ht := held j hj
    omega
  · intro k hk entry v z y point safe snap solved
    let q := centre r G (roster n D) k
    let H := V5ShortScaleRAM.height D k
    let pow := V5ShortScaleRAM.gridAt D k
    let B := n+pow+H
    have h := provide k hk entry v z y point snap solved
    obtain ⟨u,run,ports,link,reader,wired,data,low,other⟩ := Layout.rewire_ready n D F B W v h.storage
      separation safe h.valueBase h.costBase h.readerWidth
    have idx (j : ℕ) (hj : 232 ≤ j) (hi : j < 1024) (h273 : j ≠ 273) (h274 : j ≠ 274) (h279 : j ≠ 279) :
        u.index j=v.index j := by
      apply other j _ h273 h274 h279
      unfold V5NativeSearchSetup.indexWritten
      omega
    have backups (j : ℕ) (hj : 320 ≤ j) (hi : j ≤ 346) : u.index j=v.index j :=
      idx j (by omega) (by omega) (by omega) (by omega) (by omega)
    have lowKeep (j : ℕ) (lt : j < 141) (h0 : j ≠ 0) (h4 : j ≠ 4) (h6 : j ≠ 6) (h84 : j ≠ 84) :
        u.index j = v.index j := low j lt h0 h4 h6 h84
    have snapU : Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k u :=
      ⟨(lowKeep snapIter (by decide) (by decide) (by decide) (by decide) (by decide)).trans snap.1,
       (lowKeep snapStop (by decide) (by decide) (by decide) (by decide) (by decide)).trans snap.2⟩
    have states : StateFor I r G anchor k u := by
      apply geometry_stays_live r G (layout D) (searchBase D n) (limitCap D n) k I anchor tape v u
        h.geometry
      · intro j hj
        have eqLow (a : ℕ) (lt : a < 141) (ha : a ≠ 84) :
            (restoredHeaders u).index a = (restoredHeaders v).index a := by
          by_cases j0 : a=0
          · subst a
            rw [(restored_three u).1,(restored_three v).1,backups 320 (by decide) (by decide)]
          by_cases j4 : a=4
          · subst a
            rw [(restored_three u).2.1,(restored_three v).2.1,backups 324 (by decide) (by decide)]
          by_cases j6 : a=6
          · subst a
            rw [(restored_three u).2.2,(restored_three v).2.2,backups 328 (by decide) (by decide)]
          exact restored_agrees v u a (lowKeep a lt j0 j4 j6 ha) backups
        rcases hj with hj | (rfl | hj)
        · exact eqLow j (by omega) (by omega)
        · exact restored_agrees v u _ (backups 344 (by decide) (by decide)) backups
        · have want := eligible j hj
          by_cases jl : j < 141
          · exact eqLow j jl want.2.2.2.1
          · have jh : 232 ≤ j := want.1.resolve_left jl
            have no : j ≠ 273 ∧ j ≠ 274 ∧ j ≠ 279 := by
              have range := want.2.1
              omega
            exact restored_agrees v u _ (idx j jh want.2.2.1 no.1 no.2.1 no.2.2) backups
      · intro j lo _
        exact data j (by omega) (by omega)
    have u74 : u.index 74 = v.index 74 := by apply lowKeep <;> decide
    have u82 : u.index 82 = v.index 82 := by apply lowKeep <;> decide
    have coordinates : V5TightPathsRAM.Values u y := by
      refine ⟨ports.dims.1,?_⟩
      intro i
      rw [u74,data _ (by have := h.valueBase; omega) (by have := h.valueBase; omega)]
      exact solved.coordinates.2 i
    have signed (i : Fin D) : u.data (u.index V5TightPathsRAM.Reader.A.costs+i.val) = (z i : ℚ) := by
      change u.data (u.index 82+i.val) = _
      rw [u82,data _ (by have := h.costBase; omega) (by have := h.costBase; omega)]
      exact solved.integralCosts i
    have scaled (i : Fin D) : (2:ℚ)^pow*q i = (z i : ℚ) := solved.scaleCosts i
    have small := V5TightPathsRAM.TrialExtraction.integer_width G q z y H pow
      (center_height r G k dim positive) scaled solved.greatest
    refine ⟨u,B,run,fun j hj => data j (by have := held j hj; omega) (by have := held j hj; omega),
      snapU,reader,coordinates,signed,small,?_⟩
    intro t frame td _
    have low (i : ℕ) (ih : i < 1024) (cnt : i ≠ 608) (s : i < 620 ∨ 659 < i) :
        t.index i=u.index i := keep_reader u t ports reader frame i (by omega) cnt s
    have coeff (i : Fin D) : t.index (factor F i.val)=(layout D).a+i.val := by
      rw [keep_reader u t ports reader frame _ (by unfold factor; have := i.isLt; omega)
        (by unfold factor; omega) (.inr (by unfold factor; omega))]
      exact wired.signedHop i.val i.isLt
    have cmap (i : Fin D) : t.index ((layout D).a+i.val)=(layout D).c+i.val := by
      rw [keep_reader u t ports reader frame _ (by have := i.isLt; omega)
        (by omega) (.inr (by omega))]
      exact wired.centerHop i.val i.isLt
    have relay (j : ℕ) (hi : 340 ≤ j) : t.data j=u.data j := td j (by
      change ¬ (336 ≤ j ∧ j ≤ 339)
      omega)
    have observe (j : ℕ) (hj : j∈I) : t.index j=u.index j := by
      have wants := eligible j hj
      exact low j wants.2.2.1 wants.2.2.2.2.1 wants.2.2.2.2.2.1
    have backup (j : ℕ) (lo : 320 ≤ j) (hi : j ≤ 346) : t.index j=u.index j :=
      low j (by omega) (by omega) (.inl (by omega))
    have hstate : StateFor I r G anchor k t := by
      apply geometry_stays_live r G (layout D) (searchBase D n) (limitCap D n) k I anchor tape u t states
      · intro j hj
        apply restored_agrees u t j _ backup
        rcases hj with hj | (rfl | hj)
        · exact low j (by omega) (by omega) (.inl (by omega))
        · exact backup _ (by decide) (by decide)
        · exact observe j hj
      · intro j jLo _; exact relay j (by omega)
    have baseAt : bases.At tape t := by
      refine ⟨(low 666 (by decide) (by decide) (.inr (by decide))).trans ports.aliases.2.2.2,?_⟩
      intro b
      cases b
      · exact (low 612 (by decide) (by decide) (.inl (by decide))).trans ports.aliases.2.1
      · exact (low 614 (by decide) (by decide) (.inl (by decide))).trans ports.aliases.2.2.1
    have normal : t.index 324 = (layout D).a := (backup 324 (by decide) (by decide)).trans
      ((backups 324 (by decide) (by decide)).trans h.normal)
    have dimAt : t.index 320 = D := (backup 320 (by decide) (by decide)).trans ports.dims.2
    have fac (i : Fin D) : t.data (factor F i.val) = r i := by
      have high : 1024 ≤ factor F i.val := by unfold factor; omega
      rw [relay _ (by omega),data _ (by omega) (by omega)]
      exact h.factors i
    have center (i : Fin D) : t.data ((layout D).c+i.val) = q i := by
      have eq := congrFun hstate.ready.2.2 i
      change (restoredHeaders t).data ((layout D).c+i.val) = _ at eq
      exact (congrFun (Boot.ops_data restoreOps t) _).symm.trans eq
    have zero : t.data 311 = 0 := (td 311 (by change ¬ (336 ≤ 311 ∧ 311 ≤ 339); omega)).trans wired.zero
    have flag : t.data 310 = 0 := (td 310 (by change ¬ (336 ≤ 310 ∧ 310 ≤ 339); omega)).trans wired.latch
    have stored : Stored (atTape tape (layout D).a (layout D).c) r q t :=
      ⟨normal,dimAt,coeff,cmap,fac,center,zero⟩
    exact ⟨k,(low snapIter (by decide) (by decide) (.inl (by decide))).trans snapU.1,
      ⟨baseAt,stored,flag,hstate,h.pairWidth⟩⟩

theorem extract_high {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (F W : ℕ) (L : V5NativeCallback.Layout) (S : Set ℕ) (anchor : ℕ → ℕ) (pointReady : Mem → Prop)
    (apart : limitCap D n < F) (dim : 2 ≤ D) (positive : ∀ e, 0 < r e)
    (held : ∀ j ∈ S, limitCap D n < j)
    (provide : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ entry v z y,
      pointReady entry → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v →
      V5NativeShortPoint.IntegerCenterResult G id (centre r G (roster n D) k)
        (V5ShortScaleRAM.gridAt D k) L entry v z y → ColdAt r G F W anchor k v) :
    V5NativeShortQuery.Extract r G (roster n D) L (Layout.tape n D F) 260 W
      ((ReplayRewire.clock D n+3)+V5TightPathsRAM.Reader.cost n D) S pointReady
      (ReplayReady r G F W anchor) (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment) :=
  extract_region stableIndices stable_region r G F W L S anchor pointReady apart dim positive held provide

theorem extract_tracked {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (F W : ℕ) (L : V5NativeCallback.Layout) (S : Set ℕ) (anchor : ℕ → ℕ) (pointReady : Mem → Prop)
    (apart : limitCap D n < F) (dim : 2 ≤ D) (positive : ∀ e, 0 < r e)
    (held : ∀ j ∈ S, limitCap D n < j)
    (provide : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ entry v z y,
      pointReady entry → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v →
      V5NativeShortPoint.IntegerCenterResult G id (centre r G (roster n D) k)
        (V5ShortScaleRAM.gridAt D k) L entry v z y → TrackedCold r G F W anchor k v) :
    V5NativeShortQuery.Extract r G (roster n D) L (Layout.tape n D F) 260 W
      ((ReplayRewire.clock D n+3)+V5TightPathsRAM.Reader.cost n D) S pointReady
      (ReplayReadyTracked r G F W anchor) (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment) := by
  apply extract_region trackedIndices tracked_region r G F W L S anchor pointReady apart dim positive held
  intro k hk entry v z y point snap done
  have result := provide k hk entry v z y point snap done
  exact { result.cold with geometry := cold_geometry r G F W anchor k v result }

theorem extract {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (F m W : ℕ) (L : V5NativeCallback.Layout) (anchor : ℕ → ℕ) (pointReady : Mem → Prop)
    (apart : limitCap D n < F) (dim : 2 ≤ D) (positive : ∀ e, 0 < r e)
    (provide : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ entry v z y,
      pointReady entry → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v →
      V5NativeShortPoint.IntegerCenterResult G id (centre r G (roster n D) k)
        (V5ShortScaleRAM.gridAt D k) L entry v z y → ColdAt r G F W anchor k v) :
    V5NativeShortQuery.Extract r G (roster n D) L (Layout.tape n D F) 260 W
      ((ReplayRewire.clock D n+3)+V5TightPathsRAM.Reader.cost n D) (stableScalars F D n m) pointReady
      (ReplayReady r G F W anchor) (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment) :=
  extract_high r G F W L _ anchor pointReady apart dim positive (stability (m := m) apart).1 provide

end EF1FPO.V5ReplayPairRAM.TrialReplay
