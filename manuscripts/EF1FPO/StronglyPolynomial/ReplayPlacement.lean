import EF1FPO.StronglyPolynomial.ReplayReceipt
import EF1FPO.StronglyPolynomial.ReplaySetupBridge
import EF1FPO.StronglyPolynomial.ReplayLiveWidth
import EF1FPO.StronglyPolynomial.RuntimeWorkspace

/-! The shared replay and packing suppliers use the same concrete tape for the
strict and powered solvers. -/

set_option autoImplicit false
namespace EF1FPO.V5ReplayPairRAM.TrialReplay

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeShortQuery (System Roster source centre Snap capM)
open V5EllipsoidNativeSearch (ports horizon limit)
open V5ReplayRosterRAM (serviceSlots)
open V5NativeSearchSetup (layout head base)
open EF1FPO.StronglyPolynomial
open RuntimeWorkspace (limitCap stableScalars stableIndices stableIndexList stability)

abbrev roster (n D : ℕ) := V5TightPathsRAM.Reader.roster n D

def searchBase (D n : ℕ) : ℕ := base D (capM n) n (limit D (capM n))

abbrev StateFor {n D : ℕ} (I : Set ℕ) (r : Fin D → ℚ) (G : System n D) (anchor : ℕ → ℕ) (k : ℕ) (u : Mem) :=
  Geometry r G (layout D) (searchBase D n) (limitCap D n) k I anchor u

abbrev State {n D : ℕ} := @StateFor n D stableIndices

structure ReadyAtFor {n D : ℕ} (I : Set ℕ) (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (anchor : ℕ → ℕ) (k : ℕ) (u : Mem) : Prop where
  bases : bases.At (Layout.tape n D F) u
  stored : Stored (atTape (Layout.tape n D F) (layout D).a (layout D).c) r
    (centre r G (roster n D) k) u
  flag : u.data 310 = 0
  geometry : StateFor I r G anchor k u
  wide : ∃ H Q K, Width r (centre r G (roster n D) k) (capM n) H Q K W

abbrev ReadyAt {n D : ℕ} := @ReadyAtFor n D stableIndices

def ReplayReadyFor {n D : ℕ} (I : Set ℕ) (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (anchor : ℕ → ℕ) (u : Mem) : Prop :=
  ∃ k, u.index V5NativeShortQuery.snapIter = k ∧ ReadyAtFor I r G F W anchor k u

abbrev ReplayReady {n D : ℕ} := @ReplayReadyFor n D stableIndices

def trackedIndices : Set ℕ := stableIndices ∪ {686,688}

abbrev ReplayReadyTracked {n D : ℕ} := @ReplayReadyFor n D trackedIndices

def IndexRegion (I : Set ℕ) : Prop := ∀ j ∈ I,
  (j < 141 ∨ 232 ≤ j) ∧ (j < 260 ∨ 279 < j) ∧ j < 1024 ∧ j ≠ 84 ∧ j ≠ 608 ∧
    (j < 620 ∨ 659 < j) ∧ j ≠ 89 ∧ j ≠ 348 ∧ j ≠ 350

theorem stable_region : IndexRegion stableIndices := by
  intro j hj
  let keep (i : ℕ) := decide ((i < 141 ∨ 232 ≤ i) ∧ (i < 260 ∨ 279 < i) ∧
    i < 1024 ∧ i ≠ 84 ∧ i ≠ 608 ∧ (i < 620 ∨ 659 < i) ∧ i ≠ 89 ∧ i ≠ 348 ∧ i ≠ 350)
  exact of_decide_eq_true (List.all_eq_true.mp (by decide : stableIndexList.all keep = true) j hj)

theorem tracked_region : IndexRegion trackedIndices := by
  intro j hj
  rcases hj with stable | watch
  · exact stable_region j stable
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at watch
    rcases watch with rfl | rfl <;> decide

theorem status_safe (n D F : ℕ) (large : 1024 ≤ F) :
    V5NativeShortQuery.StatusSafe (Layout.tape n D F) 260 := by
  intro p
  have nope (j : ℕ) (hj : j < 260) : j ∉ (Layout.tape n D F).static 260 p := by
    intro he
    rcases Layout.static_cases n D F p he with (rfl|rfl|rfl) | ⟨lo,_⟩ | ⟨b,i,k,rfl⟩
    · omega
    · omega
    · omega
    · omega
    · unfold head at hj
      omega
  exact ⟨nope _ (by decide),nope _ (by decide),nope _ (by decide)⟩

private theorem index_safe (n D F : ℕ) (large : 1024 ≤ F) (j : ℕ)
    (outside : j < 260 ∨ 278 < j) (below : j < 1024) :
    j ∉ indices (Layout.tape n D F) ∪ serviceSlots 260 := by
  intro h
  rcases h with (l|l) | service
  · rcases Layout.writes_cases n D F l with direct | ⟨i,e⟩
    · have b := Layout.direct_limits direct
      omega
    · rw [e] at below
      unfold head at below
      omega
  · rcases Layout.writes_cases n D F l with direct | ⟨i,e⟩
    · have b := Layout.direct_limits direct
      omega
    · rw [e] at below
      unfold head at below
      omega
  · simp [serviceSlots] at service
    omega

theorem stable_range (j : ℕ) (hj : j ∈ stableIndices) : (j < 260 ∨ 278 < j) ∧ j < 1024 := by
  let keep (i : ℕ) := decide ((i < 260 ∨ 278 < i) ∧ i < 1024)
  exact of_decide_eq_true (List.all_eq_true.mp (by decide : stableIndexList.all keep = true) j hj)

private theorem pack_region (I : Set ℕ) (eligible : IndexRegion I) : Disjoint TrialPacking.scratch I := by
  apply Set.disjoint_left.mpr
  intro j h hj
  have ok := (eligible _ hj).2.2.2.2.2.2
  simp [TrialPacking.scratch,ports] at h
  omega

private theorem pack_tape (n D F : ℕ) (large : 1024 ≤ F) (p : V5Exact.Paths n D) :
    Disjoint TrialPacking.scratch ((Layout.tape n D F).static 260 p) := by
  apply Set.disjoint_left.mpr
  intro j js path
  simp [TrialPacking.scratch,ports] at js
  rcases Layout.static_cases n D F p path with h | ⟨lo,_⟩ | ⟨b,i,k,e⟩
  · omega
  · omega
  · unfold head at e
    omega

theorem placement_region {n D : ℕ} (I : Set ℕ) (eligible : IndexRegion I) (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (S : Set ℕ) (anchor : ℕ → ℕ) (apart : limitCap D n < F) (positive : ∀ i, 0 < r i)
    (above : ∀ j ∈ S, limitCap D n < j) :
    Placement r G (Layout.tape n D F) (layout D).a (layout D).c (cost D (capM n)) W
      S (ReplayReadyFor I r G F W anchor) (StateFor I r G anchor) := by
  let a := (layout D).a
  let c := (layout D).c
  let tape := Layout.tape n D F
  have envelope : 1024≤a ∧ a+D≤limitCap D n := by
    unfold a layout limitCap V5NativeSearchSetup.cap base V5NativeSearchSetup.matrixOrigin
    simp only [layout,V5NativeSearchSetup.matrixOrigin]
    omega
  have hF : 1024≤F := by omega
  have separation : a+D≤F := by omega
  have protect (i : ℕ) (h : i ≤ 71 ∨ (320 ≤ i ∧ i ≤ 346) ∨ i ∈ I) :
      i ∉ indices tape ∪ serviceSlots 260 := by
    rcases h with h | h | h
    · exact index_safe n D F hF i (.inl (by omega)) (by omega)
    · exact index_safe n D F hF i (.inr (by omega)) (by omega)
    · have a := eligible i h
      exact index_safe n D F hF i (a.2.1.imp_right (by omega)) a.2.2.1
  refine ⟨positive,Layout.pair_valid n D F separation,Layout.pair_disjoint n D F separation,
    geometry_frame r G (layout D) (searchBase D n) (limitCap D n) I anchor tape protect,
    ?_,le_rfl,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro j hj hs
    have q : limitCap D n < j := above _ hs
    change ¬ ((j < 300 ∨ 310 < j) ∧ (j < a ∨ a+D ≤ j)) at hj
    exact hj ⟨.inr (by omega),.inr (by omega)⟩
  · exact ⟨index_safe n D F hF _ (.inl (by decide)) (by decide),
      index_safe n D F hF _ (.inl (by decide)) (by decide)⟩
  · refine ⟨index_safe n D F hF _ (.inr (by decide)) (by decide),?_⟩
    intro side
    cases side <;> exact index_safe n D F hF _ (.inr (by decide)) (by decide)
  · intro k hk u safe snap res ready
    obtain ⟨j,hj,one⟩ := ready
    have id : k=j := snap.1.symm.trans hj
    have here : ReadyAtFor I r G F W anchor k u := id.symm ▸ one
    let p := pathSource r G k
    have paths : ∀ i, (p i).length ≤ n :=
      (V5TightPaths.packet (roster n D) (centre r G (roster n D) k)
        (V5NativeShortQuery.point G (centre r G (roster n D) k))).2
    exact ⟨here.bases,Layout.roster_layout n D F hF p paths,here.stored,here.flag,here.geometry,here.wide⟩

theorem placement_high {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (S : Set ℕ) (anchor : ℕ → ℕ) (apart : limitCap D n < F) (positive : ∀ i, 0 < r i)
    (above : ∀ j ∈ S, limitCap D n < j) :
    Placement r G (Layout.tape n D F) (layout D).a (layout D).c (cost D (capM n)) W
      S (ReplayReady r G F W anchor) (State r G anchor) :=
  placement_region stableIndices stable_region r G F W S anchor apart positive above

theorem placement {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F m W : ℕ)
    (anchor : ℕ → ℕ) (apart : limitCap D n < F) (positive : ∀ i, 0 < r i) :
    Placement r G (Layout.tape n D F) (layout D).a (layout D).c (cost D (capM n)) W
      (stableScalars F D n m) (ReplayReady r G F W anchor) (State r G anchor) :=
  placement_high r G F W _ anchor apart positive (stability (m:=m) apart).1

theorem replay_index_for {n D : ℕ} (I : Set ℕ) (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (anchor : ℕ → ℕ) (u : Mem) (ready : ReplayReadyFor I r G F W anchor u)
    (j : ℕ) (hj : j ∈ I) (lo : 72 ≤ j) :
    u.index j = anchor j := by
  obtain ⟨_,_,here⟩ := ready
  have e := Boot.ops_spec (fun _ : ℚ => True) ShortPacking.restoreOps u (fun _ => trivial)
  have static : (Boot.program ShortPacking.restoreOps).indexWritesBelow 72 = true := by decide
  exact (e.index_frame static lo).symm.trans (here.geometry.held _ hj)

theorem replay_index {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (anchor : ℕ → ℕ) (u : Mem) (ready : ReplayReady r G F W anchor u)
    (j : ℕ) (hj : j ∈ stableIndices) (lo : 72 ≤ j) :
    u.index j = anchor j :=
  replay_index_for stableIndices r G F W anchor u ready j hj lo

theorem replay_index_tracked {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (anchor : ℕ → ℕ) (u : Mem) (ready : ReplayReadyTracked r G F W anchor u)
    (j : ℕ) (hj : j=686 ∨ j=688) :
    u.index j = anchor j :=
  replay_index_for trackedIndices r G F W anchor u ready j (.inr hj) (by omega)

theorem native_services_region {n D : ℕ} (I : Set ℕ) (eligible : IndexRegion I) (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (S : Set ℕ) (anchor : ℕ → ℕ) (resident : Mem → Prop)
    (apart : limitCap D n < F) (positive : ∀ i, 0 < r i)
    (above : ∀ j ∈ S, limitCap D n < j)
    (home : ∀ u, resident u → ∀ j ∈ I, anchor j = u.index j) :
    ∃ spec : V5NativeShortQuery.RosterService r G (roster n D) (Layout.tape n D F) bases 260 W
        (cost D (capM n)) S (ReplayReadyFor I r G F W anchor) service,
      V5NativeShortQuery.Pack r G (roster n D) (layout D) (Layout.tape n D F) 260
        (searchBase D n) (limitCap D n) W (12*limitCap D n+120)
        S I resident spec.Select TrialPacking.fragment := by
  obtain ⟨spec,select⟩ := adapt r G (Layout.tape n D F) (layout D).a (layout D).c
    (cost D (capM n)) W S (ReplayReadyFor I r G F W anchor)
    (StateFor I r G anchor) (placement_region I eligible r G F W S anchor apart positive above)
  refine ⟨spec,?_⟩
  rw [select]
  have large : 1024 ≤ F := by
    unfold limitCap V5NativeSearchSetup.cap base at apart
    simp only [layout,V5NativeSearchSetup.matrixOrigin] at apart
    omega
  exact pack_from_replay r G (layout D) (Layout.tape n D F) I S anchor
    (searchBase D n) (limitCap D n) resident positive (Layout.tape_static_high n D F large) home
    above (pack_region I eligible) (pack_tape n D F large)
    (fun k => by
      have q : ratBits (0:ℚ) ≤ 4 := by decide
      apply q.trans
      unfold V5EllipsoidStepRAM.width V5EllipsoidMatrix.width
      omega)

theorem native_services_high {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (S : Set ℕ) (anchor : ℕ → ℕ) (resident : Mem → Prop)
    (apart : limitCap D n < F) (positive : ∀ i, 0 < r i)
    (above : ∀ j ∈ S, limitCap D n < j)
    (home : ∀ u, resident u → ∀ j ∈ stableIndices, anchor j = u.index j) :
    ∃ spec : V5NativeShortQuery.RosterService r G (roster n D) (Layout.tape n D F) bases 260 W
        (cost D (capM n)) S (ReplayReady r G F W anchor) service,
      V5NativeShortQuery.Pack r G (roster n D) (layout D) (Layout.tape n D F) 260
        (searchBase D n) (limitCap D n) W (12*limitCap D n+120)
        S stableIndices resident spec.Select TrialPacking.fragment :=
  native_services_region stableIndices stable_region r G F W S anchor resident apart positive above home

theorem native_services_tracked {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F W : ℕ)
    (S : Set ℕ) (anchor : ℕ → ℕ) (resident : Mem → Prop)
    (apart : limitCap D n < F) (positive : ∀ i, 0 < r i)
    (above : ∀ j ∈ S, limitCap D n < j)
    (home : ∀ u, resident u → ∀ j ∈ trackedIndices, anchor j = u.index j) :
    ∃ spec : V5NativeShortQuery.RosterService r G (roster n D) (Layout.tape n D F) bases 260 W
        (cost D (capM n)) S (ReplayReadyTracked r G F W anchor) service,
      V5NativeShortQuery.Pack r G (roster n D) (layout D) (Layout.tape n D F) 260
        (searchBase D n) (limitCap D n) W (12*limitCap D n+120)
        S trackedIndices resident spec.Select TrialPacking.fragment :=
  native_services_region trackedIndices tracked_region r G F W S anchor resident apart positive above home

theorem native_services {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (F m W : ℕ)
    (anchor : ℕ → ℕ) (resident : Mem → Prop)
    (apart : limitCap D n < F) (positive : ∀ i, 0 < r i)
    (home : ∀ u, resident u → ∀ j ∈ stableIndices, anchor j = u.index j) :
    ∃ spec : V5NativeShortQuery.RosterService r G (roster n D) (Layout.tape n D F) bases 260 W
        (cost D (capM n)) (stableScalars F D n m) (ReplayReady r G F W anchor) service,
      V5NativeShortQuery.Pack r G (roster n D) (layout D) (Layout.tape n D F) 260
        (searchBase D n) (limitCap D n) W (12*limitCap D n+120)
        (stableScalars F D n m) stableIndices resident spec.Select TrialPacking.fragment :=
  native_services_high r G F W _ anchor resident apart positive (stability (m:=m) apart).1 home

end EF1FPO.V5ReplayPairRAM.TrialReplay
