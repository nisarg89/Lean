import EF1FPO.StronglyPolynomial.NativeShortPoint
import EF1FPO.StronglyPolynomial.TightPaths
import EF1FPO.StronglyPolynomial.ReplayRosterRAM
import EF1FPO.StronglyPolynomial.EllipsoidNativeSearch

/-! Reuse gate: `V5NativeShortPoint.fromCenterInteger` is the concrete scaled
point computation. `V5TightPaths.packet_greatest` and `V5Exact.recordedTrial_spec`
certify the selected pure paths; `V5ReplayRosterRAM.fragment_correct` and
`schedule_rows` certify the actual ordered-pair roster, and
`V5ExactSearch.firstCut_sound` supplies the cut sign/nonzero theorem. Missing
native pieces are expressed below as narrow setup, tight-emission, pair service,
and packing contracts. No cutoff row mathematics is duplicated.
Dependencies: rational greatest + scale-invariant tie test → candidate;
control save + setup → scaled point → exact path selection → roster →
first mismatch → packing + control restore → ShortTrial. -/

namespace EF1FPO.V5NativeShortQuery

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape OracleSpec
open V5EllipsoidLoopRAM (Active Frame)
open V5NativeGridCodec (CodecSafe WidthPredicate)
open V5EllipsoidNativeSearch (ports Ready Cut ResidentShortTrial)
open V5ReplayRosterRAM (Tape Resident)

abbrev Mem := Memory ℚ
abbrev Paths := V5Exact.Paths
abbrev Roster (n D : ℕ) := V5TightPaths.Roster n (Fin D)
abbrev System (n D : ℕ) := V5Trial.System (Fin n) (Fin D)
abbrev Payload (n D : ℕ) := V5Exact.Trial n D (V5Exact.recordCap n D)
abbrev Normal (D : ℕ) := Fin D → ℤ
abbrev capM (n : ℕ) := 2*n+2

theorem rational_greatest {n D : ℕ} (G : System n D) (q : Fin D → ℚ) :
    ∃ y : Fin n → ℚ, G.Greatest (fun e => (q e : ℝ)) (fun i => (y i : ℝ)) := by
  classical
  let c : Fin D → ℝ := fun e => (q e : ℝ)
  obtain ⟨x,hx,_,path⟩ := G.greatest_paths c
  have val (i : Fin n) : ∃ y : ℚ, (y:ℝ)=x i := by
    let P := G.policy c x
    obtain ⟨p,_,_,hp⟩ := (path i).1
    refine ⟨((P.pathCosts p).map q).sum,?_⟩
    rw [Rat.cast_list_sum,List.map_map,Function.comp_def,(P.pathCosts_spec p c).2]
    exact hp
  choose y hy using val
  exact ⟨y,by simpa only [hy] using hx⟩

noncomputable def point {n D : ℕ} (G : System n D) (q : Fin D → ℚ) : Fin n → ℚ :=
  Classical.choose (rational_greatest G q)

noncomputable def candidate {n D : ℕ} (G : System n D) (R : Roster n D) : V5Exact.CandidateSource n D :=
  fun q _ => V5TightPaths.packet R q (point G q)

noncomputable def source {n D : ℕ} (G : System n D) (R : Roster n D) :
    V5Exact.TrialSource n D (V5Exact.recordCap n D) := V5Exact.recordedTrial (candidate G R)

noncomputable def paths {n D : ℕ} (G : System n D) (R : Roster n D) (q : Fin D → ℚ) : Paths n D :=
  (V5TightPaths.packet R q (point G q)).1

noncomputable def centre {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D) (k : ℕ) : Fin D → ℚ :=
  (V5SignSearch.searchState (V5ExactSearch.query r (source G R)) k).2

def first {n D : ℕ} (r q : Fin D → ℚ) (p : Paths n D) : Option (Normal D) :=
  V5ExactSearch.firstCut r q (V5Exact.record p)

def shape {n D : ℕ} (r q : Fin D → ℚ) (_p : Paths n D) (Select : Option (Normal D) → Mem → Prop)
    (pre : List (V5ReplayRosterRAM.Event D)) (m : Mem) : Prop :=
  Select (V5ExactSearch.firstCut r q (pre.map (fun uv => V5Replay.comparison uv.1 uv.2))) m

def snapIter : ℕ := 110
def snapStop : ℕ := 112

def Snap (N k : ℕ) (m : Mem) : Prop := m.index snapIter=k ∧ m.index snapStop=N

def saved (m : Mem) : Mem :=
  (m.putIndex snapIter (m.index ports.iter)).putIndex snapStop (m.index ports.stop)

def restored (m : Mem) : Mem :=
  ((m.putIndex ports.iter (m.index snapIter)).putIndex ports.stop (m.index snapStop)).putIndex ports.zero 0

def saveControl : Fragment := .ofBlock (.straight [.addrCopy snapIter ports.iter, .addrCopy snapStop ports.stop])
def restoreControl : Fragment := .ofBlock (.straight
  [.addrCopy ports.iter snapIter, .addrCopy ports.stop snapStop, .addrConst ports.zero 0])

def fragment (p : BitProgram) (bases : V5ReplayRosterRAM.RuntimePorts) (a : ℕ) (service : Block)
    (prep row tight pack : Fragment) : Fragment :=
  .seq saveControl (.seq prep (.seq (V5NativeShortPoint.integerFragment p row)
    (.seq tight (.seq (V5ReplayRosterRAM.runtimeFragment bases a service) (.seq pack restoreControl)))))

noncomputable def budget (A d n D k : ℕ) : ℕ :=
  let C := V5ShortScaleRAM.scale D k (V5ShortScaleRAM.gridAt D k)
  A*(n+V5TrialDriver.biasBits n C+V5TrialDriver.outputBits C+1)^d

structure PointEntry {n D : ℕ} (q : Fin D → ℚ) (L : V5NativeCallback.Layout) (k B W : ℕ)
    (S : Set ℕ) (m u : Mem) : Prop where
  workspace : V5NativeShortPoint.Workspace L u n B
  saveCosts : L.saved 82
  saveIter : L.saved snapIter
  saveStop : L.saved snapStop
  costRoom : u.index 82+D ≤ L.send
  scale : V5ShortScaleRAM.Entry q u k (V5ShortScaleRAM.gridAt D k) n
  wide : V5NativeShortPoint.integerWidth D k (V5ShortScaleRAM.gridAt D k) n B ≤ W
  hold : ∀ i ∈ S, L.dataLo ≤ i ∧ i < L.send ∧ i ≠ 64 ∧ V5ShortScaleRAM.Outside (u.index 82) D i
  scalarFrame : ∀ i ∈ S, u.data i=m.data i
  controls : Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k u

def Prepare {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (L : V5NativeCallback.Layout) (A d W T : ℕ) (S : Set ℕ)
    (resident pointReady : Mem → Prop) (prep : Fragment) : Prop :=
  ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ m,
    Active ports (V5EllipsoidNativeSearch.horizon D (capM n)) k m → Ready r (source G R) geo k m →
    resident m → CodecSafe W m → ∃ u, prep.Run (WidthPredicate W) (saved m) T u ∧
      PointEntry (n := n) (centre r G R k) L k (budget A d n D k) W S m u ∧ pointReady u

noncomputable def Rows {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (L : V5NativeCallback.Layout) (A d W factor : ℕ) (S : Set ℕ) (pointReady : Mem → Prop) (row : Fragment) : Prop :=
  ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ m u,
    PointEntry (n := n) (centre r G R k) L k (budget A d n D k) W S m u → pointReady u →
    let pow := V5ShortScaleRAM.gridAt D k
    let C := V5ShortScaleRAM.scale D k pow
    ∀ v z, V5ShortScaleRAM.Output z u v k pow n →
      (∀ i, (2:ℚ)^pow*centre r G R k i=(z i:ℚ)) →
      V5BoundedNativeTrial.BoundedRows
        (V5TrialDriver.replyGrid (V5NativeShortPoint.rationalMap G z) C (V5TrialDriver.biasBits n C))
        row (budget A d n D k) W L v factor

structure Extract {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (L : V5NativeCallback.Layout) (tape : Tape n D) (a W T : ℕ) (S : Set ℕ) (pointReady replayReady : Mem → Prop) (tight : Fragment) : Prop where
  run : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ entry v z y,
    pointReady entry → CodecSafe W v → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v →
    V5NativeShortPoint.IntegerCenterResult G id (centre r G R k) (V5ShortScaleRAM.gridAt D k) L entry v z y →
    ∃ u, tight.Run (WidthPredicate W) v T u ∧ Resident tape a (V5TightPaths.packet R z y).1 u ∧
      (∀ i ∈ S, u.data i=v.data i) ∧ Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k u ∧ replayReady u

structure RosterService {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (tape : Tape n D) (bases : V5ReplayRosterRAM.RuntimePorts) (a W B : ℕ) (S : Set ℕ)
    (replayReady : Mem → Prop) (service : Block) where
  Select : ℕ → Option (Normal D) → Mem → Prop
  frame : snapIter ∉ tape.writes a false ∪ tape.writes a true ∪ V5ReplayRosterRAM.serviceSlots a ∧
    snapStop ∉ tape.writes a false ∪ tape.writes a true ∪ V5ReplayRosterRAM.serviceSlots a
  basesProtected : bases.Protected (tape.writes a false ∪ tape.writes a true ∪ V5ReplayRosterRAM.serviceSlots a)
  enter : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ u,
    CodecSafe W u → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k u →
    Resident tape a (paths G R (centre r G R k)) u → replayReady u →
    bases.At tape u ∧ V5ReplayRosterRAM.Layout tape a (paths G R (centre r G R k)) ∧
    shape r (centre r G R k) (paths G R (centre r G R k)) (Select k) [] u ∧
    V5ReplayRosterRAM.Stable tape a (shape r (centre r G R k) (paths G R (centre r G R k)) (Select k)) ∧
    V5ReplayRosterRAM.PairService tape a (paths G R (centre r G R k)) service (WidthPredicate W) B Sᶜ
      (shape r (centre r G R k) (paths G R (centre r G R k)) (Select k))

noncomputable def Packed {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap k : ℕ) (u : Mem) : Prop :=
  match first r (centre r G R k) (paths G R (centre r G R k)) with
  | none => u.index ports.reply = 1
  | some cut => u.index ports.reply=0 ∧ Ready r (source G R) geo k u ∧
      (∀ i, V5EllipsoidStepRAM.normal D geo u i = ((-cut) i : ℚ)) ∧
      (∀ i ≤ V5EllipsoidNativeSearch.indexCap, u.index i ≤ base) ∧
      (∀ i ≤ cap, ratBits (u.data i) ≤ V5EllipsoidStepRAM.width D (capM n) k)

def Pack {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (tape : Tape n D) (a base cap W T : ℕ) (S I : Set ℕ)
    (resident : Mem → Prop) (Select : ℕ → Option (Normal D) → Mem → Prop) (pack : Fragment) : Prop :=
  ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ m u,
    Active ports (V5EllipsoidNativeSearch.horizon D (capM n)) k m → Ready r (source G R) geo k m →
    resident m → CodecSafe W u → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k u →
    (∀ i ∈ S, u.data i=m.data i) → Resident tape a (paths G R (centre r G R k)) u →
    Select k (first r (centre r G R k) (paths G R (centre r G R k))) u →
    ∃ v, pack.Run (WidthPredicate W) u T v ∧ Frame S I m v ∧
      Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v ∧ Packed r G R geo base cap k v ∧
      Resident tape a (paths G R (centre r G R k)) v

def StatusSafe {n D : ℕ} (tape : Tape n D) (a : ℕ) : Prop :=
  ∀ p : Paths n D, ports.iter ∉ tape.static a p ∧ ports.stop ∉ tape.static a p ∧ ports.zero ∉ tape.static a p

def Hit {n D : ℕ} (tape : Tape n D) (a : ℕ) (y : Payload n D) (m : Mem) : Prop :=
  Resident tape a y.paths m

private theorem point_greatest {n D : ℕ} (G : System n D) (q : Fin D → ℚ) :
    G.Greatest (fun e => (q e:ℝ)) (fun i => (point G q i:ℝ)) :=
  Classical.choose_spec (rational_greatest G q)

theorem source_spec {n D : ℕ} (G : System n D) (R : Roster n D) (cover : V5TightPaths.Covers R G) :
    V5Exact.TrialSpec G (source G R) := by
  apply V5Exact.recordedTrial_spec
  intro q hq
  exact V5TightPaths.packet_greatest R G cover q (point G q) (point_greatest G q)

private theorem packet_congr {n D : ℕ} {X Y : Type} [Add X] [Add Y] [DecidableEq X] [DecidableEq Y]
    (R : Roster n D) (c : Fin D → X) (x : Fin n → X) (d : Fin D → Y) (y : Fin n → Y)
    (test : ∀ (i : Fin n) (l : V5Trial.Leaf (Fin n) (Fin D)), l.eval c x = x i ↔ l.eval d y = y i) :
    (V5TightPaths.packet R c x).1 = (V5TightPaths.packet R d y).1 := by
  have step (t : V5TightPaths.Table n (Fin D)) (i : Fin n) :
      V5TightPaths.advance R c x t i = V5TightPaths.advance R d y t i := by
    have he : V5TightPaths.candidate c x t i = V5TightPaths.candidate d y t i := by
      funext l
      simp only [V5TightPaths.candidate,test i l]
    cases h : t.get i <;> simp [V5TightPaths.advance,h,he]
  have advance (t : V5TightPaths.Table n (Fin D)) :
      V5TightPaths.advance R c x t = V5TightPaths.advance R d y t := funext (step t)
  have rounds (k : ℕ) : V5TightPaths.rounds R c x k = V5TightPaths.rounds R d y k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [V5TightPaths.rounds,ih,advance]
  simp only [V5TightPaths.packet,V5TightPaths.names,rounds]

theorem paths_scaled {n D : ℕ} (G : System n D) (R : Roster n D) (q : Fin D → ℚ)
    (z : Fin D → ℤ) (y : GridNumerator n) (pow : ℕ)
    (costs : ∀ e, (2 : ℚ)^pow*q e=(z e:ℚ))
    (greatest : V5TrialDriver.Greatest (V5NativeShortPoint.realMap G z) y) :
    (V5TightPaths.packet R z y).1=paths G R q := by
  let d : ℚ := (2:ℚ)^pow
  have dn : d ≠ 0 := pow_ne_zero _ (by decide)
  have qc (e : Fin D) : V5NativeShortPoint.divided pow z e = q e := by
    unfold V5NativeShortPoint.divided
    rw [← costs]
    exact mul_div_cancel_left₀ _ dn
  have hy := V5NativeShortPoint.greatest_divided G z y pow greatest
  rw [show (fun e => (V5NativeShortPoint.divided pow z e:ℝ)) = (fun e => (q e:ℝ)) by
    funext e; rw [qc]] at hy
  have hp := point_greatest G q
  have hsame : (fun i => (V5NativeShortPoint.divided pow y i : ℝ)) = (fun i => (point G q i : ℝ)) :=
    le_antisymm (hp.2 _ hy.1) (hy.2 _ hp.1)
  have yi (i : Fin n) : d*point G q i = (y i : ℚ) := by
    have ve : V5NativeShortPoint.divided pow y i=point G q i := by exact_mod_cast congrFun hsame i
    rw [← ve]
    exact mul_div_cancel₀ _ dn
  apply packet_congr R z y q (point G q)
  intro i l
  have reversed (a : Fin D) : (z a : ℚ) = d * q a := (costs a).symm
  have hleaf : ((l.eval z y : ℤ) : ℚ) = d*l.eval q (point G q) := by
    cases l with
    | mk t a =>
      cases t <;> simp only [V5Trial.Leaf.eval, Option.elim_none, Option.elim_some, Int.cast_add, mul_add, reversed a, yi]
  constructor
  · intro h
    apply mul_left_cancel₀ dn
    rw [← hleaf,yi,h]
  · intro h
    apply Int.cast_injective (α := ℚ)
    calc
      ((l.eval z y : ℤ) : ℚ) = d * l.eval q (point G q) := hleaf
      _ = d * point G q i := congrArg (d * ·) h
      _ = (y i : ℚ) := yi i

theorem save_correct (m : Mem) (W : ℕ) (safe : CodecSafe W m) :
    saveControl.Run (WidthPredicate W) m 2 (saved m) := by
  let u := m.putIndex snapIter (m.index ports.iter)
  have e₁ : Block.Eval (CodecSafe W) (.op (.addrCopy snapIter ports.iter)) m 1 u :=
    .op_addrCopy _ _ _ safe safe
  have eq : u.index ports.stop = m.index ports.stop := by simp [u,ports,snapIter]
  have e₂ : Block.Eval (CodecSafe W) (.op (.addrCopy snapStop ports.stop)) u 1 (saved m) := by
    have step := Block.Eval.op_addrCopy u snapStop ports.stop e₁.safe_end e₁.safe_end
    rw [eq] at step
    exact step
  exact Fragment.Run.ofBlock (e₁.seq (e₂.seq (.skip e₂.safe_end)))

theorem restore_correct (m : Mem) (W : ℕ) (safe : CodecSafe W m) :
    restoreControl.Run (WidthPredicate W) m 3 (restored m) := by
  let u := m.putIndex ports.iter (m.index snapIter)
  let v := u.putIndex ports.stop (m.index snapStop)
  have e₁ : Block.Eval (CodecSafe W) (.op (.addrCopy ports.iter snapIter)) m 1 u :=
    .op_addrCopy _ _ _ safe safe
  have eq : u.index snapStop = m.index snapStop := by simp [u,ports,snapStop]
  have e₂ : Block.Eval (CodecSafe W) (.op (.addrCopy ports.stop snapStop)) u 1 v := by
    simpa only [eq] using Block.Eval.op_addrCopy u ports.stop snapStop e₁.safe_end e₁.safe_end
  have e₃ : Block.Eval (CodecSafe W) (.op (.addrConst ports.zero 0)) v 1 (restored m) :=
    .op_addrConst _ _ _ e₂.safe_end e₂.safe_end
  exact Fragment.Run.ofBlock (e₁.seq (e₂.seq (e₃.seq (.skip e₃.safe_end))))

theorem restored_active {N k : ℕ} {m : Mem} (h : Snap N k m) : Active ports N k (restored m) := by
  obtain ⟨hi,hs⟩ := h
  exact ⟨by simpa [restored,ports] using hi,by simpa [restored,ports] using hs,by simp [restored,ports]⟩

theorem other_index {m : Mem} {i : ℕ} (hi : i ≠ ports.iter) (hs : i ≠ ports.stop)
    (hz : i ≠ ports.zero) : (restored m).index i = m.index i := by simp [restored,hi,hs,hz]

theorem restored_frame {N k : ℕ} {m u : Mem} {S I : Set ℕ}
    (original : Active ports N k m) (snap : Snap N k u) (fr : Frame S I m u) : Frame S I m (restored u) := by
  have after := restored_active snap
  refine ⟨fr.scalar,?_⟩
  intro i h
  by_cases hi : i=ports.iter
  · subst i; exact after.iter.trans original.iter.symm
  by_cases hs : i=ports.stop
  · subst i; exact after.stop.trans original.stop.symm
  by_cases hz : i=ports.zero
  · subst i; exact after.zero.trans original.zero.symm
  exact (other_index hi hs hz).trans (fr.index i h)

private theorem low_index {m : Mem} {i : ℕ} (hi : i ≤ V5EllipsoidNativeSearch.indexCap) :
    (restored m).index i = m.index i := by
  unfold V5EllipsoidNativeSearch.indexCap at hi
  apply other_index <;> simp only [ports] <;> omega

theorem restored_cut {n D : ℕ} {r : Fin D → ℚ} {G : System n D} {R : Roster n D}
    {geo : V5EllipsoidNativeSearch.Layout} {base cap k : ℕ} {u : Mem} {a : Normal D}
    (h : Cut r (source G R) geo base cap k a u) : Cut r (source G R) geo base cap k a (restored u) := by
  refine ⟨⟨?_,h.1.2.1,h.1.2.2⟩,h.2.1,?_,h.2.2.2⟩
  · simpa [V5EllipsoidStepRAM.Addresses,restored,ports] using h.1.1
  · intro i hi
    rw [low_index hi]; exact h.2.2.1 i hi

private theorem resident_frame {n D : ℕ} {tape : Tape n D} {a : ℕ} {p : Paths n D} {m u : Mem}
    (res : Resident tape a p m) (keep : ∀ i ∈ tape.static a p, u.index i=m.index i) : Resident tape a p u := by
  have endC (side : Bool) : (V5ReplayRosterRAM.ports a side).coordEnd ∈ tape.static a p := by
    cases side <;> simp [V5ReplayRosterRAM.Tape.static,V5ReplayRosterRAM.ports,V5ReplayRosterRAM.left,V5ReplayRosterRAM.right]
  have endP : (V5ReplayRosterRAM.left a).primEnd ∈ tape.static a p := by simp [V5ReplayRosterRAM.Tape.static]
  refine ⟨(keep _ endP).trans res.pe,fun side => (keep _ (endC side)).trans (res.ce side),?_,?_,?_,?_,?_⟩
  · intro e
    exact (keep _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨e,rfl⟩))))).trans (res.primitives e)
  · intro side i
    exact (keep _ (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨side, ⟨i,rfl⟩⟩))))).trans (res.directory side i)
  · intro side i
    exact (keep _ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨side,Or.inl ⟨i,rfl⟩⟩)))).trans (res.base side i)
  · intro side i
    exact (keep _ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨side,Or.inr ⟨i,rfl⟩⟩)))).trans (res.length side i)
  · intro side i j hj
    exact (keep _ (Or.inr (Set.mem_iUnion.mpr ⟨side,Set.mem_iUnion.mpr ⟨i,⟨⟨j,hj⟩,rfl⟩⟩⟩))).trans (res.tail side i j hj)

theorem hit_restore {n D : ℕ} {tape : Tape n D} {a : ℕ} (free : StatusSafe tape a) {p : Paths n D} {m : Mem}
    (res : Resident tape a p m) : Resident tape a p ((restored m).putIndex ports.stop ((restored m).index ports.iter)) := by
  obtain ⟨hi,hs,hz⟩ := free p
  apply resident_frame res
  intro i mem
  have a : i ≠ ports.iter := fun e => hi (e ▸ mem)
  have b : i ≠ ports.stop := fun e => hs (e ▸ mem)
  have c : i ≠ ports.zero := fun e => hz (e ▸ mem)
  exact (Memory.putIndex_ne _ b _).trans (other_index a b c)

theorem query_first {n D : ℕ} (r q : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (hq : V5ExactSearch.ShortCenter (capM n) q) :
    V5ExactSearch.query r (source G R) q =
      match first r q (paths G R q) with
      | none => .inl ((source G R) q hq).1
      | some b => .inr b := by
  unfold V5ExactSearch.query V5ExactSearch.atCenter
  rw [dite_eq_left hq]
  rfl

instance fragment_fixedAccess (p : BitProgram) (bases : V5ReplayRosterRAM.RuntimePorts) (a : ℕ) (service : Block)
    (prep row tight pack : Fragment) [prep.FixedAccess] [row.FixedAccess] [tight.FixedAccess] [pack.FixedAccess] :
    (fragment p bases a service prep row tight pack).FixedAccess := by
  let s : saveControl.FixedAccess := by unfold saveControl; infer_instance
  let r : restoreControl.FixedAccess := by unfold restoreControl; infer_instance
  unfold fragment
  infer_instance

theorem shortTrial : ∃ (p : BitProgram) (A d : ℕ),
    ∀ {n D W factor Tp Tpoint Tt Bs Tk : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D),
    2 ≤ D → 0 < n → (∀ i, 0 < r i) →
    ∀ (geo : V5EllipsoidNativeSearch.Layout) (L : V5NativeCallback.Layout) (tape : Tape n D)
      (bases : V5ReplayRosterRAM.RuntimePorts) (a base cap : ℕ) (S I : Set ℕ)
      (resident pointReady replayReady : Mem → Prop) (service : Block) (prep row tight pack : Fragment),
    Prepare r G R geo L A d W Tp S resident pointReady prep →
    Rows r G R L A d W factor S pointReady row →
    (∀ k < V5EllipsoidNativeSearch.horizon D (capM n),
      V5NativeShortPoint.integerClock p factor D k (V5ShortScaleRAM.gridAt D k) n (budget A d n D k) ≤ Tpoint) →
    Extract r G R L tape a W Tt S pointReady replayReady tight →
    ∀ replay : RosterService r G R tape bases a W Bs S replayReady service,
    Pack r G R geo tape a base cap W Tk S I resident replay.Select pack → StatusSafe tape a →
    ResidentShortTrial r (source G R) geo base cap S I
      (2+(Tp+(Tpoint+(Tt+(V5ReplayRosterRAM.cost n D Bs+(Tk+3)))))) W resident
      (Hit tape a) (fragment p bases a service prep row tight pack) := by
  obtain ⟨p,A,d,pointDriver⟩ := V5NativeShortPoint.fromCenterInteger
  refine ⟨p,A,d,?_⟩
  intro n D W factor Tp Tpoint Tt Bs Tk r G R hD hn hr geo L tape bases a base cap S I resident pointReady replayReady service prep row tight pack
    prepare rows tpoint extract replay finish free
  refine ⟨?_⟩
  intro k hk m active ready short input safe
  let q := centre r G R k
  let candidates := paths G R q
  let pow := V5ShortScaleRAM.gridAt D k
  let P := WidthPredicate W
  let N := V5EllipsoidNativeSearch.horizon D (capM n)
  have sq : V5ExactSearch.ShortCenter (capM n) q := by rw [ready.2.2] at short; exact short
  have legal (x : Fin D → ℚ) (normal : Normal D) (h : V5ExactSearch.query r (source G R) x=.inr normal) :
      V5SignSearch.Failed r (capM n) x normal := V5ExactSearch.query_sound r hr _ x normal h
  have hg : V5ShortScaleRAM.OnGrid pow q := V5ShortScaleRAM.sign_grid (V5ExactSearch.query r (source G R)) k
  have hh (i : Fin D) : V5RamSize.Height (V5ShortScaleRAM.height D k) (q i) :=
    V5EllipsoidSqrtBounds.of_size ((V5ShortTrialEnvelope.sign_sizes hD r _ legal k).2 i)
  have save := save_correct m W safe
  obtain ⟨u,prepRun,entry,pointInput⟩ := prepare k hk m active ready input safe
  obtain ⟨v,z,y,pointRun,pv⟩ := pointDriver G id q hn L u entry.workspace entry.saveCosts entry.costRoom
    entry.scale hg hh prepRun.safe_end entry.wide (rows k hk m u entry pointInput)
  have pointBound := pointRun.mono (tpoint k hk)
  have holdV (i : ℕ) (hi : i ∈ S) : v.data i=m.data i := by
    obtain ⟨hl,hs,h64,ho⟩ := entry.hold i hi
    exact (pv.framedData i hl hs h64 ho).trans (entry.scalarFrame i hi)
  have snapV : Snap N k v := ⟨
    (pv.framedIndex snapIter entry.saveIter (by norm_num [snapIter,V5ShortScaleRAM.IndexScratch])).trans entry.controls.1,
    (pv.framedIndex snapStop entry.saveStop (by norm_num [snapStop,V5ShortScaleRAM.IndexScratch])).trans entry.controls.2⟩
  obtain ⟨t,tightRun,res,keepT,snapT,identified⟩ := extract.run k hk u v z y pointInput pointRun.safe_end snapV pv
  have pathEq := paths_scaled G R q z y pow pv.scaleCosts pv.greatest
  rw [pathEq] at res
  have lengths : ∀ i, (candidates i).length ≤ n := (candidate G R q sq).2
  obtain ⟨baseAt,scanLayout,hinit,hstable,hpair⟩ := replay.enter k hk t tightRun.safe_end snapT res identified
  obtain ⟨s,steps,hsteps,scanRun,scanned,resS,idxS,keepS⟩ := V5ReplayRosterRAM.runtimeFragment_correct
    bases tape a candidates service P Bs Sᶜ (shape r q candidates (replay.Select k)) t
    tightRun.safe_end scanLayout res lengths hinit hstable hpair baseAt replay.basesProtected
  have selected : replay.Select k (first r q candidates) s := by
    simpa only [shape,first,(V5ReplayRosterRAM.schedule_rows candidates).1] using scanned
  have snapS : Snap N k s := ⟨(idxS snapIter replay.frame.1).trans snapT.1,
    (idxS snapStop replay.frame.2).trans snapT.2⟩
  have holdS (i : ℕ) (hi : i ∈ S) : s.data i=m.data i :=
    (keepS i (by simpa using hi)).trans ((keepT i hi).trans (holdV i hi))
  obtain ⟨w,packRun,fr,snapW,pw,resW⟩ := finish k hk m s active ready input scanRun.safe_end snapS holdS resS selected
  let out := restored w
  have runOut : (fragment p bases a service prep row tight pack).Run P m
      (2+(Tp+(Tpoint+(Tt+(V5ReplayRosterRAM.cost n D Bs+(Tk+3)))))) out :=
    save.seq (prepRun.seq (pointBound.seq (tightRun.seq ((scanRun.mono hsteps).seq
      (packRun.seq (restore_correct w W packRun.safe_end))))))
  have activeOut := restored_active snapW
  have frameOut := restored_frame active snapW fr
  have qry := query_first r q G R sq
  have verdict : out.index ports.reply=w.index ports.reply := other_index (by decide) (by decide) (by decide)
  refine ⟨out,runOut,activeOut,frameOut,?_⟩
  cases h : first r q candidates with
  | none =>
    have tag : w.index ports.reply=1 := by simpa only [Packed, show first r (centre r G R k) (paths G R (centre r G R k)) = none from h] using pw
    have got : V5EllipsoidNativeSearch.signedAsk r (source G R) k = .inl ((source G R) q sq).1 := by
      change (V5ExactSearch.query r (source G R) q).map id Neg.neg = _
      rw [qry,h]
      rfl
    rw [got]
    exact ⟨verdict.trans tag,hit_restore free resW⟩
  | some b =>
    have got : V5EllipsoidNativeSearch.signedAsk r (source G R) k = .inr (-b) := by
      change (V5ExactSearch.query r (source G R) q).map id Neg.neg = _
      rw [qry,h]
      rfl
    have failed := V5ExactSearch.firstCut_sound r q hr _ (V5Exact.record_bounded candidates lengths) b h
    have nonzero : -b ≠ 0 := by
      intro e
      have z : b=0 := neg_eq_zero.mp e
      have bad := failed.2.1
      simp [z] at bad
    have packed : w.index ports.reply=0 ∧ Cut r (source G R) geo base cap k (-b) w := by
      simpa only [Packed,Cut, show first r (centre r G R k) (paths G R (centre r G R k)) = some b from h] using pw
    rw [got]
    exact ⟨verdict.trans packed.1,nonzero,restored_cut packed.2⟩

end EF1FPO.V5NativeShortQuery
