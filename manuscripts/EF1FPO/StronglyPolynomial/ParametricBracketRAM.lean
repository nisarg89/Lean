import EF1FPO.StronglyPolynomial.ParametricProbe
import EF1FPO.StronglyPolynomial.ParametricBracket
import OAI.Optimization.LinearProgramming.RAM.Array

/-! Native ordinary restarts for the bounded parametric bracket. -/
set_option autoImplicit false

namespace EF1FPO.V5ParametricBracketRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open V5ParametricBracket (Bracket Ordinary Response drive)
open V5RamSize (Height)

structure Layout where
  scalar : ℕ
  address : ℕ

def Layout.probe (L : Layout) : V5ParametricProbe.Layout := ⟨L.scalar⟩
def Layout.hi (L : Layout) : ℕ := L.scalar + 4
def Layout.query (L : Layout) : ℕ := L.scalar + 5
def Layout.captured (L : Layout) : ℕ := L.scalar + 6
def Layout.one (L : Layout) : ℕ := L.scalar + 7
def Layout.two (L : Layout) : ℕ := L.scalar + 8
def Layout.ordinal (L : Layout) : ℕ := L.address
def Layout.iter (L : Layout) : ℕ := L.address + 1
def Layout.limit (L : Layout) : ℕ := L.address + 2
def Layout.hasHi (L : Layout) : ℕ := L.address + 3
def Layout.capture (L : Layout) : ℕ := L.address + 4
def Layout.found (L : Layout) : ℕ := L.address + 5
def Layout.stop (L : Layout) : ℕ := L.address + 6
def Layout.zeroI (L : Layout) : ℕ := L.address + 7

abbrev Scratch := V5ParametricProbe.Scratch
abbrev Frame := V5ParametricProbe.Frame
abbrev Safe (W : ℕ) := Memory.AllData (fun q => RAM.ratBits q ≤ W)

def localData (L : Layout) (j : ℕ) : Prop := L.scalar ≤ j ∧ j < L.scalar+9
def localIndex (L : Layout) (j : ℕ) : Prop := L.address ≤ j ∧ j < L.address+8

def Away (L : Layout) (S : Scratch) : Prop :=
  (∀ j, localData L j → ¬S.data j) ∧ (∀ j, localIndex L j → ¬S.index j)

def dataWrites (L : Layout) (S : Scratch) (j : ℕ) : Prop := localData L j ∨ S.data j
def indexWrites (L : Layout) (S : Scratch) (j : ℕ) : Prop := localIndex L j ∨ S.index j
abbrev Preserved (L : Layout) (S : Scratch) := Frame (dataWrites L S) (indexWrites L S)

def oracleData (L : Layout) (S : Scratch) (j : ℕ) : Prop :=
  j = L.probe.verdict ∨ j = L.captured ∨ S.data j
def oracleIndex (L : Layout) (S : Scratch) (j : ℕ) : Prop := j = L.found ∨ S.index j

def Slot (L : Layout) (m : Memory ℚ) : Option ℕ → Prop
  | none => m.index L.capture = 0
  | some k => m.index L.capture = 1 ∧ m.index L.ordinal = k

def Report (L : Layout) (a : Response) (m : Memory ℚ) : Prop :=
  m.data L.probe.verdict = V5ParametricProbe.verdictScalar a.verdict ∧
  match a.next with
  | none => m.index L.found = 0
  | some r => m.index L.found = 1 ∧ m.data L.captured = r

/-- The supplied fragment is an ordinary complete restart on either mode. It
    can use its private scratch, never the bracket registers or immutable data. -/
def OracleRun (L : Layout) (S : Scratch) (W H : ℕ) (ordinary : Ordinary)
    (oracle : Fragment) (C : ℕ) (reference : Memory ℚ) : Prop :=
  ∀ (q : ℚ) (slot : Option ℕ) (s : Memory ℚ),
    0 < q → Height (2*H+2) q → s.data L.query = q → Slot L s slot →
    Safe W s → Preserved L S reference s →
    ∃ t, oracle.Run (fun x => ratBits x ≤ W) s C t ∧ Report L (ordinary q slot) t ∧
      Frame (oracleData L S) (oracleIndex L S) s t

structure OracleLaw (ordinary : Ordinary) (T : ℝ) (H : ℕ) : Prop where
  captured : ∀ q k r, 0 < q → (ordinary q (some k)).next = some r → 0 < r ∧ Height H r
  verdict : ∀ r, 0 < r → ((ordinary r none).verdict = true ↔ (r : ℝ) ≤ T)

def HiAt (L : Layout) (s : Memory ℚ) (hi : Option ℚ) : Prop :=
  s.index L.hasHi = (if hi.isSome then 1 else 0) ∧ ∀ r ∈ hi, s.data L.hi = r

def BoundAt (L : Layout) (b : Bracket) (s : Memory ℚ) : Prop :=
  s.data L.probe.best = b.lo ∧ HiAt L s b.hi

def Constants (L : Layout) (s : Memory ℚ) : Prop :=
  s.data L.probe.zeroReg = 0 ∧ s.data L.one = 1 ∧ s.data L.two = 2 ∧ s.index L.zeroI = 0

def pick (L : Layout) : Block := .branch (.addrLT L.zeroI L.hasHi)
  (.straight [.add L.query L.probe.best L.hi, .div L.query L.query L.two])
  (.op (.add L.query L.probe.best L.one))

def highUpdate (L : Layout) : Block := .branch (.scalarLT L.probe.zeroReg L.probe.verdict) .skip
  (.branch (.addrLT L.zeroI L.hasHi)
    (.branch (.scalarLT L.probe.root L.hi) (.op (.copy L.hi L.probe.root)) .skip)
    (.straight [.copy L.hi L.probe.root, .addrConst L.hasHi 1]))

def confirmOrdinary (L : Layout) (oracle : Fragment) : Fragment :=
  (Fragment.ofBlock (.straight [.copy L.query L.probe.root, .addrConst L.capture 0])).seq oracle

def confirm (L : Layout) (oracle : Fragment) : Fragment :=
  V5ParametricProbe.probe L.probe (confirmOrdinary L oracle)

def captureRun (L : Layout) (oracle : Fragment) : Fragment :=
  (Fragment.ofBlock (.seq (pick L) (.op (.addrConst L.capture 1)))).seq oracle

def foundRun (L : Layout) (oracle : Fragment) : Fragment :=
  (Fragment.ofBlock (.op (.copy L.probe.root L.captured))).seq
    ((confirm L oracle).seq (Fragment.ofBlock (.seq (highUpdate L) (.op (.incr L.ordinal L.ordinal)))))

def restart (L : Layout) (oracle : Fragment) : Fragment :=
  (captureRun L oracle).seq (Fragment.branch (.addrLT L.zeroI L.found) (foundRun L oracle)
    (Fragment.ofBlock (.op (.addrConst L.stop 1))))

def tick (L : Layout) (oracle : Fragment) : Fragment :=
  Fragment.branch (.addrLT L.zeroI L.stop) (Fragment.ofBlock .skip) (restart L oracle)

def initBlock (L : Layout) : Block := .straight [.const L.probe.best 0,
  .const L.probe.zeroReg 0, .const L.one 1, .const L.two 2,
  .addrConst L.ordinal 0, .addrConst L.hasHi 0, .addrConst L.stop 0, .addrConst L.zeroI 0]

def fragment (L : Layout) (oracle : Fragment) : Fragment :=
  (Fragment.ofBlock (initBlock L)).seq (Fragment.forRange L.iter L.limit (tick L oracle))

def cost (D C : ℕ) : ℕ := D * (2*C+40) + 10

def Replay : Prop := ∀ (L : Layout) (S : Scratch) (W H D C : ℕ) (ordinary : Ordinary)
    (oracle : Fragment) (reference s : Memory ℚ) (T : ℝ),
    Away L S → OracleLaw ordinary T H → OracleRun L S W H ordinary oracle C reference →
    Safe W s → Preserved L S reference s → s.index L.limit = D → 0 < T → 4*H+7 ≤ W →
    ∃ t, (fragment L oracle).Run (fun q => ratBits q ≤ W) s (cost D C) t ∧
      BoundAt L (V5ParametricBracket.search ordinary D).bound t ∧
      Preserved L S reference t ∧ t.index L.limit = D


local macro "ports" : tactic => `(tactic| (simp only [localData,localIndex,Layout.probe,
  V5ParametricProbe.Layout.best,V5ParametricProbe.Layout.root,V5ParametricProbe.Layout.zeroReg,
  V5ParametricProbe.Layout.verdict,Layout.hi,Layout.query,Layout.captured,Layout.one,Layout.two,
  Layout.ordinal,Layout.iter,Layout.limit,Layout.hasHi,Layout.capture,Layout.found,Layout.stop,Layout.zeroI] at * <;> omega))

instance (L : Layout) (f : Fragment) [f.FixedAccess] : (fragment L f).FixedAccess := by
  unfold fragment tick restart captureRun foundRun confirm confirmOrdinary
  infer_instance

private theorem frame_refl (D A : ℕ → Prop) (s : Memory ℚ) : Frame D A s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

private theorem frame_trans {D A : ℕ → Prop} {s t u : Memory ℚ} (f : Frame D A s t)
    (g : Frame D A t u) : Frame D A s u :=
  ⟨fun j hj => (g.data_eq j hj).trans (f.data_eq j hj),
    fun j hj => (g.index_eq j hj).trans (f.index_eq j hj)⟩

private theorem frame_mono {D A D' A' : ℕ → Prop} {s t : Memory ℚ} (f : Frame D A s t)
    (hd : ∀ j, D j → D' j) (ha : ∀ j, A j → A' j) : Frame D' A' s t :=
  ⟨fun j hj => f.data_eq j (fun h => hj (hd j h)),fun j hj => f.index_eq j (fun h => hj (ha j h))⟩

private theorem data_frame (D A : ℕ → Prop) (s : Memory ℚ) (i : ℕ) (x : ℚ) (hi : D i) :
    Frame D A s (s.putData i x) :=
  ⟨fun j hj => Memory.putData_ne s (fun e : j = i => hj (e.symm ▸ hi)) x,fun _ _ => rfl⟩

private theorem index_frame (D A : ℕ → Prop) (s : Memory ℚ) (i x : ℕ) (hi : A i) :
    Frame D A s (s.putIndex i x) :=
  ⟨fun _ _ => rfl,fun j hj => Memory.putIndex_ne s (fun e : j = i => hj (e.symm ▸ hi)) x⟩

private theorem oracle_keepsD {L : Layout} {S : Scratch} (away : Away L S) {s t : Memory ℚ}
    (f : Frame (oracleData L S) (oracleIndex L S) s t) (j : ℕ) (loc : localData L j)
    (hv : j ≠ L.probe.verdict) (hc : j ≠ L.captured) : t.data j = s.data j :=
  f.data_eq j (by intro h; rcases h with h | h | h; exact hv h; exact hc h; exact away.1 j loc h)

private theorem oracle_keepsI {L : Layout} {S : Scratch} (away : Away L S) {s t : Memory ℚ}
    (f : Frame (oracleData L S) (oracleIndex L S) s t) (j : ℕ) (loc : localIndex L j)
    (hf : j ≠ L.found) : t.index j = s.index j :=
  f.index_eq j (by intro h; exact h.elim hf (away.2 j loc))

private theorem oracle_frame {L : Layout} {S : Scratch} {s t : Memory ℚ}
    (f : Frame (oracleData L S) (oracleIndex L S) s t) : Preserved L S s t := by
  apply frame_mono f
  · intro j h; rcases h with rfl | rfl | h
    · exact .inl (by ports)
    · exact .inl (by ports)
    · exact .inr h
  · intro j h; rcases h with rfl | h
    · exact .inl (by ports)
    · exact .inr h

private theorem init_correct (L : Layout) (S : Scratch) (W : ℕ) (s : Memory ℚ)
    (hw : 7 ≤ W) (hs : Safe W s) :
    ∃ t, (Fragment.ofBlock (initBlock L)).Run (fun q => ratBits q ≤ W) s 8 t ∧
      BoundAt L .initial t ∧ Constants L t ∧ t.index L.ordinal = 0 ∧ t.index L.stop = 0 ∧
      t.index L.limit = s.index L.limit ∧ Preserved L S s t := by
  let a := s.putData L.probe.best 0
  let b := a.putData L.probe.zeroReg 0
  let c := b.putData L.one 1
  let d := c.putData L.two 2
  let e := d.putIndex L.ordinal 0
  let f := e.putIndex L.hasHi 0
  let g := f.putIndex L.stop 0
  let t := g.putIndex L.zeroI 0
  have h0 := (show ratBits (0 : ℚ) ≤ 7 by decide).trans hw
  have h1 := (show ratBits (1 : ℚ) ≤ 7 by decide).trans hw
  have h2 := (show ratBits (2 : ℚ) ≤ 7 by decide).trans hw
  have sa : Safe W a := hs.putData _ h0
  have sb : Safe W b := sa.putData _ h0
  have sc : Safe W c := sb.putData _ h1
  have sd : Safe W d := sc.putData _ h2
  have se : Safe W e := sd
  have sf : Safe W f := se
  have sg : Safe W g := sf
  have st : Safe W t := sg
  have run : Block.Eval (Safe W) (initBlock L) s 8 t :=
    (op_const s _ _ hs sa).seq ((op_const a _ _ sa sb).seq
      ((op_const b _ _ sb sc).seq ((op_const c _ _ sc sd).seq
        ((op_addrConst d _ _ sd se).seq ((op_addrConst e _ _ se sf).seq
          ((op_addrConst f _ _ sf sg).seq ((op_addrConst g _ _ sg st).seq (.skip st))))))))
  refine ⟨t, Fragment.Run.ofBlock run, ⟨?_,?_,by simp [Bracket.initial]⟩,
    ⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals try simp (disch := ports) [t,g,f,e,d,c,b,a,Bracket.initial]
  exact frame_trans (data_frame _ _ s L.probe.best 0 (.inl (by ports)))
    (frame_trans (data_frame _ _ a L.probe.zeroReg 0 (.inl (by ports)))
      (frame_trans (data_frame _ _ b L.one 1 (.inl (by ports)))
        (frame_trans (data_frame _ _ c L.two 2 (.inl (by ports)))
          (frame_trans (index_frame _ _ d L.ordinal 0 (.inl (by ports)))
            (frame_trans (index_frame _ _ e L.hasHi 0 (.inl (by ports)))
              (frame_trans (index_frame _ _ f L.stop 0 (.inl (by ports)))
                (index_frame _ _ g L.zeroI 0 (.inl (by ports)))))))))

/-- Both the intermediate sum and the final divided value are checked. -/
theorem pick_correct (L : Layout) (W H : ℕ) (b : Bracket) (s : Memory ℚ)
    (hw : 4*H+7 ≤ W) (hs : Safe W s) (hb : BoundAt L b s) (cs : Constants L s)
    (size : b.Sized H) :
    ∃ t k, k ≤ 4 ∧ Block.Eval (Safe W) (pick L) s k t ∧
      t.data L.query = b.probe ∧ Frame (fun j => j = L.query) (fun _ => False) s t := by
  have hlo := hb.1
  have h1 : Height 0 (1 : ℚ) := by unfold Height; decide
  have h2 : Height 1 (2 : ℚ) := by unfold Height; decide
  cases eh : b.hi with
  | none =>
    have hflag : s.index L.hasHi = 0 := by simpa [eh] using hb.2.1
    have test : (Cond.addrLT L.zeroI L.hasHi).test s = false := by simp [Cond.test,cs.2.2.2,hflag]
    let t := s.putData L.query (s.data L.probe.best + s.data L.one)
    have hp : ratBits (s.data L.probe.best + s.data L.one) ≤ W := by
      rw [hlo, cs.2.1]
      exact ((size.1.add h1).ratBits.trans (by omega : 3+2*(H+0+1) ≤ 4*H+7)).trans hw
    have st : Safe W t := hs.putData _ hp
    exact ⟨t,2,by decide,.branchFalse test (op_add s _ _ _ hs st),
      by simp [t,hlo,cs.2.1,Bracket.probe,eh],data_frame _ _ _ _ _ rfl⟩
  | some u =>
    have hflag : s.index L.hasHi = 1 := by simpa [eh] using hb.2.1
    have test : (Cond.addrLT L.zeroI L.hasHi).test s = true := by simp [Cond.test,cs.2.2.2,hflag]
    have hi := hb.2.2 u (by simp [eh])
    let a := s.putData L.query (s.data L.probe.best + s.data L.hi)
    let t := a.putData L.query (a.data L.query / a.data L.two)
    have hsum := size.1.add (size.2 u (by simp [eh]))
    have p₁ : ratBits (s.data L.probe.best + s.data L.hi) ≤ W := by
      rw [hlo,hi]; exact hsum.ratBits.trans (by omega)
    have aux : a.data L.two = 2 := by simp (disch := ports) [a,cs.2.2.1]
    have p₂ : ratBits (a.data L.query / a.data L.two) ≤ W := by
      rw [aux]
      simpa [a,hlo,hi] using ((hsum.div h2).ratBits.trans (show 3+2*(H+H+1+1) ≤ W by omega))
    have sa : Safe W a := hs.putData _ p₁
    have st : Safe W t := sa.putData _ p₂
    have step := (op_add s L.query L.probe.best L.hi hs sa).seq
      ((op_div a L.query L.query L.two (by rw [aux]; norm_num) sa st).seq (.skip st))
    refine ⟨t,4,le_rfl,.branchTrue test step,?_,?_⟩
    · simp only [t, Memory.putData_same]
      rw [aux]
      simp [a,hlo,hi,Bracket.probe,eh]
    · exact frame_trans (data_frame _ _ s _ _ rfl) (data_frame _ _ a _ _ rfl)

private def invokeData (L : Layout) (S : Scratch) (j : ℕ) : Prop :=
  j = L.query ∨ oracleData L S j

private def invokeIndex (L : Layout) (S : Scratch) (j : ℕ) : Prop :=
  j = L.capture ∨ oracleIndex L S j

private def confirmData (L : Layout) (S : Scratch) (j : ℕ) : Prop :=
  j = L.probe.best ∨ invokeData L S j

local macro "kept" a:ident : tactic => `(tactic| (
  simp only [confirmData, invokeData, invokeIndex, oracleData, oracleIndex, not_or]
  repeat' constructor
  all_goals first | (exact ($a).1 _ (by ports)) | (exact ($a).2 _ (by ports)) | ports))

private theorem invoke_frame {L : Layout} {S : Scratch} {s t : Memory ℚ}
    (h : Frame (invokeData L S) (invokeIndex L S) s t) : Preserved L S s t := by
  apply frame_mono h
  · rintro j (rfl | rfl | rfl | hj)
    · exact .inl (by ports)
    · exact .inl (by ports)
    · exact .inl (by ports)
    · exact .inr hj
  · rintro j (rfl | rfl | hj)
    · exact .inl (by ports)
    · exact .inl (by ports)
    · exact .inr hj

private theorem confirm_frame {L : Layout} {S : Scratch} {s t : Memory ℚ}
    (h : Frame (confirmData L S) (invokeIndex L S) s t) : Preserved L S s t := by
  apply frame_mono h
  · rintro j (rfl | rfl | rfl | rfl | hj)
    all_goals first | exact .inr hj | exact .inl (by ports)
  · rintro j (rfl | rfl | hj)
    all_goals first | exact .inr hj | exact .inl (by ports)

private theorem require_oracle_frame {L : Layout} {S : Scratch} {s t : Memory ℚ}
    (h : Frame (oracleData L S) (oracleIndex L S) s t) :
    Frame (invokeData L S) (invokeIndex L S) s t :=
  frame_mono h (fun _ => Or.inr) (fun _ => Or.inr)

private theorem capture_correct (L : Layout) (S : Scratch) (W H C : ℕ)
    (ordinary : Ordinary) (oracle : Fragment) (reference s : Memory ℚ)
    (ho : OracleRun L S W H ordinary oracle C reference) (hs : Safe W s)
    (hf : Preserved L S reference s) (k : ℕ) (b : Bracket) (T : ℝ)
    (bound : BoundAt L b s) (cs : Constants L s) (ss : b.Sized H) (bv : b.Valid T)
    (ordinal : s.index L.ordinal = k) (hw : 4*H+7 ≤ W) :
    ∃ t, (captureRun L oracle).Run (fun q => ratBits q ≤ W) s (5+C) t ∧
      Report L (ordinary b.probe (some k)) t ∧ Frame (invokeData L S) (invokeIndex L S) s t := by
  obtain ⟨u, elapsed, hcost, hrun, hval, hstep⟩ := pick_correct L W H b s hw hs bound cs ss
  let v := u.putIndex L.capture 1
  have hv : Safe W v := hrun.safe_end.putIndex _ _
  have pick : (Fragment.ofBlock (.seq (pick L) (.op (.addrConst L.capture 1)))).Run
      (fun q => ratBits q ≤ W) s (5 : ℕ) v :=
    (Fragment.Run.ofBlock (hrun.seq (op_addrConst u _ _ hrun.safe_end hv))).mono (by omega)
  have frame₁ : Frame (invokeData L S) (invokeIndex L S) s u :=
    frame_mono hstep (fun _ => Or.inl) (fun _ => False.elim)
  have frame₂ : Frame (invokeData L S) (invokeIndex L S) u v := index_frame _ _ _ _ _ (.inl rfl)
  have mid := frame_trans frame₁ frame₂
  obtain ⟨qPos, _, qWidth⟩ := V5ParametricBracket.probe_correct b T H bv ss
  have slot : Slot L v (some k) := by
    exact ⟨by simp [v], by simpa (disch := ports) [v] using
      (hstep.index_eq L.ordinal (by simp)).trans ordinal⟩
  obtain ⟨t, run, report, fr⟩ := ho b.probe (some k) v qPos qWidth (by simpa [v] using hval)
    slot hv (frame_trans hf (invoke_frame mid))
  exact ⟨t, pick.seq run, report, frame_trans mid (require_oracle_frame fr)⟩

private theorem confirm_correct (L : Layout) (S : Scratch) (W H C : ℕ)
    (ordinary : Ordinary) (oracle : Fragment) (reference s : Memory ℚ)
    (ho : OracleRun L S W H ordinary oracle C reference) (away : Away L S) (hs : Safe W s)
    (hf : Preserved L S reference s) (r : ℚ) (hr : 0 < r) (hwidth : Height H r)
    (hroot : s.data L.probe.root = r) (hz : s.data L.probe.zeroReg = 0) :
    ∃ t, (confirm L oracle).Run (fun q => ratBits q ≤ W) s (C+7) t ∧
      t.data L.probe.best = V5ParametricRAM.keep (s.data L.probe.best) r (ordinary r none).verdict ∧
      t.data L.probe.verdict = V5ParametricProbe.verdictScalar (ordinary r none).verdict ∧
      t.data L.probe.root = r ∧ Frame (confirmData L S) (invokeIndex L S) s t := by
  let u := s.putData L.query (s.data L.probe.root)
  let v := u.putIndex L.capture 0
  have hu : Safe W u := hs.putData _ (hs _)
  have hv : Safe W v := hu.putIndex _ _
  have setup : (Fragment.ofBlock (.straight [.copy L.query L.probe.root, .addrConst L.capture 0])).Run
      (fun q => ratBits q ≤ W) s 2 v :=
    Fragment.Run.ofBlock ((op_copy s _ _ hs hu).seq ((op_addrConst u _ _ hu hv).seq (.skip hv)))
  have staged : Frame (invokeData L S) (invokeIndex L S) s v :=
    frame_trans (data_frame _ _ s L.query _ (.inl rfl)) (index_frame _ _ u L.capture 0 (.inl rfl))
  obtain ⟨a, run, report, fr⟩ := ho r none v hr (hwidth.mono (by omega))
    (by simp [u,v,hroot]) (by simp [Slot,v]) hv (frame_trans hf (invoke_frame staged))
  have inv := frame_trans staged (require_oracle_frame fr)
  have hzero : a.data L.probe.zeroReg = 0 := (inv.data_eq _ (by kept away)).trans hz
  have root : a.data L.probe.root = r := (inv.data_eq _ (by kept away)).trans hroot
  have best : a.data L.probe.best = s.data L.probe.best := inv.data_eq _ (by kept away)
  obtain ⟨elapsed, celapsed, t, upd, val, hdata, hindex⟩ := V5ParametricRAM.updateBest_correct
    L.probe.best L.probe.root L.probe.zeroReg L.probe.verdict a (fun q => ratBits q ≤ W)
    run.safe_end hzero (ordinary r none).verdict report.1
  have up : Frame (confirmData L S) (invokeIndex L S) a t :=
    ⟨fun j hj => hdata j (fun eq => hj (.inl eq)), fun j _ => congrFun hindex j⟩
  have whole := frame_trans (frame_mono inv (fun _ => Or.inr) (fun _ h => h)) up
  refine ⟨t, (setup.seq run |>.seq ((Fragment.Run.ofBlock upd).mono celapsed)).mono ?_, ?_, ?_, ?_, whole⟩
  · omega
  · simpa only [root, best] using val
  · exact (hdata _ (by ports)).trans report.1
  · exact (hdata _ (by ports)).trans root

private theorem highUpdate_correct (L : Layout) (W : ℕ) (b : Bracket) (s : Memory ℚ)
    (r : ℚ) (v : Bool) (hs : Safe W s) (hi : HiAt L s b.hi) (cs : Constants L s)
    (root : s.data L.probe.root = r)
    (vreg : s.data L.probe.verdict = V5ParametricProbe.verdictScalar v) :
    ∃ t k, k ≤ 6 ∧ Block.Eval (Safe W) (highUpdate L) s k t ∧
      HiAt L t (b.update (r,v)).hi ∧ Frame (fun j => j = L.hi) (fun j => j = L.hasHi) s t := by
  cases v with
  | true =>
    have hv : (Cond.scalarLT L.probe.zeroReg L.probe.verdict).test s = true := by
      simp [Cond.test, cs.1, vreg, V5ParametricProbe.verdictScalar]
    exact ⟨s,2,by decide,.branchTrue hv (.skip hs),by simpa [Bracket.update] using hi,frame_refl _ _ s⟩
  | false =>
    have hv : (Cond.scalarLT L.probe.zeroReg L.probe.verdict).test s = false := by
      simp [Cond.test, cs.1, vreg, V5ParametricProbe.verdictScalar]
    cases eq : b.hi with
    | none =>
      have has : (Cond.addrLT L.zeroI L.hasHi).test s = false := by
        simp [Cond.test, cs.2.2.2, hi.1, eq]
      let u := s.putData L.hi (s.data L.probe.root)
      let t := u.putIndex L.hasHi 1
      have hu : Safe W u := hs.putData _ (hs _)
      have ht : Safe W t := hu.putIndex _ _
      have eval : Block.Eval (Safe W) (.straight [.copy L.hi L.probe.root, .addrConst L.hasHi 1]) s 2 t :=
        (op_copy s _ _ hs hu).seq ((op_addrConst u _ _ hu ht).seq (.skip ht))
      exact ⟨t,4,by decide,.branchFalse hv (.branchFalse has eval),
        by simp [HiAt, Bracket.update, eq, t, u, root],
        frame_trans (data_frame _ _ s _ _ rfl) (index_frame _ _ u _ _ rfl)⟩
    | some h =>
      have has : (Cond.addrLT L.zeroI L.hasHi).test s = true := by
        simp [Cond.test, cs.2.2.2, hi.1, eq]
      have cur : s.data L.hi = h := hi.2 h (by simp [eq])
      by_cases lt : r < h
      · have test : (Cond.scalarLT L.probe.root L.hi).test s = true := by simp [Cond.test,root,cur,lt]
        let t := s.putData L.hi (s.data L.probe.root)
        have ht : Safe W t := hs.putData _ (hs _)
        exact ⟨t,6,le_rfl,.branchFalse hv (.branchTrue has (.branchTrue test (op_copy s _ _ hs ht))),
          by simpa [HiAt, Bracket.update, eq, t, root, min_eq_right lt.le] using hi.1,
          data_frame _ _ s _ _ rfl⟩
      · have test : (Cond.scalarLT L.probe.root L.hi).test s = false := by simp [Cond.test,root,cur,lt]
        exact ⟨s,4,by decide,.branchFalse hv (.branchTrue has (.branchFalse test (.skip hs))),
          by simpa [Bracket.update, eq, min_eq_left (le_of_not_gt lt)] using hi,frame_refl _ _ s⟩

private theorem constants_frame {L : Layout} {D A : ℕ → Prop} {s t : Memory ℚ}
    (f : Frame D A s t) (cs : Constants L s)
    (zero : ¬D L.probe.zeroReg) (one : ¬D L.one) (two : ¬D L.two) (zeroI : ¬A L.zeroI) :
    Constants L t :=
  ⟨(f.data_eq _ zero).trans cs.1, (f.data_eq _ one).trans cs.2.1,
    (f.data_eq _ two).trans cs.2.2.1, (f.index_eq _ zeroI).trans cs.2.2.2⟩

private theorem high_frame {L : Layout} {D A : ℕ → Prop} {s t : Memory ℚ} {hi : Option ℚ}
    (f : Frame D A s t) (h : HiAt L s hi) (data : ¬ D L.hi) (flag : ¬ A L.hasHi) :
    HiAt L t hi := ⟨(f.index_eq _ flag).trans h.1, fun q hq => (f.data_eq _ data).trans (h.2 q hq)⟩

private structure Stored (L : Layout) (b : Bracket) (k : ℕ) (stopped : Bool) (j D : ℕ)
    (s : Memory ℚ) : Prop where
  bound : BoundAt L b s
  constants : Constants L s
  ordinal : s.index L.ordinal = k
  stop : s.index L.stop = (if stopped then 1 else 0)
  iter : s.index L.iter = j
  limit : s.index L.limit = D

private theorem stored_after_invoke {L : Layout} {S : Scratch} {b : Bracket} {k j D : ℕ} {stopped : Bool}
    {s t : Memory ℚ} (away : Away L S) (hf : Frame (invokeData L S) (invokeIndex L S) s t)
    (h : Stored L b k stopped j D s) : Stored L b k stopped j D t := by
  have hAt := high_frame hf h.bound.2 (by kept away) (by kept away)
  exact ⟨⟨(hf.data_eq _ (by kept away)).trans h.bound.1, hAt⟩,
    constants_frame hf h.constants (by kept away) (by kept away) (by kept away) (by kept away),
    (hf.index_eq _ (by kept away)).trans h.ordinal, (hf.index_eq _ (by kept away)).trans h.stop,
    (hf.index_eq _ (by kept away)).trans h.iter, (hf.index_eq _ (by kept away)).trans h.limit⟩

private theorem restart_correct (L : Layout) (S : Scratch) (W H C : ℕ)
    (ordinary : Ordinary) (oracle : Fragment) (reference s : Memory ℚ) (T : ℝ)
    (ho : OracleRun L S W H ordinary oracle C reference) (law : OracleLaw ordinary T H)
    (away : Away L S) (hs : Safe W s) (hf : Preserved L S reference s) (hw : 4*H+7 ≤ W)
    (b : Bracket) (k j D : ℕ) (atStart : Stored L b k false j D s)
    (valid : b.Valid T) (sized : b.Sized H) :
    ∃ t, (restart L oracle).Run (fun q => ratBits q ≤ W) s (2*C+30) t ∧
      Preserved L S reference t ∧
      match (ordinary b.probe (some k)).next with
      | none => Stored L b k true j D t
      | some r =>
        let b' := b.update (r, (ordinary r none).verdict)
        Stored L b' (k+1) false j D t ∧ b'.Valid T ∧ b'.Sized H := by
  obtain ⟨a, captureRun, report, fr⟩ := capture_correct L S W H C ordinary oracle reference s ho hs hf
    k b T atStart.bound atStart.constants sized valid atStart.ordinal hw
  have ha := stored_after_invoke away fr atStart
  have hfa := frame_trans hf (invoke_frame fr)
  have sa : Safe W a := captureRun.safe_end
  cases out : (ordinary b.probe (some k)).next with
  | none =>
    have missing : a.index L.found = 0 := by simpa [out] using report.2
    have test : (Cond.addrLT L.zeroI L.found).test a = false := by
      simp [Cond.test, ha.constants.2.2.2, missing]
    let t := a.putIndex L.stop 1
    have st : Safe W t := sa.putIndex _ _
    have mark : (Fragment.ofBlock (.op (.addrConst L.stop 1))).Run (fun q => ratBits q ≤ W) a 1 t :=
      Fragment.Run.ofBlock (op_addrConst a _ _ sa st)
    have branch := Fragment.Run.branchFalse test (foundRun L oracle) mark
    have ft : Preserved L S a t := index_frame _ _ _ _ _ (.inl (by ports))
    have atEnd : Stored L b k true j D t := by
      refine ⟨⟨?_, ?_, ha.bound.2.2⟩,⟨ha.constants.1,ha.constants.2.1,ha.constants.2.2.1,?_⟩,?_,?_,?_,?_⟩
      all_goals simp (disch := ports) [t, ha.bound.1, ha.bound.2.1, ha.constants.2.2.2,
        ha.ordinal, ha.iter, ha.limit]
    refine ⟨t, (captureRun.seq branch).mono ?_, frame_trans hfa ft, atEnd⟩
    omega
  | some r =>
    have seen : a.index L.found = 1 ∧ a.data L.captured = r := by simpa [out] using report.2
    have test : (Cond.addrLT L.zeroI L.found).test a = true := by
      simp [Cond.test, ha.constants.2.2.2, seen.1]
    let u := a.putData L.probe.root (a.data L.captured)
    have su : Safe W u := sa.putData _ (sa _)
    have copy : (Fragment.ofBlock (.op (.copy L.probe.root L.captured))).Run (fun q => ratBits q ≤ W) a 1 u :=
      .ofBlock (op_copy a _ _ sa su)
    have fu : Preserved L S a u := data_frame _ _ _ _ _ (.inl (by ports))
    obtain ⟨bp, _, _⟩ := V5ParametricBracket.probe_correct b T H valid sized
    obtain ⟨rPos, rWidth⟩ := law.captured _ _ _ bp out
    have ready : u.data L.probe.root = r := by simp [u, seen.2]
    have cs : Constants L u := by simpa (disch := ports) [u, Constants] using ha.constants
    obtain ⟨v, conf, hbest, hverdict, hroot, fv⟩ := confirm_correct
      L S W H C ordinary oracle reference u ho away su (frame_trans hfa fu) r rPos rWidth ready cs.1
    let accepted := (ordinary r none).verdict
    have csV := constants_frame fv cs (by kept away) (by kept away) (by kept away) (by kept away)
    have hiU : HiAt L u b.hi := high_frame
      (data_frame (fun i => i = L.probe.root) (fun _ => False) a L.probe.root _ rfl)
      ha.bound.2 (by ports) (by simp)
    have hiV := high_frame fv hiU (by kept away) (by kept away)
    obtain ⟨x, kx, hkx, update, hiX, fx⟩ := highUpdate_correct L W b v r accepted conf.safe_end hiV csV hroot hverdict
    let t := x.putIndex L.ordinal (x.index L.ordinal + 1)
    have st : Safe W t := update.safe_end.putIndex _ _
    have rest : (Fragment.ofBlock (.seq (highUpdate L) (.op (.incr L.ordinal L.ordinal)))).Run
        (fun q => ratBits q ≤ W) v (kx+1) t :=
      Fragment.Run.ofBlock (update.seq (op_incr x L.ordinal L.ordinal update.safe_end st))
    have run := Fragment.Run.branchTrue test (copy.seq (conf.seq rest))
      (Fragment.ofBlock (.op (.addrConst L.stop 1)))
    have fx' : Preserved L S v x := frame_mono fx (by
      rintro _ rfl; exact .inl (by ports)) (by rintro _ rfl; exact .inl (by ports))
    have ft : Preserved L S x t := index_frame _ _ _ _ _ (.inl (by ports))
    have outFrame := frame_trans (frame_trans hfa fu) (frame_trans (confirm_frame fv) (frame_trans fx' ft))
    have bestU : u.data L.probe.best = b.lo := by simpa (disch := ports) [u] using ha.bound.1
    have bestX : x.data L.probe.best = (b.update (r,accepted)).lo := by
      rw [fx.data_eq _ (by ports), hbest, bestU]
      cases h : (ordinary r none).verdict <;> simp [accepted, h, Bracket.update, V5ParametricRAM.keep]
    have csX := constants_frame fx csV (by ports) (by ports) (by ports) (by ports)
    have xi (l : ℕ) (h₁ : ¬ invokeIndex L S l) (h₂ : l ≠ L.hasHi) : x.index l = a.index l :=
      (fx.index_eq _ h₂).trans (fv.index_eq _ h₁)
    have ord : x.index L.ordinal = k := (xi _ (by kept away) (by ports)).trans ha.ordinal
    have stop : x.index L.stop = 0 := (xi _ (by kept away) (by ports)).trans ha.stop
    have iter : x.index L.iter = j := (xi _ (by kept away) (by ports)).trans ha.iter
    have lim : x.index L.limit = D := (xi _ (by kept away) (by ports)).trans ha.limit
    have atEnd : Stored L (b.update (r,accepted)) (k+1) false j D t := by
      refine ⟨⟨bestX, ?_, hiX.2⟩,⟨csX.1,csX.2.1,csX.2.2.1,?_⟩,?_,?_,?_,?_⟩
      all_goals simp (disch := ports) [t, hiX.1, csX.2.2.2, ord, stop, iter, lim]
    have hUpdate := V5ParametricBracket.update_correct b T H r accepted valid sized rWidth (law.verdict r rPos)
    refine ⟨t, (captureRun.seq run).mono ?_, outFrame, atEnd, hUpdate.1, hUpdate.2⟩
    omega

private structure LoopInv (L : Layout) (S : Scratch) (W H D : ℕ) (ordinary : Ordinary)
    (reference : Memory ℚ) (T : ℝ) (j : ℕ) (s : Memory ℚ) : Prop where
  safe : Safe W s
  frame : Preserved L S reference s
  stage : ∃ b k stopped, Stored L b k stopped j D s ∧ b.Valid T ∧ b.Sized H ∧
    (if stopped then b else (drive ordinary (D-j) k b).bound) = (V5ParametricBracket.search ordinary D).bound

private theorem stored_tick {L : Layout} {b : Bracket} {k j D : ℕ} {stopped : Bool} {s : Memory ℚ}
    (h : Stored L b k stopped j D s) : Stored L b k stopped (j+1) D (s.putIndex L.iter (s.index L.iter+1)) := by
  refine ⟨⟨h.bound.1,?_,h.bound.2.2⟩,⟨h.constants.1,h.constants.2.1,h.constants.2.2.1,?_⟩,?_,?_,?_,?_⟩
  all_goals simp (disch := ports) [h.bound.2.1,h.constants.2.2.2,h.ordinal,h.stop,h.iter,h.limit]

theorem replay : Replay := by
  intro L S W H D C ordinary oracle reference s T away law ho hs hf hlimit Tpos hw
  obtain ⟨u, init, hbound, hcs, hord, hstop, hlim, hframe⟩ := init_correct L S W s (by omega) hs
  have hInit : Bracket.initial.Valid T ∧ Bracket.initial.Sized H := by
    refine ⟨⟨by simp [Bracket.initial],by simpa [Bracket.initial] using Tpos.le,by simp [Bracket.initial]⟩,
      ?_, by simp [Bracket.initial]⟩
    simp [Bracket.initial, Height, Nat.one_le_pow]
  let Inv := LoopInv L S W H D ordinary reference T
  let initState := u.putIndex L.iter 0
  have hseed : Inv 0 initState := by
    refine ⟨init.safe_end, frame_trans (frame_trans hf hframe) (index_frame _ _ _ _ _ (.inl (by ports))),
      .initial, 0, false, ?_, hInit.1, hInit.2, by simp [V5ParametricBracket.search]⟩
    refine ⟨⟨hbound.1,?_,hbound.2.2⟩,⟨hcs.1,hcs.2.1,hcs.2.2.1,?_⟩,?_,?_,?_,?_⟩
    all_goals simp (disch := ports) [initState,hbound.2.1,hcs.2.2.2,hord,hstop,hlim,hlimit]
  let budget := 2*C+37
  obtain ⟨t, run, done⟩ := Fragment.Run.forRange_invariant (P := fun q => ratBits q ≤ W) L.iter L.limit D budget (tick L oracle) Inv
    u init.safe_end hseed (by
      intro j z hj
      obtain ⟨b,k,stopped,hm,_,_,_⟩ := hj.stage
      exact ⟨hj.safe,hm.iter,hm.limit⟩) (by
      intro j hj z h
      obtain ⟨b, k, stopped, hm, hv, hwid, out⟩ := h.stage
      have addIter (x : Memory ℚ) : Preserved L S x (x.putIndex L.iter (x.index L.iter+1)) :=
        index_frame _ _ _ _ _ (.inl (by ports))
      cases stopped with
      | true =>
        have tst : (Cond.addrLT L.zeroI L.stop).test z = true := by simp [Cond.test, hm.constants.2.2.2, hm.stop]
        have skip : (Fragment.ofBlock .skip).Run (fun q => ratBits q ≤ W) z 0 z :=
          .ofBlock (.skip h.safe)
        refine ⟨z, (Fragment.Run.branchTrue tst skip (restart L oracle)).mono ?_, ?_⟩
        · dsimp [budget]; omega
        · exact ⟨h.safe, frame_trans h.frame (addIter _), b,k,true,stored_tick hm,hv,hwid,out⟩
      | false =>
        have tst : (Cond.addrLT L.zeroI L.stop).test z = false := by simp [Cond.test, hm.constants.2.2.2, hm.stop]
        obtain ⟨x, step, frame, post⟩ := restart_correct L S W H C ordinary oracle reference z T ho law away
          h.safe h.frame hw b k j D hm hv hwid
        refine ⟨x, (Fragment.Run.branchFalse tst (.ofBlock .skip) step).mono ?_, ?_⟩
        · dsimp [budget]; omega
        · have rem : D-j = (D-(j+1))+1 := by omega
          simp only [Bool.false_eq_true, ite_false, rem] at out
          cases hnext : (ordinary b.probe (some k)).next with
          | none =>
            rw [hnext] at post
            exact ⟨step.safe_end,frame_trans frame (addIter _),b,k,true,stored_tick post,hv,hwid,
              by simpa [drive, hnext] using out⟩
          | some r =>
            rw [hnext] at post
            let b' := b.update (r,(ordinary r none).verdict)
            exact ⟨step.safe_end,frame_trans frame (addIter _),b',k+1,false,stored_tick post.1,post.2.1,post.2.2,
              by simpa [drive,hnext,b'] using out⟩)
  obtain ⟨b,k,stopped,last,_,_,hfin⟩ := done.stage
  have he : b = (V5ParametricBracket.search ordinary D).bound := by
    cases stopped <;> simpa [drive] using hfin
  refine ⟨t,(init.seq run).mono ?_,he ▸ last.bound,done.frame,last.limit⟩
  unfold cost budget
  rw [show 2*C+37+3 = 2*C+40 by omega]
  omega

end EF1FPO.V5ParametricBracketRAM
