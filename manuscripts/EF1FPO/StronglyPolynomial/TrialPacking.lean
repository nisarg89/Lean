import EF1FPO.StronglyPolynomial.ShortPacking
import EF1FPO.StronglyPolynomial.NativeShortQuery

/-! The pair replay already chooses the first failed comparison and orients its
normal. Preserve the actual short geometry through the preceding row/roster code,
restore saved address descriptors, and scrub only dead low scalar memory. This
module materializes the native reply tag and the physical short cut state. -/
set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.TrialPacking

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeShortQuery (System Roster Normal Paths Snap centre first paths source Pack)
open V5ReplayRosterRAM (Tape Resident)
open V5EllipsoidNativeSearch (ports Ready indexCap)
open ShortPacking

abbrev Mem := Memory ℚ

def tagged (tag : ℕ) : Fragment := .ofBlock (.op (.addrConst ports.reply tag))

def fragment : Fragment :=
  (Fragment.ofBlock (Boot.program restoreOps)).seq <|
    .branch (.scalarLT 311 310) ((tagged 0).seq (.ofBlock wipe)) (tagged 1)

def scratch : Set ℕ := {ports.reply, 348, 350}

def CutEntry {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap k : ℕ) (a : Normal D) (m : Mem) : Prop :=
  LowLayout m cap ∧ V5EllipsoidMatrix.Layout.Valid geo D ∧ Ready r (source G R) geo k m ∧
  (∀ i, V5EllipsoidStepRAM.normal D geo m i = ((-a) i : ℚ)) ∧
  (∀ i ≤ indexCap, m.index i ≤ base) ∧
  (∀ i ≤ cap, live m i → ratBits (m.data i) ≤ V5EllipsoidStepRAM.width D (2*n+2) k)

structure Receipt {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (tape : Tape n D) (a base cap k : ℕ)
    (I : Set ℕ) (reference current : Mem) : Prop where
  origin : Resident tape a (paths G R (centre r G R k)) (restoredHeaders current)
  held : ∀ i ∈ I, (restoredHeaders current).index i = reference.index i
  zero : current.data 311 = 0
  flag : current.data 310 = (if (first r (centre r G R k) (paths G R (centre r G R k))).isSome then 1 else 0)
  failure : ∀ cut, first r (centre r G R k) (paths G R (centre r G R k)) = some cut →
    CutEntry r G R geo base cap k cut (restoredHeaders current)

set_option maxHeartbeats 2000000 in
theorem pack_of_receipt {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (tape : Tape n D) (a base cap W : ℕ)
    (S I : Set ℕ) (resident : Mem → Prop) (Select : ℕ → Option (Normal D) → Mem → Prop)
    (high : ∀ i ∈ S, cap < i) (frI : Disjoint scratch I)
    (frTape : ∀ p : Paths n D, Disjoint scratch (tape.static a p))
    (smallZero : ∀ k, ratBits 0 ≤ V5EllipsoidStepRAM.width D (2*n+2) k)
    (provide : ∀ k m u, resident m → Select k (first r (centre r G R k) (paths G R (centre r G R k))) u →
      Receipt r G R geo tape a base cap k I m u) :
    Pack r G R geo tape a base cap W (12*cap+120) S I resident Select fragment := by
  intro k hk m u active ready res safe snap hold resOut selected
  let p := paths G R (centre r G R k)
  let answer := first r (centre r G R k) p
  let view := restoredHeaders u
  have h : Receipt r G R geo tape a base cap k I m u := provide k m u res selected
  have eRestore : (Fragment.ofBlock (Boot.program restoreOps)).Run (fun q : ℚ => ratBits q ≤ W)
      u 47 view := Fragment.Run.ofBlock (Boot.ops_spec (fun q : ℚ => ratBits q ≤ W) restoreOps u safe)
  have viewData : view.data = u.data := Boot.ops_data restoreOps u
  have snapView : Snap (V5EllipsoidNativeSearch.horizon D (2*n+2)) k view := by
    have ev := Boot.ops_spec (fun q : ℚ => ratBits q ≤ W) restoreOps u safe
    have static : (Boot.program restoreOps).indexWritesBelow 72 = true := by decide
    refine ⟨(ev.index_frame static (j := 110) (by decide)).trans snap.1,
      (ev.index_frame static (j := 112) (by decide)).trans snap.2⟩
  have tags (tag : ℕ) : (tagged tag).Run (fun q : ℚ => ratBits q ≤ W) view 1 (view.putIndex ports.reply tag) :=
    Fragment.Run.ofBlock (Block.Eval.op_addrConst view ports.reply tag eRestore.safe_end eRestore.safe_end)
  have keep {t : Mem} (idx : ∀ j ∉ scratch, t.index j = view.index j)
      (data : ∀ j, cap < j → t.data j = view.data j) :
      V5EllipsoidLoopRAM.Frame S I m t ∧ Snap (V5EllipsoidNativeSearch.horizon D (2*n+2)) k t ∧
        Resident tape a p t := by
    have hi (i : ℕ) (hi : i ∈ I) : i ∉ scratch := fun hs => Set.disjoint_left.mp frI hs hi
    refine ⟨⟨fun j hj => (data j (high j hj)).trans (by rw [viewData]; exact hold j hj),
      fun j hj => (idx j (hi j hj)).trans (h.held j hj)⟩, ?_, ?_⟩
    · rcases snapView with ⟨hi,hs⟩
      exact ⟨(idx _ (by simp [scratch, ports, V5NativeShortQuery.snapIter])).trans hi,
        (idx _ (by simp [scratch, ports, V5NativeShortQuery.snapStop])).trans hs⟩
    · exact h.origin.frame_on fun i hi => idx i (fun hj => Set.disjoint_left.mp (frTape p) hj hi)
  have outTag {tag : ℕ} (r : ℕ) (hr : r ∉ scratch) :
      (view.putIndex ports.reply tag).index r = view.index r :=
    Memory.putIndex_ne view (fun he => hr (by simp [scratch,he])) tag
  have low {j : ℕ} (hj : j ≤ indexCap) : j ∉ scratch := by
    unfold indexCap at hj
    simp [scratch,ports]
    omega
  have vf : view.data 311 = 0 := by rw [viewData]; exact h.zero
  have flag : view.data 310 = (if answer.isSome then 1 else 0) := by rw [viewData]; exact h.flag
  cases ha : answer with
  | none =>
    let t := view.putIndex ports.reply 1
    have test : (Cond.scalarLT 311 310).test view = false := by simp [Cond.test,vf,flag,ha]
    obtain ⟨hf,hSnap,hRes⟩ := keep (t := t) (fun j hj => outTag j hj) (fun _ _ => rfl)
    have run := eRestore.seq (Fragment.Run.branchFalse test ((tagged 0).seq (Fragment.ofBlock wipe)) (tags 1))
    refine ⟨t, run.mono (by omega), hf, hSnap, ?_, hRes⟩
    have hAns : first r (centre r G R k) (paths G R (centre r G R k)) = none := ha
    simp [V5NativeShortQuery.Packed, hAns, t]
  | some cut =>
    let v := view.putIndex ports.reply 0
    obtain ⟨lay, valid, hReady, normal, shortIdx, shortData⟩ := h.failure cut ha
    have li (i : ℕ) (hi : i ≠ ports.reply) : v.index i = view.index i :=
      Memory.putIndex_ne view hi 0
    have l : LowLayout v cap := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · simpa only [li 3 (by decide)] using lay.first
      · simpa only [li 3 (by decide),li 5 (by decide)] using lay.matrixEnd
      · simpa only [li 5 (by decide),li 6 (by decide)] using lay.directionEnd
      · simpa only [li 6 (by decide),li 7 (by decide)] using lay.centerEnd
      · simpa only [li 7 (by decide)] using lay.room
      · simpa only [li 344 (by decide)] using lay.cap
    have test : (Cond.scalarLT 311 310).test view = true := by simp [Cond.test,vf,flag,ha]
    have zero : ratBits (0 : ℚ) ≤ W := by
      have hs : ratBits (u.data 311) ≤ W := safe 311
      rw [h.zero] at hs
      exact hs
    obtain ⟨t, rtime, hrtime, wipeRun, data, cleared, index⟩ :=
      wipe_correct_tight (fun q : ℚ => ratBits q ≤ W) v (tags 0).safe_end zero l
    have idx (j : ℕ) (hj : j ∉ scratch) : t.index j = view.index j := by
      have h348 : j ≠ 348 := fun he => hj (by simp [scratch,he])
      have h350 : j ≠ 350 := fun he => hj (by simp [scratch,he])
      exact (index j h348 h350).trans (outTag j hj)
    have sameLive (j : ℕ) : live v j ↔ live view j := by
      simp only [live,li 3 (by decide),li 5 (by decide),li 6 (by decide),li 7 (by decide)]
    have kept (j : ℕ) (hj : cap < j ∨ live view j) : t.data j = view.data j := by
      have hv : cap < j ∨ live v j := by simpa only [sameLive] using hj
      exact data j hv
    have idxLow (j : ℕ) (hj : j ≤ indexCap) : t.index j = view.index j := idx j (low hj)
    obtain ⟨fr,hSnap,hRes⟩ := keep idx (fun j hj => kept j (.inl hj))
    have reply : t.index ports.reply = 0 := by
      simpa [v,ports] using index ports.reply (by decide) (by decide)
    have holdA (i j : Fin D) : t.data (geo.A+i.val*D+j.val) = view.data (geo.A+i.val*D+j.val) := by
      apply kept _; right; left
      change view.index 3 ≤ _ ∧ _ < view.index 5
      have poss := Nat.mul_le_mul_right D (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at poss
      have hj := j.isLt
      rw [hReady.1.2.1,hReady.1.2.2.2.1]
      obtain ⟨_,ha,hu,_,_,_⟩ := valid
      omega
    have holda (i : Fin D) : t.data (geo.a+i.val) = view.data (geo.a+i.val) := by
      apply kept _; right; left
      change view.index 3 ≤ _ ∧ _ < view.index 5
      rw [hReady.1.2.1,hReady.1.2.2.2.1]
      obtain ⟨_,ha,hu,_,_,_⟩ := valid
      have hi := i.isLt
      omega
    have holdc (i : Fin D) : t.data (geo.c+i.val) = view.data (geo.c+i.val) := by
      apply kept _; right; right
      change view.index 6 ≤ _ ∧ _ < view.index 7
      rw [hReady.1.2.2.2.2.1,hReady.1.2.2.2.2.2.1]
      obtain ⟨_,_,_,_,hc,_⟩ := valid
      have hi := i.isLt
      omega
    have outReady : Ready r (source G R) geo k t := by
      refine ⟨?_, ?_, ?_⟩
      · simpa only [V5EllipsoidStepRAM.Addresses, idxLow 0 (by decide), idxLow 3 (by decide),
          idxLow 4 (by decide), idxLow 5 (by decide), idxLow 6 (by decide), idxLow 7 (by decide),
          idxLow 8 (by decide), idxLow 40 (by decide), idxLow 41 (by decide), idxLow 42 (by decide),
          idxLow 43 (by decide), idxLow 44 (by decide)] using hReady.1
      · rw [← hReady.2.1]
        funext i j
        exact holdA i j
      · rw [← hReady.2.2]
        funext i
        exact holdc i
    have run := eRestore.seq (Fragment.Run.branchTrue test
      ((tags 0).seq (Fragment.Run.ofBlock wipeRun)) (tagged 1))
    refine ⟨t, run.mono (by omega), fr, hSnap, ?_, hRes⟩
    have hAns : first r (centre r G R k) (paths G R (centre r G R k)) = some cut := ha
    simp only [V5NativeShortQuery.Packed, hAns]
    refine ⟨reply, outReady, fun i => (holda i).trans (normal i),
      fun j hj => (idxLow j hj).le.trans (shortIdx j hj), ?_⟩
    intro i hi
    by_cases inside : live view i
    · rw [kept i (.inr inside)]
      exact shortData i hi inside
    · have hout : ¬ live v i := fun hIn => inside ((sameLive i).mp hIn)
      rw [cleared i hi hout]
      exact smallZero k


end EF1FPO.StronglyPolynomial.TrialPacking
