import EF1FPO.StronglyPolynomial.NativeShortQuery

/-! Continue the native trial after the tracked bit program returns. Preservation
   is relative to the entry with the current recorder installed. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.TrackedTrialTail

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape OracleSpec
open V5EllipsoidLoopRAM (Active Frame Reply)
open V5EllipsoidNativeSearch (ports Ready Cut horizon signedAsk)
open V5NativeShortQuery
open V5NativeGridCodec (CodecSafe WidthPredicate)
open V5ReplayRosterRAM (Tape Resident)

def fragment (bases : V5ReplayRosterRAM.RuntimePorts) (a : ℕ) (service : Block)
    (tight pack : Fragment) : Fragment :=
  tight.seq <| (V5ReplayRosterRAM.runtimeFragment bases a service).seq <|
    pack.seq restoreControl

theorem run {n D W Tt Bs Tk : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (L : V5NativeCallback.Layout)
    (tape : Tape n D) (bases : V5ReplayRosterRAM.RuntimePorts) (a base cap : ℕ) (S I : Set ℕ)
    (resident pointReady replayReady : Mem → Prop) (service : Block) (tight pack : Fragment)
    (positive : ∀ i, 0 < r i)
    (extract : Extract r G R L tape a W Tt S pointReady replayReady tight)
    (replay : RosterService r G R tape bases a W Bs S replayReady service)
    (finish : Pack r G R geo tape a base cap W Tk S I resident replay.Select pack)
    (free : StatusSafe tape a) (k : ℕ) (hk : k < horizon D (capM n))
    (entry m v : Mem) (z : Fin D → ℤ) (y : GridNumerator n)
    (active : Active ports (horizon D (capM n)) k m)
    (ready : Ready r (source G R) geo k m)
    (short : V5ExactSearch.ShortCenter (capM n) (centre r G R k))
    (input : resident m) (point : pointReady entry) (safe : CodecSafe W v)
    (snap : Snap (horizon D (capM n)) k v) (watched : ∀ j ∈ S, v.data j=m.data j)
    (actual : V5NativeShortPoint.IntegerCenterResult G id (centre r G R k)
      (V5ShortScaleRAM.gridAt D k) L entry v z y) :
    ∃ t, (fragment bases a service tight pack).Run (WidthPredicate W) v
      (Tt+(V5ReplayRosterRAM.cost n D Bs+(Tk+3))) t ∧
      Active ports (horizon D (capM n)) k t ∧ Frame S I m t ∧
      Reply ports (Cut r (source G R) geo base cap) (Hit tape a) k (signedAsk r (source G R) k) t := by
  let q := centre r G R k
  let candidates := paths G R q
  let N := horizon D (capM n)
  let P := WidthPredicate W
  obtain ⟨t,tightRun,res,keepT,snapT,identified⟩ := extract.run k hk entry v z y point safe snap actual
  rw [paths_scaled G R q z y (V5ShortScaleRAM.gridAt D k) actual.scaleCosts actual.greatest] at res
  have lengths : ∀ i, (candidates i).length ≤ n := (candidate G R q short).2
  obtain ⟨baseAt,scanLayout,hinit,hstable,hpair⟩ := replay.enter k hk t tightRun.safe_end snapT res identified
  obtain ⟨s,steps,hsteps,scanRun,scanned,resS,idxS,keepS⟩ := V5ReplayRosterRAM.runtimeFragment_correct
    bases tape a candidates service P Bs Sᶜ (shape r q candidates (replay.Select k)) t
    tightRun.safe_end scanLayout res lengths hinit hstable hpair baseAt replay.basesProtected
  have selected : replay.Select k (first r q candidates) s := by
    simpa only [shape,first,(V5ReplayRosterRAM.schedule_rows candidates).1] using scanned
  have snapS : Snap N k s := ⟨(idxS snapIter replay.frame.1).trans snapT.1,
    (idxS snapStop replay.frame.2).trans snapT.2⟩
  have holdS (j : ℕ) (hj : j ∈ S) : s.data j=m.data j :=
    (keepS j (by simpa using hj)).trans ((keepT j hj).trans (watched j hj))
  obtain ⟨w,packRun,fr,snapW,pw,resW⟩ := finish k hk m s active ready input scanRun.safe_end snapS holdS resS selected
  let out := restored w
  have runOut : (fragment bases a service tight pack).Run P v
      (Tt+(V5ReplayRosterRAM.cost n D Bs+(Tk+3))) out :=
    tightRun.seq ((scanRun.mono hsteps).seq (packRun.seq (restore_correct w W packRun.safe_end)))
  have qry := query_first r q G R short
  have verdict : out.index ports.reply=w.index ports.reply := other_index (by decide) (by decide) (by decide)
  refine ⟨out,runOut,restored_active snapW,restored_frame active snapW fr,?_⟩
  cases h : first r q candidates with
  | none =>
    have tag : w.index ports.reply=1 := by
      simpa only [Packed,show first r (centre r G R k) (paths G R (centre r G R k)) = none from h] using pw
    have got : signedAsk r (source G R) k = .inl ((source G R) q short).1 := by
      change (V5ExactSearch.query r (source G R) q).map id Neg.neg = _
      rw [qry,h]
      rfl
    rw [got]
    exact ⟨verdict.trans tag,hit_restore free resW⟩
  | some b =>
    have got : signedAsk r (source G R) k = .inr (-b) := by
      change (V5ExactSearch.query r (source G R) q).map id Neg.neg = _
      rw [qry,h]
      rfl
    have failed := V5ExactSearch.firstCut_sound r q positive _ (V5Exact.record_bounded candidates lengths) b h
    have nonzero : -b ≠ 0 := by
      intro e
      have ze : b=0 := neg_eq_zero.mp e
      have bad := failed.2.1
      simp [ze] at bad
    have packed : w.index ports.reply=0 ∧ Cut r (source G R) geo base cap k (-b) w := by
      simpa only [Packed,Cut,show first r (centre r G R k) (paths G R (centre r G R k)) = some b from h] using pw
    rw [got]
    exact ⟨verdict.trans packed.1,nonzero,restored_cut packed.2⟩

end EF1FPO.StronglyPolynomial.TrackedTrialTail
