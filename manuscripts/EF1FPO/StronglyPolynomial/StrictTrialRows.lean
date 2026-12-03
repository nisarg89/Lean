import EF1FPO.StronglyPolynomial.StrictCell
import EF1FPO.StronglyPolynomial.StrictMasses
import EF1FPO.StronglyPolynomial.TrackedRows
import EF1FPO.StronglyPolynomial.CaptureNormalize

/-! Attach the chronological list of positive strict comparison roots to one
physical normalized callback request, including its ordinal capture. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace EF1FPO.StrictTrialRows

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5DecisionSystem (Primitive decisionSystem)
open V5RivalLevelsRAM (Mem)
open V5NativeGridCodec (WidthPredicate)
open V5NativeCallback (Layout Persistent)
open V5RamSize (Height)

def reference (base : Mem) (slot : Option ℕ) (old : List ℚ) : Mem :=
  let hit := V5StrictRecorder.rootAt old slot
  ((base.putIndex 686 (if slot.isSome then old.length else 0)).putIndex 688
    (if hit.isSome then 1 else 0)).putData (base.index 690) (hit.getD 0)

def rowRoots {I : Instance} (d : V5DecisionAlgorithm.Input I) (c : Primitive I → ℚ)
    (C : ℕ) (x : I.Agent → ℚ) (i : I.Agent) : List ℚ :=
  StrictEvaluator.rootsAt d c x i (-(3*(C : ℚ)+1))

def rowHistory {I : Instance} (d : V5DecisionAlgorithm.Input I) (c : Primitive I → ℚ)
    (C : ℕ) (x : I.Agent → ℚ) (old : List ℚ) (j : ℕ) : List ℚ :=
  old ++ ((List.finRange I.n).take j).flatMap (rowRoots d c C x)

def cellFragment : Fragment := .seq StrictCell.fragment CaptureNormalize.fragment
def fragment : Fragment := ShortRows.row cellFragment
def clock (I : Instance) (N : ℕ) : ℕ := ShortRows.clock I.n N (StrictCell.clock I+4)

structure Placement (I : Instance) (L : Layout) (base : Mem) : Prop where
  low : L.dataLo = 64
  after : base.index 690 < L.send
  capture : 65 ≤ base.index 690
  replyAfterSend : L.send ≤ base.index 74
  replyBeforePoint : base.index 74+I.n ≤ base.index 104
  pointAfterSend : L.send ≤ base.index 104
  pointBeforeWeights : base.index 104+I.n ≤ base.index 588
  high : 1024 ≤ base.index 588
  recordAfter : base.index 588 ≤ base.index 590
  saved : ∀ r, L.saved r → r ≠ 686 → r ≠ 688 →
    ¬StrictCell.volatileIndex r ∧ r ≠ 730 ∧
      (r%2=1 ∨ r < base.index 590 ∨ base.index 590+6*(I.n*I.m) ≤ r)

theorem index_reference (base : Mem) (slot : Option ℕ) (old : List ℚ) (r : ℕ)
    (h₁ : r ≠ 686) (h₂ : r ≠ 688) : (reference base slot old).index r = base.index r := by
  simp [reference,h₁,h₂]

theorem data_reference (base : Mem) (slot : Option ℕ) (old : List ℚ) (r : ℕ)
    (h : r ≠ base.index 690) : (reference base slot old).data r = base.data r := by
  simp [reference,h]

theorem prefix_succ {I : Instance} (d : V5DecisionAlgorithm.Input I) (c : Primitive I → ℚ)
    (C : ℕ) (x : I.Agent → ℚ) (old : List ℚ) (i : I.Agent) :
    rowHistory d c C x old (i.val+1) = rowHistory d c C x old i.val ++ rowRoots d c C x i := by
  have h : i.val < (List.finRange I.n).length := by simpa using i.isLt
  unfold rowHistory
  rw [List.take_succ_eq_append_getElem h]
  simp [List.append_assoc]

theorem external_reference (base m : Mem) (slot : Option ℕ) (old : List ℚ) (L : Layout)
    (res : Persistent L (reference base slot old) m) (six : L.saved 686) (eight : L.saved 688)
    (ten : L.saved 690) (within : L.dataLo ≤ base.index 690 ∧ base.index 690 < L.send) :
    RecordedRivals.External m slot old := by
  have idx := (res.2.2.1 690 ten).trans (index_reference base slot old 690 (by decide) (by decide))
  have keep := res.2.2.2 (base.index 690) within.1 within.2
  refine ⟨(res.2.2.1 686 six).trans (by simp [reference]),?_⟩
  rw [idx,res.2.2.1 688 eight,keep]
  cases found : V5StrictRecorder.rootAt old slot <;> simp [reference,found]

private theorem value_height {I : Instance} (c : Primitive I → ℚ) (x : I.Agent → ℚ) (H : ℕ)
    (base : ∀ p, Height H (c p)) (step : ∀ j p, Height H (x j+c p)) :
    ∀ e : V5Trial.Expr I.Agent (Primitive I), Height H (e.eval c x) := by
  intro e
  induction e with
  | leaf l =>
    obtain ⟨target,p⟩ := l
    cases target with
    | none => exact base p
    | some j => exact step j p
  | min a b ha hb =>
    change Height H (min (a.eval c x) (b.eval c x))
    by_cases h : a.eval c x ≤ b.eval c x
    · simpa only [min_eq_left h] using ha
    · simpa only [min_eq_right (le_of_not_ge h)] using hb
  | max a b ha hb =>
    change Height H (max (a.eval c x) (b.eval c x))
    by_cases h : a.eval c x ≤ b.eval c x
    · simpa only [max_eq_right h] using hb
    · simpa only [max_eq_left (le_of_not_ge h)] using ha

theorem cell (I : Instance) (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I) (q : ℚ)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (L : Layout) (base : Mem) (slot : Option ℕ)
    (old : List ℚ) (C U H Hg W : ℕ) (place : Placement I L base)
    (setup : ∀ j, StrictCell.Setup I d q c L (reference base slot (rowHistory d c C x old j)) C Hg W)
    (matched : d.Matches f) (pos : 0 < q)
    (ordinal : ∀ k, slot=some k → base.index 700=k)
    (mode : base.index 702 = if slot.isSome then 1 else 0)
    (term : ∀ p, Height H (c p))
    (leaf : ∀ z, -(C:ℚ) ≤ z → z ≤ C → Height U z → ∀ p, Height H (z+c p))
    (wide : 3+2*H ≤ W) :
    TrackedRows.Cell ((decisionSystem f (q : ℝ)).eval c) x cellFragment L
      (fun j => reference base slot (rowHistory d c C x old j)) C U H W (StrictCell.clock I+4) := by
  constructor
  intro i s m bounds heights good resident cur prec answer point
  let h := rowHistory d c C x old i.val
  let h' := rowHistory d c C x old (i.val+1)
  let ref := reference base slot h
  let ref' := reference base slot h'
  let read := setup i.val
  have rI (r : ℕ) (h₁ : r ≠ 686) (h₂ : r ≠ 688) : ref.index r = base.index r :=
    index_reference _ _ _ _ h₁ h₂
  have rI' (r : ℕ) (h₁ : r ≠ 686) (h₂ : r ≠ 688) : ref'.index r = base.index r :=
    index_reference _ _ _ _ h₁ h₂
  have out (r : ℕ) (h₁ : r ≠ 686) (h₂ : r ≠ 688) (keep : L.saved r) :
      m.index r = base.index r := (resident.2.2.1 r keep).trans (rI r h₁ h₂)
  have external := external_reference base m slot h L resident
    (read.read 686 (by decide)) (read.read 688 (by decide)) (read.read 690 (by decide))
    ⟨by rw [place.low]; exact Nat.le_of_succ_le place.capture,place.after⟩
  have rw560 : ref.index 104 = base.index 104 := rI _ (by decide) (by decide)
  have indexPoint : (reference base slot (rowHistory d c C x old 0)).index 104 = base.index 104 :=
    index_reference _ _ _ _ (by decide) (by decide)
  have points : ∀ j : I.Agent, m.data (ref.index 104+j.val) = x j := by
    intro j
    simpa only [rw560,indexPoint] using point j
  have follow : ∀ j p, Height H (x j+c p) :=
    fun j p => leaf _ (bounds j).1 (bounds j).2 (heights j) p
  obtain ⟨w,v,t,run,result⟩ := StrictCell.run I d f q c x i slot h L ref m C Hg W read matched pos good resident
    cur points bounds (fun j g => (follow j (.gain i j g)).ratBits.trans wide)
    (fun k hk => (rI _ (by decide) (by decide)).trans (ordinal k hk))
    ((rI _ (by decide) (by decide)).trans mode) external
  have found : RecordedRivals.External t slot h' := by
    have mass := StrictEvaluator.roots_ready d q c x i (-(3*(C : ℚ)+1)) w v
      result.installed result.sentinel result.levels
    unfold h'
    rw [prefix_succ, rowRoots, ← mass]
    exact result.external
  have clearCover : ∀ r, r < 360 ∨ 380 < r →
      ¬RivalRecords.IndexScratch GridCell.recordsPorts r := by
    intro r hr h
    obtain ⟨k,hk,eq⟩ := h
    change r = 360+2*k at eq
    omega
  have notScratch (r : ℕ) (hr : r%2=1) :
      ¬RivalRecords.IndexScratch GridCell.recordsPorts r := by
    rintro ⟨k,hk,eq⟩
    change r = 360+2*k at eq
    omega
  have notOdd (r : ℕ) (lo : 31 ≤ r) (odd : r%2=1) : ¬ StrictCell.volatileIndex r := by
    rintro (a|a|a|a)
    · simp [GridCell.StageWrites] at a; omega
    · simp at a; omega
    · exact notScratch r odd a
    · simp [StrictStage.indexWrites] at a; omega
  have smallFrame (r : ℕ) (rlo : 26 ≤ r) (rhi : r < 1024)
      (outside : r < 360 ∨ 380 < r)
      (hs : ¬GridCell.StageWrites r) (hw : r ∉ ([396,398,400,686,688] : List ℕ))
      (hws : r ∉ StrictStage.indexWrites) : t.index r = m.index r := by
    have r590 := rI 590 (by decide) (by decide)
    exact result.indexFrame r (.inr rlo)
      (by rintro (x|x|x|x); exact hs x; exact hw x; exact clearCover r outside x; exact hws x)
      (.inr (.inl (by rw [r590]; have := place.high; have := place.recordAfter; omega)))
  have baseCap : t.index 690 = base.index 690 :=
    (smallFrame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (out _ (by decide) (by decide) (read.read _ (by decide)))
  obtain ⟨u,finish,recorded,captured,finishData,finishIndex⟩ :=
    CaptureNormalize.run (WidthPredicate W) t run.safe_end (read.clipWidth _ (by simp))
      (by rw [baseCap]; have := place.capture; omega) slot h' found
  have acq (j : ℕ) (hJ : j ≠ 730) : u.index j = t.index j := finishIndex j hJ
  have uCap : u.index 690 = base.index 690 := (acq _ (by decide)).trans baseCap
  have uData (j : ℕ) (lo : 64 ≤ j) (hi : j < base.index 588) (no : j ≠ base.index 690) :
      u.data j = m.data j := by
    rw [finishData _ (by omega) (by rwa [baseCap])]
    exact result.dataFrame j lo (by simpa only [rI 588 (by decide) (by decide)] using hi)
      (by simpa only [rI 690 (by decide) (by decide)] using no)
  have small (r : ℕ) (lo : 26 ≤ r) (hi : r < 1024)
      (outside : r < 360 ∨ 380 < r) (hs : ¬GridCell.StageWrites r)
      (hw : r ∉ ([396,398,400,686,688] : List ℕ)) (hws : r ∉ StrictStage.indexWrites)
      (hnorm : r ≠ 730) : u.index r = m.index r :=
    (acq _ hnorm).trans (smallFrame r lo hi outside hs hw hws)
  have saved (r : ℕ) (hr : L.saved r) : u.index r = ref'.index r := by
    by_cases h₆ : r=686
    · subst r; exact recorded.1.trans (by simp [ref',reference])
    by_cases h₈ : r=688
    · subst r
      have bit := recorded.2
      cases eq : V5StrictRecorder.rootAt h' slot <;> simp [ref',reference,eq] at bit ⊢
      · exact bit
      · exact bit.1
    obtain ⟨hvol,ns,lo⟩ := place.saved r hr h₆ h₈
    have high : 26 ≤ r := by rcases L.savedStable r hr with h|h <;> omega
    refine (acq _ ns).trans ((result.indexFrame _ (.inr high) hvol ?_).trans ((out r h₆ h₈ hr).trans
      (rI' r h₆ h₈).symm))
    simpa only [rI 590 (by decide) (by decide)] using lo
  have ctx : Persistent L ref' u := by
    refine ⟨(small 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans resident.1,
      (small 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans resident.2.1,
      saved,?_⟩
    intro r lo hi
    by_cases special : r=base.index 690
    · subst r
      simpa only [baseCap,ref',reference,Memory.putIndex_data,Memory.putData_same] using captured
    have high : 64 ≤ r := by rwa [place.low] at lo
    have smallR := place.pointAfterSend.trans (Nat.le_add_right (base.index 104) I.n)
    exact (uData r high (by have := place.pointBeforeWeights; omega) special).trans
      ((resident.2.2.2 r lo hi).trans ((data_reference base slot h r special).trans
        (data_reference base slot h' r special).symm))
  have before74 : (reference base slot (rowHistory d c C x old 0)).index 74 = base.index 74 :=
    index_reference _ _ _ _ (by decide) (by decide)
  have boundReply : 64 ≤ base.index 74 := by
    have a := place.capture
    have b := place.after
    have c := place.replyAfterSend
    omega
  have value : u.data 0 = (decisionSystem f (q : ℝ)).eval c x i := by
    rw [finishData 0 (by decide) (by rw [baseCap]; have := place.capture; omega),result.value]
  refine ⟨u,run.seq finish,ctx,value,value_height c x H term follow _,?_,?_,?_,?_,?_,?_⟩
  · exact small ShortRows.cursor (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact small 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact small 98 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro j
    rw [indexPoint]
    have a := place.pointBeforeWeights
    have b := place.pointAfterSend
    have p := place.after
    have c := place.capture
    have k := j.isLt
    exact (uData _ (by omega) (by omega) (by omega)).trans (by simpa only [indexPoint] using point j)
  · intro j hj
    rw [before74]
    have p := place.after
    have a := place.replyBeforePoint
    have b := place.pointBeforeWeights
    have c := place.replyAfterSend
    have k := i.isLt
    exact uData _ (by omega) (by omega) (by omega)
  · intro j lo odd
    have ns : j ≠ 730 := by omega
    exact (acq _ ns).trans (result.indexFrame j (.inl odd) (notOdd j lo odd) (.inl odd))

end EF1FPO.StrictTrialRows
