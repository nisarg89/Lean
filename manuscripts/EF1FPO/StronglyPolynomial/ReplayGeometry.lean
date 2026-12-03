import EF1FPO.StronglyPolynomial.TrialReplay
import EF1FPO.StronglyPolynomial.ShortPacking

/-! The matrix and the center survive the replay service. The signed normal
is the only live geometry slice whose entries the replay service may change. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace EF1FPO.V5ReplayPairRAM.TrialReplay

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeShortQuery (System source capM)
open V5ReplayRosterRAM (Tape IdxFrame)
open EF1FPO.StronglyPolynomial.ShortPacking (LowLayout live restoredHeaders restoreOps)

structure RestoredGeometry {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap k : ℕ) (I : Set ℕ)
    (anchor : ℕ → ℕ) (m : Mem) : Prop where
  arena : 310 < geo.A
  layout : LowLayout m cap
  valid : geo.Valid D
  ready : V5EllipsoidNativeSearch.Ready r (source G (V5TightPathsRAM.Reader.roster n D)) geo k m
  held : ∀ j ∈ I, m.index j = anchor j
  shortIndex : ∀ j ≤ V5EllipsoidNativeSearch.indexCap, m.index j ≤ base
  shortLive : ∀ j ≤ cap, live m j → (j < geo.a ∨ geo.a+D ≤ j) →
    ratBits (m.data j) ≤ V5EllipsoidStepRAM.width D (capM n) k

abbrev Geometry {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap k : ℕ) (I : Set ℕ)
    (anchor : ℕ → ℕ) (m : Mem) : Prop :=
  RestoredGeometry r G geo base cap k I anchor (restoredHeaders m)

private theorem view_frame {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap k : ℕ) (I : Set ℕ)
    (anchor : ℕ → ℕ) (tape : Tape n D) (m0 t0 : Mem)
    (ready : RestoredGeometry r G geo base cap k I anchor m0)
    (index : ∀ j, (j ≤ 71 ∨ j = 344 ∨ j ∈ I) → t0.index j = m0.index j)
    (data : ∀ j, geo.A ≤ j → (j < geo.a ∨ geo.a+D ≤ j) → t0.data j = m0.data j) :
    RestoredGeometry r G geo base cap k I anchor t0 := by
  have idx (j : ℕ) (hj : j ≤ 71) : t0.index j = m0.index j := index j (.inl hj)
  have i0 := idx 0 (by decide)
  have i3 := idx 3 (by decide)
  have i4 := idx 4 (by decide)
  have i5 := idx 5 (by decide)
  have i6 := idx 6 (by decide)
  have i7 := idx 7 (by decide)
  have i8 := idx 8 (by decide)
  have i40 := idx 40 (by decide)
  have i41 := idx 41 (by decide)
  have i42 := idx 42 (by decide)
  have i43 := idx 43 (by decide)
  have i44 := idx 44 (by decide)
  have keep (j : ℕ) (lo : geo.A≤j) (hi : j < geo.a ∨ geo.a+D ≤ j) : t0.data j = m0.data j :=
    data j lo hi
  have fromLow : m0.index 3 = geo.A := ready.ready.1.2.1
  have fromCenter : m0.index 6 = geo.c := ready.ready.1.2.2.2.2.1
  rcases ready.valid with ⟨ha, hb, hc, hd, he, hf⟩
  have valid : geo.Valid D := ⟨ha,hb,hc,hd,he,hf⟩
  have matrix (i j : Fin D) : V5EllipsoidStepRAM.matrix D geo t0 i j =
      V5EllipsoidStepRAM.matrix D geo m0 i j := by
    have ii := i.isLt
    have jj := j.isLt
    have lim : i.val*D+j.val < D*D := by
      have grow := Nat.mul_le_mul_right D (Nat.succ_le_of_lt ii)
      rw [Nat.succ_mul] at grow
      omega
    exact keep _ (by have := ready.arena; omega) (.inl (by omega))
  have center (i : Fin D) : V5EllipsoidStepRAM.center D geo t0 i =
      V5EllipsoidStepRAM.center D geo m0 i :=
    keep _ (by have := ready.arena; omega) (.inr (by omega))
  have oldEntry : V5EllipsoidStepRAM.Addresses D (capM n) k geo m0 := ready.ready.1
  have hReady : V5EllipsoidNativeSearch.Ready r (source G (V5TightPathsRAM.Reader.roster n D)) geo k t0 :=
    ⟨by simpa only [V5EllipsoidStepRAM.Addresses,i0,i3,i4,i5,i6,i7,i8,i40,i41,i42,i43,i44] using oldEntry,
      (funext (fun i => funext (matrix i))).trans ready.ready.2.1,
      (funext center).trans ready.ready.2.2⟩
  refine ⟨ready.arena,?_,valid,hReady,?_,?_,?_⟩
  · have old : LowLayout m0 cap := ready.layout
    have i344 : t0.index 344 = m0.index 344 := by
      -- The dynamic cap header is checked separately by the caller's index frame.
      exact index 344 (.inr (.inl rfl))
    exact ⟨by rw [i3]; exact old.first,by rw [i3,i5]; exact old.matrixEnd,by rw [i5,i6]; exact old.directionEnd,
      by rw [i6,i7]; exact old.centerEnd,by rw [i7]; exact old.room,i344.trans old.cap⟩
  · intro j hj
    exact (index j (.inr (.inr hj))).trans (ready.held _ hj)
  · intro j hj
    have small : j≤71 := by unfold V5EllipsoidNativeSearch.indexCap at hj; omega
    rw [idx j small]
    exact ready.shortIndex j hj
  · intro j hj hl hnor
    have oldLive : live m0 j := by simpa only [live,i3,i5,i6,i7] using hl
    have lo : geo.A≤j := by
      rcases oldLive with ⟨x,_⟩ | ⟨x,_⟩
      · rw [fromLow] at x
        omega
      · rw [fromCenter] at x
        omega
    rw [keep j lo hnor]
    exact ready.shortLive j hj oldLive hnor

theorem geometry_stays_live {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap k : ℕ) (I : Set ℕ)
    (anchor : ℕ → ℕ) (tape : Tape n D) (m t : Mem)
    (ready : Geometry r G geo base cap k I anchor m)
    (index : ∀ j, (j ≤ 71 ∨ j = 344 ∨ j ∈ I) → (restoredHeaders t).index j = (restoredHeaders m).index j)
    (data : ∀ j, geo.A ≤ j → (j < geo.a ∨ geo.a+D ≤ j) → t.data j = m.data j) :
    Geometry r G geo base cap k I anchor t := by
  refine view_frame r G geo base cap k I anchor tape _ _ ready index ?_
  have mt := Boot.ops_data restoreOps m
  have tt := Boot.ops_data restoreOps t
  intro j lo hi
  exact (congrFun tt j).trans ((data j lo hi).trans (congrFun mt j).symm)

theorem geometry_stays {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap k : ℕ) (I : Set ℕ)
    (anchor : ℕ → ℕ) (tape : Tape n D) (m t : Mem)
    (ready : Geometry r G geo base cap k I anchor m)
    (index : ∀ j, (j ≤ 71 ∨ j = 344 ∨ j ∈ I) → (restoredHeaders t).index j = (restoredHeaders m).index j)
    (data : V5ReplayRosterRAM.ScalarFrame (atTape tape geo.a geo.c).writes m t) :
    Geometry r G geo base cap k I anchor t := by
  apply geometry_stays_live r G geo base cap k I anchor tape m t ready index
  intro j lo hi
  exact data j (not_not.mpr ⟨.inr (ready.arena.trans_le lo),hi⟩)

private theorem restore_sources (op : Boot.AddressOp) (h : op ∈ restoreOps) :
    (∃ i, op = .set i 0) ∨ ∃ i j, op = .copy i j ∧ 320 ≤ j ∧ j ≤ 346 := by
  rw [EF1FPO.StronglyPolynomial.ShortPacking.restoreOps,List.mem_append] at h
  rcases h with h | h
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact .inl ⟨j,rfl⟩
  · obtain ⟨⟨i,j⟩,hj,rfl⟩ := List.mem_map.mp h
    simp [EF1FPO.StronglyPolynomial.ShortPacking.geometrySave] at hj
    rcases hj with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
      exact .inr ⟨i,j,rfl,by omega,by omega⟩

theorem restored_agrees (m t : Mem) (j : ℕ)
    (one : t.index j = m.index j)
    (sources : ∀ i, 320 ≤ i → i ≤ 346 → t.index i = m.index i) :
    (restoredHeaders t).index j = (restoredHeaders m).index j := by
  let keeps := fun i => i = j ∨ (320 ≤ i ∧ i ≤ 346)
  have indep (ls : List Boot.AddressOp)
      (contain : ∀ op ∈ ls, op ∈ restoreOps) (s v : Mem)
      (eq : ∀ i, keeps i → v.index i = s.index i) :
      ∀ i, keeps i → (Boot.applyOps ls v).index i = (Boot.applyOps ls s).index i := by
    induction ls generalizing s v with
    | nil => exact eq
    | cons op ls ih =>
      have step : ∀ i, keeps i → (op.apply v).index i = (op.apply s).index i := by
        intro i hr
        obtain ⟨d,rfl⟩ | ⟨d,p,rfl,hp,hi⟩ := restore_sources op (contain _ (by simp))
        · by_cases ec : i = d
          · simp [Boot.AddressOp.apply,ec]
          · simp [Boot.AddressOp.apply,ec,eq i hr]
        · by_cases ec : i = d
          · simp [Boot.AddressOp.apply,ec,eq p (.inr ⟨hp,hi⟩)]
          · simp [Boot.AddressOp.apply,ec,eq i hr]
      exact ih (fun a ha => contain a (List.mem_cons_of_mem _ ha)) _ _ step
  apply indep restoreOps (fun _ h => h) m t _ j (.inl rfl)
  intro i hs
  rcases hs with rfl | h
  · exact one
  · exact sources i h.1 h.2

theorem geometry_frame {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap : ℕ) (I : Set ℕ)
    (anchor : ℕ → ℕ) (tape : Tape n D)
    (protect : ∀ i, (i ≤ 71 ∨ (320 ≤ i ∧ i ≤ 346) ∨ i ∈ I) →
      i ∉ indices tape ∪ V5ReplayRosterRAM.serviceSlots 260) :
    ∀ k {m t}, IdxFrame (indices tape ∪ V5ReplayRosterRAM.serviceSlots 260) m t →
      V5ReplayRosterRAM.ScalarFrame (atTape tape geo.a geo.c).writes m t →
      Geometry r G geo base cap k I anchor m → Geometry r G geo base cap k I anchor t := by
  intro k m t frame data h
  refine geometry_stays r G geo base cap k I anchor tape m t h ?_ data
  intro j hj
  have bound : j ≤ 71 ∨ (320 ≤ j ∧ j ≤ 346) ∨ j ∈ I := by
    rcases hj with hs | (rfl | hs)
    · exact .inl hs
    · exact .inr (.inl ⟨by decide,by decide⟩)
    · exact .inr (.inr hs)
  exact restored_agrees m t j (frame _ (protect _ bound)) (fun i lo hi =>
    frame _ (protect _ (.inr (.inl ⟨lo,hi⟩))))

end EF1FPO.V5ReplayPairRAM.TrialReplay
