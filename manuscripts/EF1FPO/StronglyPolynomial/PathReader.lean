import EF1FPO.StronglyPolynomial.UniversalEdgeTape
import EF1FPO.StronglyPolynomial.TightPathEmission
import EF1FPO.StronglyPolynomial.TightPathsRAMABI
import EF1FPO.StronglyPolynomial.NativeShortQuery

/-! Materialize the roster and extract the candidate from the exact integer point. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.Reader

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open Correct
open V5NativeShortQuery (Snap snapIter snapStop)

abbrev R : V5TightPathsRAM.Ports := Universal.extraction
abbrev A : Universal.Ports := Universal.materializer

def fragment : Fragment := (Universal.fragment A R).seq (V5TightPathsRAM.fragment R)

instance : fragment.FixedAccess := by
  unfold fragment Universal.fragment V5TightPathsRAM.fragment
  infer_instance

def cost (n D : ℕ) : ℕ := Universal.clock n D + clock n (Universal.numEdges n D)

def roster (n D : ℕ) : V5NativeShortQuery.Roster n D :=
  pureRoster (Universal.edges n D)

def Metadata {n D : ℕ} (m : Mem) (tape : V5ReplayRosterRAM.Tape n D) (q : ℕ) : Prop :=
  q = R.left ∨ q = R.right ∨
    (∃ (b : Bool) (i : Fin n), q = directory R m b+i.val ∨ q = header R m b i.val) ∨
    q = snapIter ∨ q = snapStop ∨
    q = (V5ReplayRosterRAM.left 260).primEnd ∨
    (∃ b, q = (V5ReplayRosterRAM.ports 260 b).coordEnd) ∨
    ∃ e : Fin D, q = tape.primitive+e.val

structure Ready {n D : ℕ} (m : Mem) (tape : V5ReplayRosterRAM.Tape n D) (B W : ℕ) : Prop where
  materialize : Universal.Setup A R m n D
  discovery : DiscoverLayout R m n (Universal.numEdges n D)
  emit : EmitLayout R m n
  preserveMaterialize : ∀ q, Metadata m tape q → ¬ Universal.write A R m n D q
  preserveExtract : ∀ q, Metadata m tape q → ¬ IndexWrite R m q
  directory : ∀ b, directory R m b = tape.directory b
  headers : ∀ b (i : Fin n), header R m b i.val = tape.header b i
  heads : ∀ b (i : Fin n), head R m b i.val = tape.head b i
  ends : m.index (V5ReplayRosterRAM.left 260).primEnd = tape.primitive+D ∧
    ∀ b, m.index (V5ReplayRosterRAM.ports 260 b).coordEnd = tape.directory b+n
  primitive : ∀ e : Fin D, m.index (tape.primitive+e.val) = tape.encode e
  factorAddress : ∀ e : Fin D, tape.encode e = m.index A.factors+e.val
  valueFree : ∀ i : Fin n, ¬ ScalarWrite R (m.index 74+i.val)
  costFree : ∀ e : Fin D, ¬ ScalarWrite R (m.index A.costs+e.val)
  width : width B ≤ W

def IndexEffect {n D : ℕ} (m t : Mem) : Prop :=
  ∀ q, ¬ Universal.write A R m n D q → ¬ IndexWrite R m q → t.index q = m.index q

private theorem metadata (m u : Mem) {n D B W : ℕ} {tape : V5ReplayRosterRAM.Tape n D}
    (ready : Ready m tape B W) (frame : ∀ q, ¬ Universal.write A R m n D q → u.index q = m.index q) :
    (∀ b, directory R u b = directory R m b) ∧
    (∀ b (i : Fin n), header R u b i.val = header R m b i.val) ∧
    ∀ b (i : Fin n), head R u b i.val = head R m b i.val := by
  have hold (q : ℕ) (eq : Metadata m tape q) : u.index q = m.index q :=
    frame _ (ready.preserveMaterialize _ eq)
  have dir (b : Bool) : directory R u b = directory R m b := by
    cases b
    · exact hold _ (.inl rfl)
    · exact hold _ (.inr (.inl rfl))
  have h (b : Bool) (i : Fin n) : header R u b i.val = header R m b i.val := by
    rw [header,dir]
    exact hold _ (.inr (.inr (.inl ⟨b,i,.inl rfl⟩)))
  exact ⟨dir,h,fun b i => by
    rw [head,h]
    exact hold _ (.inr (.inr (.inl ⟨b,i,.inr rfl⟩)))⟩

theorem run {n D B W : ℕ} (m : Mem) (tape : V5ReplayRosterRAM.Tape n D)
    (G : V5NativeShortQuery.System n D) (c : Fin D → ℤ) (y : Fin n → ℤ)
    (ready : Ready m tape B W) (safe : Safe W m) (coord : Values m y)
    (costs : ∀ e : Fin D, m.data (m.index A.costs+e.val) = (c e : ℚ))
    (greatest : G.Greatest (fun e => (c e : ℝ)) (fun i => (y i : ℝ)))
    (small : (∀ i, (y i).natAbs ≤ 2^B) ∧ ∀ e, (c e).natAbs ≤ 2^B) :
    ∃ t, Reader.fragment.Run (fun q : ℚ => ratBits q ≤ W) m (cost n D) t ∧
      IndexEffect (n := n) (D := D) m t ∧
      (∀ q, ¬ ScalarWrite R q → t.data q = m.data q) ∧
      V5ReplayRosterRAM.Resident tape 260 (V5TightPaths.packet (roster n D) c y).1 t := by
  let xs := Universal.edges n D
  let cb := fun e : Fin D => m.index A.costs+e.val
  let enc := fun e : Fin D => m.index A.factors+e.val
  obtain ⟨u,load,data,frame,res⟩ := Universal.materialize A R m n D W c ready.materialize safe costs
  have hold (q : ℕ) (eq : Metadata m tape q) : u.index q = m.index q :=
    frame _ (ready.preserveMaterialize _ eq)
  have param (q : ℕ) (mem : q ∈ Universal.params A R) : u.index q = m.index q :=
    frame q (ready.materialize.inputs _ mem)
  have dim := param 76 (by simp [Universal.params])
  have forest := param R.forest (by simp [Universal.params])
  have ebase := param R.edges (by simp [Universal.params])
  have vals := param 74 (by simp [Universal.params])
  obtain ⟨dirEq,hdrEq,headEq⟩ := metadata m u ready frame
  have rowEq (i : ℕ) : row R u i = row R m i := by simp [row,forest]
  have discoverEq (q : ℕ) : DiscoverWrite R u n q = DiscoverWrite R m n q := by
    simp [DiscoverWrite,ForestCell,rowEq]
  have emitEq (q : ℕ) : EmitCell R u n q = EmitCell R m n q := by
    simp [EmitCell,hdrEq,headEq]
  have writeEq (q : ℕ) : IndexWrite R u q = IndexWrite R m q := by
    unfold IndexWrite
    rw [dim,ready.discovery.dim,rowEq,rowEq]
    have e := emitEq q
    unfold EmitCell at e
    rw [e]
  have discover : DiscoverLayout R u n xs.length := by
    refine ⟨dim.trans ready.discovery.dim,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [forest] using ready.discovery.rowsHigh
    · simpa only [discoverEq] using ready.discovery.sizeFree
    · simpa only [discoverEq] using ready.discovery.forestFree
    · simpa only [discoverEq] using ready.discovery.edgesFree
    · simpa only [discoverEq] using ready.discovery.countFree
    · simpa only [discoverEq] using ready.discovery.valueFree
    · simpa only [discoverEq] using ready.discovery.leftFree
    · simpa only [discoverEq] using ready.discovery.rightFree
    · simpa only [xs,Universal.size,discoverEq,ebase] using ready.discovery.wireFree
  have emit : EmitLayout R u n := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [emitEq] using ready.emit.sizeFree
    · simpa only [emitEq] using ready.emit.leftFree
    · simpa only [emitEq] using ready.emit.rightFree
    · simpa only [discoverEq,emitEq,dirEq] using ready.emit.directoryFree
    · simpa only [discoverEq,emitEq,hdrEq] using ready.emit.headPtrFree
    · simpa only [discoverEq,hdrEq] using ready.emit.lengthFree
    · simpa only [discoverEq,headEq] using ready.emit.nameFree
    · simpa only [Function.Injective,hdrEq] using ready.emit.lengthsApart
    · simpa only [Function.Injective,headEq] using ready.emit.namesApart
    · simpa only [hdrEq,headEq] using ready.emit.crossApart
  have vu : Values u y := ⟨dim.trans coord.1,by simpa only [vals,data] using coord.2⟩
  obtain ⟨t,walk,tr,hn⟩ := fragment_correct R u xs cb enc c y G (Universal.covers G) greatest discover emit vu
    res load.safe_end ready.width (by simpa only [vals] using ready.valueFree) ready.costFree small
  have replay : ∀ q, Metadata m tape q → t.index q = m.index q := fun q h =>
    (tr.1 _ (by rw [writeEq]; exact ready.preserveExtract _ h)).trans (hold _ h)
  have ends : t.index (V5ReplayRosterRAM.left 260).primEnd = tape.primitive+D ∧
      ∀ b, t.index (V5ReplayRosterRAM.ports 260 b).coordEnd = tape.directory b+n := by
    constructor
    · exact (replay _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans ready.ends.1
    · intro b
      exact (replay _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b,rfl⟩)))))))).trans (ready.ends.2 b)
  have prime (e : Fin D) : t.index (tape.primitive+e.val) = tape.encode e :=
    (replay _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨e,rfl⟩)))))))).trans (ready.primitive e)
  have names : NamesAt R u t tape.encode (V5TightPaths.packet (roster n D) c y).1 := by
    have eq : enc = tape.encode := funext (fun e => (ready.factorAddress e).symm)
    rw [eq] at hn
    exact hn
  have res := replay_resident R 260 u t _ tape names
    (fun b => (dirEq b).trans (ready.directory b))
    (fun b i => (hdrEq b i).trans (ready.headers b i))
    (fun b i => (headEq b i).trans (ready.heads b i)) ends.1 ends.2 prime
  refine ⟨t,?_,?_,?_,res⟩
  · simpa only [Reader.fragment,cost,xs,Universal.size] using load.seq walk
  · intro q h₁ h₂
    exact (tr.1 _ (writeEq q ▸ h₂)).trans (frame _ h₁)
  · intro q hq
    exact (tr.2 _ hq).trans (congrFun data q)

end EF1FPO.V5TightPathsRAM.Reader
