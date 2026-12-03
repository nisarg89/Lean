import EF1FPO.StronglyPolynomial.PathReader
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

/-! The fixed trial extraction phase after the cold controller. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.TrialExtraction

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeGridCodec (CodecSafe WidthPredicate)
open V5NativeShortQuery (System Snap centre capM snapIter snapStop)

def endOps : List Boot.AddressOp := [.copy 273 660,.copy 274 662,.copy 279 664]

def endFragment : Fragment := .ofBlock (Boot.program endOps)

def fragment (rewire : Fragment) : Fragment := (rewire.seq endFragment).seq Reader.fragment

def runtimeBases : V5ReplayRosterRAM.RuntimePorts :=
  ⟨666,fun b => if b then 614 else 612⟩

def EndSources {n D : ℕ} (tape : V5ReplayRosterRAM.Tape n D) (m : Mem) : Prop :=
  m.index 660 = tape.primitive+D ∧ m.index 662 = tape.directory false+n ∧ m.index 664 = tape.directory true+n

structure Rewire {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (L : V5NativeCallback.Layout)
    (tape : V5ReplayRosterRAM.Tape n D) (W T : ℕ) (S : Set ℕ) (pointReady replayReady : Mem → Prop)
    (rewire : Fragment) : Prop where
  scalars : ∀ q ∈ S, ¬ ScalarWrite Reader.R q
  run : ∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ entry v z y,
    pointReady entry → CodecSafe W v → Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v →
    V5NativeShortPoint.IntegerCenterResult G id (centre r G (Reader.roster n D) k)
      (V5ShortScaleRAM.gridAt D k) L entry v z y →
    ∃ u B, (rewire.seq endFragment).Run (WidthPredicate W) v T u ∧ (∀ j ∈ S, u.data j = v.data j) ∧
      Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k u ∧
      Reader.Ready u tape B W ∧ Values u y ∧
      (∀ i : Fin D, u.data (u.index Reader.A.costs+i.val) = (z i : ℚ)) ∧
      ((∀ i, (y i).natAbs ≤ 2^B) ∧ ∀ e, (z e).natAbs ≤ 2^B) ∧
      (∀ t, Reader.IndexEffect (n := n) (D := D) u t →
        (∀ q, ¬ ScalarWrite Reader.R q → t.data q = u.data q) →
        V5ReplayRosterRAM.Resident tape 260 (V5TightPaths.packet (Reader.roster n D) z y).1 t →
        replayReady t)

theorem restore_ends {n D W : ℕ} (tape : V5ReplayRosterRAM.Tape n D) (m : Mem)
    (safe : Safe W m) (source : EndSources tape m) :
    ∃ t, endFragment.Run (WidthPredicate W) m 3 t ∧ t.data = m.data ∧
      t.index (V5ReplayRosterRAM.left 260).primEnd = tape.primitive+D ∧
      (∀ b, t.index (V5ReplayRosterRAM.ports 260 b).coordEnd = tape.directory b+n) ∧
      ∀ j, j ≠ 273 → j ≠ 274 → j ≠ 279 → t.index j = m.index j := by
  let t := Boot.applyOps endOps m
  have h : Eval W (Boot.program endOps) m 3 t := Boot.ops_spec (WidthPredicate W) _ _ safe
  refine ⟨t,Fragment.Run.ofBlock h,Boot.ops_data _ _,?_,?_,?_⟩
  · simpa [t,endOps,Boot.applyOps,Boot.AddressOp.apply,V5ReplayRosterRAM.left] using source.1
  · intro b
    cases b
    · simpa [t,endOps,Boot.applyOps,Boot.AddressOp.apply,V5ReplayRosterRAM.ports,V5ReplayRosterRAM.left] using source.2.1
    · simpa [t,endOps,Boot.applyOps,Boot.AddressOp.apply,V5ReplayRosterRAM.ports,V5ReplayRosterRAM.right] using source.2.2
  · intro j h1 h2 h3
    simp [t,endOps,Boot.applyOps,Boot.AddressOp.apply,h1,h2,h3]

theorem extract {n D W T : ℕ} (r : Fin D → ℚ) (G : System n D) (L : V5NativeCallback.Layout)
    (tape : V5ReplayRosterRAM.Tape n D) (S : Set ℕ) (pointReady replayReady : Mem → Prop)
    (rewire : Fragment) (h : Rewire r G L tape W T S pointReady replayReady rewire) :
    V5NativeShortQuery.Extract r G (Reader.roster n D) L tape 260 W (T+Reader.cost n D) S pointReady
      replayReady (fragment rewire) := by
  constructor
  intro k hk entry v z y pt safe snap center
  obtain ⟨u,B,rewired,retained,snap',lay,vals,costs,small,finish⟩ :=
    h.run k hk entry v z y pt safe snap center
  have greatest : G.Greatest (fun e => (z e : ℝ)) (fun i => (y i : ℝ)) := center.greatest
  obtain ⟨t,reader,ix,sc,res⟩ := Reader.run u tape G z y lay rewired.safe_end vals costs greatest small
  have metaIter : Reader.Metadata u tape snapIter := by simp [Reader.Metadata]
  have metaStop : Reader.Metadata u tape snapStop := by simp [Reader.Metadata]
  have metaKept (q : ℕ) (hq : Reader.Metadata u tape q) : t.index q = u.index q :=
    ix q (lay.preserveMaterialize _ hq) (lay.preserveExtract _ hq)
  have snapFinal : Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k t :=
    ⟨(metaKept _ metaIter).trans snap'.1,(metaKept _ metaStop).trans snap'.2⟩
  exact ⟨t,rewired.seq reader,res,fun i hi => (sc _ (h.scalars _ hi)).trans (retained _ hi),
    snapFinal,finish t ix sc res⟩

end EF1FPO.V5TightPathsRAM.TrialExtraction
