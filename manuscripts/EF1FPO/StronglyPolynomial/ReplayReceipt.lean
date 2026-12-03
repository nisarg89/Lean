import EF1FPO.StronglyPolynomial.ReplayGeometry
import EF1FPO.StronglyPolynomial.ReplayCutWidth
import EF1FPO.StronglyPolynomial.TrialPacking

/-! Attach the actual latched normal and the retained geometry to the native
reply packer. -/

set_option autoImplicit false

namespace EF1FPO.V5ReplayPairRAM.TrialReplay

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeShortQuery (System Pack capM first centre)
open V5ReplayRosterRAM (Tape)
open EF1FPO.StronglyPolynomial.ShortPacking (restoredHeaders restoreOps live)
open EF1FPO.StronglyPolynomial

def staticHigh {n D : ℕ} (tape : Tape n D) : Prop :=
  ∀ (p : V5Exact.Paths n D) j, j ∈ tape.static 260 p → 72 ≤ j

private theorem restored_high (m : Mem) (j : ℕ) (hj : 72 ≤ j) :
    (restoredHeaders m).index j = m.index j := by
  have ev := Boot.ops_spec (fun _ : ℚ => True) restoreOps m (fun _ => trivial)
  have static : (Boot.program restoreOps).indexWritesBelow 72 = true := by decide
  exact ev.index_frame static hj

theorem receipt {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (geo : V5EllipsoidNativeSearch.Layout) (tape : Tape n D) (I : Set ℕ) (anchor : ℕ → ℕ)
    (base cap k : ℕ) (reference current : Mem)
    (positive : ∀ e, 0 < r e) (high : staticHigh tape)
    (anchored : ∀ j ∈ I, anchor j = reference.index j)
    (h : Select r G tape geo.a geo.c (fun k => Geometry r G geo base cap k I anchor)
      k (V5NativeShortQuery.first r (centre r G (V5TightPathsRAM.Reader.roster n D) k) (pathSource r G k)) current) :
    TrialPacking.Receipt r G (V5TightPathsRAM.Reader.roster n D) geo tape 260 base cap k I reference current := by
  let q := centre r G (V5TightPathsRAM.Reader.roster n D) k
  let p := pathSource r G k
  let view := restoredHeaders current
  obtain ⟨stored,latched,res,geometry⟩ := h
  have equiv : view.data = current.data := Boot.ops_data restoreOps current
  refine ⟨res.frame_on (fun j hj => restored_high current j (high p _ hj)),
    fun j hj => (geometry.held _ hj).trans (anchored _ hj),stored.zero,latched.1,?_⟩
  intro a ha
  have coeff : ∀ i : Fin D, view.data (geo.a+i.val) = ((-(a i) : ℤ) : ℚ) := by
    intro i
    rw [equiv]
    exact latched.2 a ha i
  refine ⟨geometry.layout,geometry.valid,geometry.ready,coeff,geometry.shortIndex,?_⟩
  intro j hj location
  by_cases isNormal : geo.a ≤ j ∧ j < geo.a+D
  · let i : Fin D := ⟨j-geo.a,by omega⟩
    have length : ∀ l, (p l).length ≤ n := (V5TightPaths.packet (V5TightPathsRAM.Reader.roster n D) q (V5NativeShortQuery.point G q)).2
    have addr : j = geo.a+i.val := by dsimp [i]; omega
    rw [addr,coeff i]
    exact first_cut_width r q p positive length k a ha i
  · exact geometry.shortLive j hj location (by omega)

theorem pack_from_replay {n D W : ℕ} (r : Fin D → ℚ) (G : System n D)
    (geo : V5EllipsoidNativeSearch.Layout) (tape : Tape n D) (I S : Set ℕ) (anchor : ℕ → ℕ)
    (base cap : ℕ) (resident : Mem → Prop)
    (positive : ∀ e, 0 < r e) (high : staticHigh tape)
    (anchorHome : ∀ m, resident m → ∀ j ∈ I, anchor j = m.index j)
    (scalar : ∀ i ∈ S, cap < i) (indices : Disjoint TrialPacking.scratch I)
    (paths : ∀ p : V5Exact.Paths n D, Disjoint TrialPacking.scratch (tape.static 260 p))
    (zero : ∀ k, ratBits 0 ≤ V5EllipsoidStepRAM.width D (2*n+2) k) :
    Pack r G (V5TightPathsRAM.Reader.roster n D) geo tape 260 base cap W (12*cap+120) S I resident
      (Select r G tape geo.a geo.c (fun k => Geometry r G geo base cap k I anchor)) TrialPacking.fragment := by
  apply TrialPacking.pack_of_receipt _ _ _ geo tape 260 base cap W S I resident _ scalar indices paths zero
  intro k m u here selected
  exact receipt r G geo tape I anchor base cap k m u positive high (anchorHome _ here) selected

end EF1FPO.V5ReplayPairRAM.TrialReplay
