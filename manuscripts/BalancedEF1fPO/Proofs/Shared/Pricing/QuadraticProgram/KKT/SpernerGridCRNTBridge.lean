import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerGridVertex
import Algorithms.Complexity.Kuhn.Triangulation.SpernerLatticeN

/-!
# Binary-bounded FE grid points and CRNT's Kuhn-cell vertices

CRNT's geometric triangulation uses nonnegative natural barycentric vectors.
The FE effective representation stores the same coordinates in bounded `Fin`
fields. These exact inverse maps let us reuse CRNT's mathematical cell proofs
while keeping an explicit coordinate-width bound for circuit encodings.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

@[ext] theorem SpernerGridVertex.ext {n q : ℕ}
    {v w : SpernerGridVertex n q} (h : v.coord = w.coord) : v = w := by
  cases v with
  | mk vc hv =>
    cases w with
    | mk wc hw =>
      cases h
      rfl

/-- Forget the fixed-width bounds, obtaining CRNT's lattice point. -/
def SpernerGridVertex.toCRNTPt {d q : ℕ}
    (v : SpernerGridVertex (d + 1) q) : Pt d q :=
  ⟨fun i => (v.coord i).val, v.sum_eq⟩

/-- Bound a CRNT coordinate by the total barycentric mass. -/
theorem crntPt_coord_le {d q : ℕ} (p : Pt d q) (i : Fin (d + 1)) :
    p.1 i ≤ q := by
  have hle : p.1 i ≤ ∑ j, p.1 j := by
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa [p.2] using hle

/-- Equip CRNT's lattice point with fixed-width FE coordinates. -/
def SpernerGridVertex.ofCRNTPt {d q : ℕ}
    (p : Pt d q) : SpernerGridVertex (d + 1) q :=
  { coord := fun i => ⟨p.1 i, by have h := crntPt_coord_le p i; omega⟩
    sum_eq := p.2 }

/-- The two barycentric point representations are exactly inverse. -/
theorem SpernerGridVertex.of_toCRNTPt {d q : ℕ}
    (v : SpernerGridVertex (d + 1) q) :
    ofCRNTPt v.toCRNTPt = v := by
  apply SpernerGridVertex.ext
  funext i
  apply Fin.ext
  rfl

/-- The two barycentric point representations are exactly inverse. -/
theorem SpernerGridVertex.to_ofCRNTPt {d q : ℕ}
    (p : Pt d q) :
    (ofCRNTPt p).toCRNTPt = p := by
  apply Pt.ext
  funext i
  rfl

/-- A mathematical Kuhn-cell vertex expressed in FE's bounded coordinates. -/
def kuhnCellFEVertex {d q : ℕ} (c : Cell d q)
    (k : Fin (d + 1)) : SpernerGridVertex (d + 1) q :=
  SpernerGridVertex.ofCRNTPt (c.vertex k)

/-- The fixed-width representation preserves distinct cell vertices. -/
theorem kuhnCellFEVertex_injective {d q : ℕ} (c : Cell d q) :
    Function.Injective (kuhnCellFEVertex c) := by
  intro k l h
  apply c.vertex_injective
  have h' := congrArg SpernerGridVertex.toCRNTPt h
  simpa [kuhnCellFEVertex, SpernerGridVertex.to_ofCRNTPt] using h'

/-- Every coordinate of every Kuhn-cell vertex fits the mesh bit width. -/
theorem kuhnCellFEVertex_coord_size_le {d q : ℕ}
    (c : Cell d q) (k i : Fin (d + 1)) :
    Nat.size ((kuhnCellFEVertex c k).coord i).val ≤ Nat.size q :=
  (kuhnCellFEVertex c k).coord_size_le i

end FairDivision.FE
