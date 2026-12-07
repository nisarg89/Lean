import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalTubeSearch
import Mathlib.Tactic

/-!
# A complete finite local route search for rational End-of-Line queries

The local algorithm rounds two blocks, asks the two source pointers for
candidate edges, and tests the six resulting segment phases by the exact
rational interval test. Every routed segment within the chosen radius is
found. The output list always has at most six entries, independent of the
number of graph vertices. Narrow successful routes must be equal or incident.
This is an implemented local geometry routine; construction of the final
StrongSperner displacement/coloring is a separate remaining proof.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace FiniteLocalRoutes

/-- Rational thresholding is executable and agrees with quarter-separated
binary node coordinates. -/
def roundedBlock {N : ℕ} (x : Fin N → ℚ) : Fin N → Bool :=
  fun i => decide ((1 : ℚ) / 2 < x i)

/-- A closed rational tube of radius less than one quarter recovers every
fixed binary block exactly, including threshold tie cases. -/
theorem roundedBlock_of_close {N : ℕ} (x : Fin N → ℚ) (u : Fin N → Bool)
    (r : ℚ) (hr : r < 1 / 4)
    (hClose : ∀ i, |x i - RationalTube.bit (u i)| ≤ r) : roundedBlock x = u := by
  funext i
  have h := hClose i
  rw [abs_le] at h
  cases hu : u i
  · have hx : ¬ (1 : ℚ) / 2 < x i := by
      simp only [RationalTube.bit, hu, Bool.false_eq_true, ↓reduceIte] at h
      linarith
    change decide ((1 : ℚ) / 2 < x i) = false
    exact decide_eq_false hx
  · have hx : (1 : ℚ) / 2 < x i := by
      simp only [RationalTube.bit, hu, ↓reduceIte] at h
      linarith
    change decide ((1 : ℚ) / 2 < x i) = true
    exact decide_eq_true hx

/-- Candidate construction evaluates one successor and one predecessor. -/
def edges {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) : List ((Fin N → Bool) × (Fin N → Bool)) :=
  let u := roundedBlock (x 0)
  let v := roundedBlock (x 2)
  [(u, S u), (P v, v)]

/-- Every actual closed segment tube appears in the two-edge search.
The proof covers all phases and all graph components. -/
theorem edge_mem_of_tube {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool) (hEdge : IsEdge P S u v)
    (phase : Phase) (r t : ℚ) (hr : r < 1 / 4)
    (hTube : RationalTube.ClosedTube x u v phase r t) : (u, v) ∈ edges P S x := by
  cases phase with
  | first =>
      have hSource : roundedBlock (x 0) = u := by
        apply roundedBlock_of_close (x 0) u r hr
        intro i
        simpa [RationalTube.point] using hTube 0 i
      simp [edges, hSource, hEdge.1]
  | middle =>
      have hSource : roundedBlock (x 0) = u := by
        apply roundedBlock_of_close (x 0) u r hr
        intro i
        simpa [RationalTube.point] using hTube 0 i
      simp [edges, hSource, hEdge.1]
  | last =>
      have hTarget : roundedBlock (x 2) = v := by
        apply roundedBlock_of_close (x 2) v r hr
        intro i
        have h := hTube 2 i
        change |x 2 i - RationalTube.bit (v i)| ≤ r at h
        exact h
      simp [edges, hTarget, hEdge.2.1]

/-- A route record contains only its two binary labels and segment phase. -/
abbrev Route (N : ℕ) := ((Fin N → Bool) × (Fin N → Bool)) × Phase

/-- Exactly three phases are tested for each of the two candidate edges. -/
def phases : List Phase := [.first, .middle, .last]

@[simp] theorem mem_phases (phase : Phase) : phase ∈ phases := by
  cases phase <;> simp [phases]

/-- The six candidates are fixed in a deterministic order. -/
def candidates {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) : List (Route N) :=
  (edges P S x).flatMap (fun e => phases.map (fun phase => (e, phase)))

@[simp] theorem candidates_length {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (x : Fin 3 → Fin N → ℚ) :
    (candidates P S x).length = 6 := by
  simp [candidates, edges, phases]

theorem mem_candidates_iff {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool) (phase : Phase) :
    ((u, v), phase) ∈ candidates P S x ↔ (u, v) ∈ edges P S x := by
  simp [candidates, List.mem_flatMap, List.mem_map]

/-- The retained edge test uses finite Boolean-function equality. -/
instance isEdgeDecidable {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) : Decidable (IsEdge P S u v) := by
  unfold IsEdge
  infer_instance

/-- The actual acceptance predicate evaluates only pointer equalities and
the finite rational interval test, never an existential real predicate. -/
def accepts {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) (route : Route N) : Bool :=
  decide (IsEdge P S route.1.1 route.1.2) &&
    RationalTube.test x route.1.1 route.1.2 route.2 r

/-- The complete local search, of size at most six on every rational
query, including invalid graph pointers and queries outside the cube. -/
def search {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) : List (Route N) :=
  (candidates P S x).filter (accepts P S x r)

theorem search_length_le {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) : (search P S x r).length ≤ 6 := by
  simpa only [search, candidates_length] using List.length_filter_le (accepts P S x r)
    (candidates P S x)

/-- Exact list membership specification, retaining the explicit rational
parameter witness of every successful geometric test. -/
theorem mem_search_iff {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool) (phase : Phase) (r : ℚ) :
    ((u, v), phase) ∈ search P S x r ↔
      (u, v) ∈ edges P S x ∧ IsEdge P S u v ∧
      ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ RationalTube.ClosedTube x u v phase r t := by
  simp only [search, List.mem_filter, mem_candidates_iff, accepts,
    Bool.and_eq_true, decide_eq_true_eq, RationalTube.test_eq_true_iff]

/-- No valid nearby routed segment is missed by the six-candidate search. -/
theorem search_complete {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool) (hEdge : IsEdge P S u v)
    (phase : Phase) (r t : ℚ) (hr : r < 1 / 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hTube : RationalTube.ClosedTube x u v phase r t) :
    ((u, v), phase) ∈ search P S x r := by
  exact (mem_search_iff P S x u v phase r).mpr
    ⟨edge_mem_of_tube P S x u v hEdge phase r t hr hTube,
      hEdge, t, ht0, ht1, hTube⟩

/-- Successful search entries have real witnesses in the previously
separated embedding, using the same rational lower-bound parameter. -/
theorem search_real_witness {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (h : ((u, v), phase) ∈ search P S x r) :
    IsEdge P S u v ∧ ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ block i,
      |(x block i : ℝ) - interiorEdgePoint u v phase (t : ℝ) block i| ≤ (r : ℝ) := by
  obtain ⟨_, hEdge, t, ht0, ht1, hTube⟩ := (mem_search_iff P S x u v phase r).mp h
  refine ⟨hEdge, t, ht0, ht1, ?_⟩
  intro block i
  rw [← RationalTube.point_cast]
  exact_mod_cast hTube block i

/-- A narrow local search cannot simultaneously identify unrelated edges.
This is the graph-locality property needed when joining segment phases
and adjacent edges at a graph vertex. -/
theorem successful_routes_related {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v u' v' : Fin N → Bool)
    (phase phase' : Phase) (r : ℚ) (hr : r < 1 / 8)
    (h : ((u, v), phase) ∈ search P S x r)
    (h' : ((u', v'), phase') ∈ search P S x r) :
    (u = u' ∧ v = v') ∨ v = u' ∨ u = v' := by
  obtain ⟨hEdge, t, _, _, hTube⟩ := search_real_witness P S x u v phase r h
  obtain ⟨hEdge', t', _, _, hTube'⟩ := search_real_witness P S x u' v' phase' r h'
  have hRadius : (r : ℝ) < 1 / 8 := by
    have hBound : ((1 / 8 : ℚ) : ℝ) = (1 : ℝ) / 8 := by norm_num
    rw [← hBound]
    exact (Rat.cast_lt (K := ℝ)).mpr hr
  exact intersecting_tubes_related P S (fun block i => (x block i : ℝ))
    u v u' v' hEdge hEdge' phase phase' (t : ℝ) (t' : ℝ)
    (fun block i => (hTube block i).trans_lt hRadius)
    (fun block i => (hTube' block i).trans_lt hRadius)

/-- Deterministic first-route selection, including an explicit empty
result when no routed segment is near the query. -/
def firstRoute {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) : Option (Route N) := (search P S x r).head?

/-- A selected route always has both an actual directed edge and a
rational parameter witness. This follows from the implemented list search. -/
theorem firstRoute_sound {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) (route : Route N)
    (h : firstRoute P S x r = some route) :
    IsEdge P S route.1.1 route.1.2 ∧ ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      RationalTube.ClosedTube x route.1.1 route.1.2 route.2 r t := by
  have hMem : route ∈ search P S x r := by
    cases hList : search P S x r with
    | nil => simp [firstRoute, hList] at h
    | cons head tail =>
        have hHead : head = route := by simpa [firstRoute, hList] using h
        simp [hList, hHead]
  exact ((mem_search_iff P S x route.1.1 route.1.2 route.2 r).mp hMem).2

end FiniteLocalRoutes
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
