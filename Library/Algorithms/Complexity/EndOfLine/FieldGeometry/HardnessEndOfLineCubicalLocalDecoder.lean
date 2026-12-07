import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineCubicalEmbedding
import Mathlib.Tactic

/-!
# Constant-size local decoding of an interior End-of-Line edge tube

Translate the separated three-block embedding into [1/4,3/4]^(3N).
Rounding the first block gives the source of a first/middle segment;
rounding the third block gives the target of a last segment. Thus at
most two pointer queries recover every edge whose narrow tube contains
a given point. No search over graph vertices is used.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding

/-- Move every routed edge away from the boundary of the unit cube. -/
noncomputable def interiorEdgePoint {N : ℕ} (u v : Fin N → Bool)
    (phase : Phase) (t : ℝ) : Fin 3 → Fin N → ℝ :=
  fun block i => 1 / 4 + edgePoint u v phase t block i / 2

/-- A routed tube has room on all faces of the ambient unit cube. -/
theorem interiorEdgePoint_bounds {N : ℕ} (u v : Fin N → Bool)
    (phase : Phase) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (block : Fin 3) (i : Fin N) :
    1 / 4 ≤ interiorEdgePoint u v phase t block i ∧
      interiorEdgePoint u v phase t block i ≤ 3 / 4 := by
  have h := edgePoint_in_cube u v phase t ht0 ht1 block i
  dsimp [interiorEdgePoint]
  constructor <;> linarith

/-- Interior scaling retains a half-unit separation for nonincident
edges, uniformly in the binary width and graph size. -/
theorem interior_nonincident_separated {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v u' v' : Fin N → Bool) (h : IsEdge P S u v) (h' : IsEdge P S u' v')
    (hDifferent : ¬ (u = u' ∧ v = v')) (hForward : v ≠ u') (hBackward : u ≠ v')
    (phase phase' : Phase) (t t' : ℝ) :
    ∃ block i, 1 / 2 ≤
      |interiorEdgePoint u v phase t block i - interiorEdgePoint u' v' phase' t' block i| := by
  obtain ⟨block, i, hSep⟩ := nonincident_edges_separated P S u v u' v' h h'
    hDifferent hForward hBackward phase phase' t t'
  refine ⟨block, i, ?_⟩
  have hScale : interiorEdgePoint u v phase t block i -
      interiorEdgePoint u' v' phase' t' block i =
        (edgePoint u v phase t block i - edgePoint u' v' phase' t' block i) / 2 := by
    dsimp [interiorEdgePoint]
    ring
  rw [hScale, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Exact threshold decoder of a quarter/three-quarter binary block. -/
noncomputable def roundedBlock {N : ℕ} (x : Fin N → ℝ) : Fin N → Bool :=
  fun i => decide ((1 : ℝ) / 2 < x i)

/-- A point within a quarter unit of a binary block has exactly its
label. The strict margin handles both bit values uniformly. -/
theorem roundedBlock_eq_of_close {N : ℕ} (u : Fin N → Bool) (x : Fin N → ℝ)
    (hClose : ∀ i, |x i - (1 / 4 + bitPoint u i / 2)| < 1 / 4) :
    roundedBlock x = u := by
  funext i
  have h := hClose i
  rw [abs_lt] at h
  cases hu : u i
  · simp only [bitPoint, hu, Bool.false_eq_true, ↓reduceIte,
      zero_div, add_zero] at h
    have hx : ¬ (1 : ℝ) / 2 < x i := by linarith
    change decide ((1 : ℝ) / 2 < x i) = false
    exact decide_eq_false hx
  · simp only [bitPoint, hu, ↓reduceIte] at h
    have hx : (1 : ℝ) / 2 < x i := by linarith
    change decide ((1 : ℝ) / 2 < x i) = true
    exact decide_eq_true hx

/-- Membership in a constant-width routed edge tube. -/
def InTube {N : ℕ} (x : Fin 3 → Fin N → ℝ)
    (u v : Fin N → Bool) (phase : Phase) (t : ℝ) : Prop :=
  ∀ block i, |x block i - interiorEdgePoint u v phase t block i| < 1 / 8

/-- Every first or middle tube exposes its exact source label in the
first block of the local query point. -/
theorem firstBlock_recovers_source {N : ℕ}
    (x : Fin 3 → Fin N → ℝ) (u v : Fin N → Bool) (phase : Phase) (t : ℝ)
    (hPhase : phase = .first ∨ phase = .middle) (hTube : InTube x u v phase t) :
    roundedBlock (x 0) = u := by
  apply roundedBlock_eq_of_close
  intro i
  have h := hTube 0 i
  rcases hPhase with rfl | rfl <;>
    simp only [interiorEdgePoint, edgePoint, Fin.cases_zero] at h <;> linarith

/-- Every last tube exposes its exact target label in the third block. -/
theorem lastBlock_recovers_target {N : ℕ}
    (x : Fin 3 → Fin N → ℝ) (u v : Fin N → Bool) (t : ℝ)
    (hTube : InTube x u v .last t) : roundedBlock (x 2) = v := by
  apply roundedBlock_eq_of_close
  intro i
  have h := hTube 2 i
  change |x 2 i - (1 / 4 + bitPoint v i / 2)| < 1 / 8 at h
  linarith

/-- The complete list of possible edge labels from a local query.
Both candidates use just one ordinary source pointer evaluation. -/
noncomputable def candidateEdges {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℝ) : List ((Fin N → Bool) × (Fin N → Bool)) :=
  let source := roundedBlock (x 0)
  let target := roundedBlock (x 2)
  [(source, S source), (P target, target)]

/-- Every genuine edge whose tube contains the query appears in the
two-element candidate list. The assertion holds in all graph components. -/
theorem tube_edge_mem_candidates {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (x : Fin 3 → Fin N → ℝ)
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v)
    (phase : Phase) (t : ℝ) (hTube : InTube x u v phase t) :
    (u, v) ∈ candidateEdges P S x := by
  cases phase with
  | first =>
      have hSource := firstBlock_recovers_source x u v .first t (Or.inl rfl) hTube
      simp [candidateEdges, hSource, hEdge.1]
  | middle =>
      have hSource := firstBlock_recovers_source x u v .middle t (Or.inr rfl) hTube
      simp [candidateEdges, hSource, hEdge.1]
  | last =>
      have hTarget := lastBlock_recovers_target x u v t hTube
      simp [candidateEdges, hTarget, hEdge.2.1]

/-- The local edge search has a uniform constant number of candidates. -/
@[simp] theorem candidateEdges_length {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (x : Fin 3 → Fin N → ℝ) :
    (candidateEdges P S x).length = 2 := rfl

/-- Narrow tubes of unrelated graph edges cannot meet, including
pairs of different segment phases. -/
theorem intersecting_tubes_related {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℝ) (u v u' v' : Fin N → Bool)
    (h : IsEdge P S u v) (h' : IsEdge P S u' v')
    (phase phase' : Phase) (t t' : ℝ)
    (hTube : InTube x u v phase t) (hTube' : InTube x u' v' phase' t') :
    (u = u' ∧ v = v') ∨ v = u' ∨ u = v' := by
  by_contra hNone
  have hDifferent : ¬ (u = u' ∧ v = v') := by intro he; exact hNone (Or.inl he)
  have hForward : v ≠ u' := by intro he; exact hNone (Or.inr (Or.inl he))
  have hBackward : u ≠ v' := by intro he; exact hNone (Or.inr (Or.inr he))
  obtain ⟨block, i, hSep⟩ := interior_nonincident_separated P S u v u' v' h h'
    hDifferent hForward hBackward phase phase' t t'
  have hLeft := hTube block i
  have hRight := hTube' block i
  have hTriangle :
      |interiorEdgePoint u v phase t block i - interiorEdgePoint u' v' phase' t' block i| ≤
        |x block i - interiorEdgePoint u v phase t block i| +
        |x block i - interiorEdgePoint u' v' phase' t' block i| := by
    calc
      _ = |(interiorEdgePoint u v phase t block i - x block i) +
          (x block i - interiorEdgePoint u' v' phase' t' block i)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm]
  linarith

end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
