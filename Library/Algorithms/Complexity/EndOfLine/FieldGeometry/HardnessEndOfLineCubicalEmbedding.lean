import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerSource
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-!
# A separated three-block cubical embedding of a directed line graph

A binary vertex u is embedded as (u,u,u). An edge u→v follows the
three segments (u,u,u)→(u,u,v)→(u,v,v)→(v,v,v). Unique outgoing and
incoming edges imply that nonincident embedded edges are separated by
at least one in the finite sup norm. The proof uses a fixed binary
block common to each pair of segment phases; it does not enumerate
the exponentially many graph vertices or edges.

This supplies the geometric routing foundation for the remaining
End-of-Line→unary-side-length StrongSperner source construction. It is
not by itself the source-hardness theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding

/-- A finite binary node label, interpreted as a real cube vertex. -/
def bitPoint {N : ℕ} (u : Fin N → Bool) : Fin N → ℝ :=
  fun i => if u i then 1 else 0

@[simp] theorem bitPoint_injective {N : ℕ} :
    Function.Injective (bitPoint (N := N)) := by
  intro u v h
  funext i
  have hi := congrFun h i
  cases hu : u i <;> cases hv : v i <;> simp [bitPoint, hu, hv] at hi ⊢

/-- Distinct binary vertices are separated by a full unit in some
coordinate. This is a coordinate statement, so it also handles N=0. -/
theorem bitPoint_close_iff {N : ℕ} (u v : Fin N → Bool) :
    (∀ i, |bitPoint u i - bitPoint v i| < 1) ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := h i
    cases hu : u i <;> cases hv : v i <;> simp [bitPoint, hu, hv] at hi ⊢
  · rintro rfl i
    simp

/-- Linear interpolation inside one binary cube block. -/
def interpolate {N : ℕ} (u v : Fin N → Bool) (t : ℝ) : Fin N → ℝ :=
  fun i => (1 - t) * bitPoint u i + t * bitPoint v i

@[simp] theorem interpolate_zero {N : ℕ} (u v : Fin N → Bool) :
    interpolate u v 0 = bitPoint u := by funext i; simp [interpolate]

@[simp] theorem interpolate_one {N : ℕ} (u v : Fin N → Bool) :
    interpolate u v 1 = bitPoint v := by funext i; simp [interpolate]


theorem interpolate_in_unit {N : ℕ} (u v : Fin N → Bool)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : Fin N) :
    0 ≤ interpolate u v t i ∧ interpolate u v t i ≤ 1 := by
  cases hu : u i <;> cases hv : v i <;>
    simp [interpolate, bitPoint, hu, hv] <;> constructor <;> linarith

inductive Phase | first | middle | last
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.first,.middle,.last}
  complete := by intro phase; cases phase <;> simp

/-- A point of one of the three axis-block edge segments. -/
def edgePoint {N : ℕ} (u v : Fin N → Bool) : Phase → ℝ → Fin 3 → Fin N → ℝ
  | .first, t => Fin.cases (bitPoint u) (Fin.cases (bitPoint u) (fun _ => interpolate u v t))
  | .middle, t => Fin.cases (bitPoint u) (Fin.cases (interpolate u v t) (fun _ => bitPoint v))
  | .last, t => Fin.cases (interpolate u v t) (Fin.cases (bitPoint v) (fun _ => bitPoint v))

/-- Explicit block evaluations keep the finite case eliminators opaque to
`simp`; unfolding `Fin.cases` itself exposes its induction implementation. -/
@[simp] private theorem edgePoint_first_block0 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .first t 0 = bitPoint u := rfl

@[simp] private theorem edgePoint_first_block1 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .first t 1 = bitPoint u := rfl

@[simp] private theorem edgePoint_first_block2 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .first t 2 = interpolate u v t := rfl

@[simp] private theorem edgePoint_middle_block0 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .middle t 0 = bitPoint u := rfl

@[simp] private theorem edgePoint_middle_block1 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .middle t 1 = interpolate u v t := rfl

@[simp] private theorem edgePoint_middle_block2 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .middle t 2 = bitPoint v := rfl

@[simp] private theorem edgePoint_last_block0 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .last t 0 = interpolate u v t := rfl

@[simp] private theorem edgePoint_last_block1 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .last t 1 = bitPoint v := rfl

@[simp] private theorem edgePoint_last_block2 {N : ℕ}
    (u v : Fin N → Bool) (t : ℝ) :
    edgePoint u v .last t 2 = bitPoint v := rfl

@[simp] theorem edgePoint_first_start {N : ℕ} (u v : Fin N → Bool) :
    edgePoint u v .first 0 = fun _ => bitPoint u := by
  funext block i
  fin_cases block <;> simp

@[simp] theorem edgePoint_first_middle {N : ℕ} (u v : Fin N → Bool) :
    edgePoint u v .first 1 = edgePoint u v .middle 0 := by
  funext block i
  fin_cases block <;> simp

@[simp] theorem edgePoint_middle_last {N : ℕ} (u v : Fin N → Bool) :
    edgePoint u v .middle 1 = edgePoint u v .last 0 := by
  funext block i
  fin_cases block <;> simp

@[simp] theorem edgePoint_last_end {N : ℕ} (u v : Fin N → Bool) :
    edgePoint u v .last 1 = fun _ => bitPoint v := by
  funext block i
  fin_cases block <;> simp

/-- Every embedded segment is contained in the 3N-dimensional unit
cube. Only evaluation of the two endpoint labels is involved. -/
theorem edgePoint_in_cube {N : ℕ} (u v : Fin N → Bool)
    (phase : Phase) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (block : Fin 3) (i : Fin N) :
    0 ≤ edgePoint u v phase t block i ∧ edgePoint u v phase t block i ≤ 1 := by
  have hu : 0 ≤ bitPoint u i ∧ bitPoint u i ≤ 1 := by
    cases hBit : u i <;> simp [bitPoint, hBit]
  have hv : 0 ≤ bitPoint v i ∧ bitPoint v i ≤ 1 := by
    cases hBit : v i <;> simp [bitPoint, hBit]
  have ht := interpolate_in_unit u v t ht0 ht1 i
  cases phase
  · fin_cases block
    · simpa using hu
    · simpa using hu
    · simpa using ht
  · fin_cases block
    · simpa using hu
    · simpa using ht
    · simpa using hv
  · fin_cases block
    · simpa using ht
    · simpa using hv
    · simpa using hv

/-- The two pointer equations characterize a genuine directed graph
edge. They imply unique incoming and outgoing edges without requiring
an enumeration of the vertex type. -/
def IsEdge {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) : Prop := S u = v ∧ P v = u ∧ u ≠ v

/-- Close embedded points must lie on the same graph edge or on two
edges with a common graph endpoint. This quantitative separation is
uniform in graph size, binary label width, phase, and segment parameter. -/
theorem close_edges_related {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v u' v' : Fin N → Bool) (h : IsEdge P S u v) (h' : IsEdge P S u' v')
    (phase phase' : Phase) (t t' : ℝ)
    (hClose : ∀ block i,
      |edgePoint u v phase t block i - edgePoint u' v' phase' t' block i| < 1) :
    (u = u' ∧ v = v') ∨ v = u' ∨ u = v' := by
  have hSameSource (hu : u = u') : u = u' ∧ v = v' := by
    refine ⟨hu, ?_⟩
    rw [← h.1, ← h'.1, hu]
  have hSameTarget (hv : v = v') : u = u' ∧ v = v' := by
    refine ⟨?_, hv⟩
    rw [← h.2.1, ← h'.2.1, hv]
  cases phase <;> cases phase'
  · apply Or.inl
    apply hSameSource
    apply (bitPoint_close_iff u u').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 0 i
  · apply Or.inl
    apply hSameSource
    apply (bitPoint_close_iff u u').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 0 i
  · apply Or.inr; apply Or.inr
    apply (bitPoint_close_iff u v').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 1 i
  · apply Or.inl
    apply hSameSource
    apply (bitPoint_close_iff u u').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 0 i
  · apply Or.inl
    apply hSameSource
    apply (bitPoint_close_iff u u').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 0 i
  · apply Or.inl
    apply hSameTarget
    apply (bitPoint_close_iff v v').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 2 i
  · apply Or.inr; apply Or.inl
    apply (bitPoint_close_iff v u').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 1 i
  · apply Or.inl
    apply hSameTarget
    apply (bitPoint_close_iff v v').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 2 i
  · apply Or.inl
    apply hSameTarget
    apply (bitPoint_close_iff v v').mp
    intro i
    simpa only [edgePoint_first_block0, edgePoint_first_block1, edgePoint_first_block2,
      edgePoint_middle_block0, edgePoint_middle_block1, edgePoint_middle_block2,
      edgePoint_last_block0, edgePoint_last_block1, edgePoint_last_block2] using hClose 1 i

/-- Nonincident segments have at least one full unit of coordinate
separation. A tube radius below one half therefore cannot mix them. -/
theorem nonincident_edges_separated {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v u' v' : Fin N → Bool) (h : IsEdge P S u v) (h' : IsEdge P S u' v')
    (hDifferent : ¬ (u = u' ∧ v = v')) (hForward : v ≠ u') (hBackward : u ≠ v')
    (phase phase' : Phase) (t t' : ℝ) :
    ∃ block i, 1 ≤ |edgePoint u v phase t block i - edgePoint u' v' phase' t' block i| := by
  by_contra hNone
  have hClose : ∀ block i,
      |edgePoint u v phase t block i - edgePoint u' v' phase' t' block i| < 1 := by
    push_neg at hNone
    exact hNone
  rcases close_edges_related P S u v u' v' h h' phase phase' t t' hClose with
    hSame | hAdj | hAdj
  · exact hDifferent hSame
  · exact hForward hAdj
  · exact hBackward hAdj

end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
