import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Constructions
import Mathlib.Topology.UniformSpace.Real

/-! Closedness step of `thm:items-identical` (TeX proof, "The graph of T is compact"), for a
fixed face. For a compact face `F` of overlap vectors and a family of candidate bases, the
graph `{(x, t) | x ∈ F, t ∈ J(B) for every candidate B}` is closed, where `J(B)` is the
interval between the least and greatest values of the admissible one-element deletions of `B`.
Each `J(B)` is a closed real interval, so the closedness argument needs no realizability input.
The exchange-intersection property `hcore` of `FairDivision.Finite.DeletionIntervalExchange` is needed only
for value membership and nonemptiness, not for closedness. -/

set_option autoImplicit false

namespace FairDivision.Matroid.ThresholdGraph.ClosedFaces

/-- The face threshold graph `{(x, t) | x ∈ F, ∀ B ∈ candidates, t ∈ J(B)}` is closed in the
product `(Item → ℝ) × ℝ` whenever the face `F` is compact. -/
theorem faceThresholdGraph_isClosed {Item : Type*} [Fintype Item]
    (value : Set Item → ℝ) (twoIntervals : Set Item → Prop)
    (face : Set (Item → ℝ)) (faceCompact : IsCompact face)
    (candidates : Set (Set Item)) :
    IsClosed {p : (Item → ℝ) × ℝ | p.1 ∈ face ∧
      ∀ base ∈ candidates, p.2 ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))} := by
  have hset : {p : (Item → ℝ) × ℝ | p.1 ∈ face ∧
      ∀ base ∈ candidates, p.2 ∈ Set.Icc
        (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
        (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))} =
      (Prod.fst ⁻¹' face) ∩ ⋂ base ∈ candidates,
        (Prod.snd ⁻¹' Set.Icc
          (sInf (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))
          (sSup (value '' {deleted | ∃ e ∈ base, deleted = base \ {e} ∧ twoIntervals deleted}))) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    exact Iff.rfl
  rw [hset]
  exact (faceCompact.isClosed.preimage continuous_fst).inter
    (isClosed_biInter fun base _ => isClosed_Icc.preimage continuous_snd)


end FairDivision.Matroid.ThresholdGraph.ClosedFaces
