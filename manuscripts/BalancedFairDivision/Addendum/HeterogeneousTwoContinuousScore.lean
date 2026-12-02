import BalancedFairDivision.Addendum.HeterogeneousTwoEquivariantFavorite
import BalancedFairDivision.Addendum.HeterogeneousTwoScoreCorrespondence

/-!
# Continuous score selection on the balanced cake slice

Select on attainable overlap rows, so positions with the same physical overlap
get the same score for a given observer.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.HeterogeneousTwoContinuousScore

open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Cake.NecklaceItemOverlaps HeterogeneousTwoSupport
open HeterogeneousTwoEquivariantFavorite HeterogeneousTwoScoreCorrespondence

private abbrev AttainableRow (n m : ℕ) : Type :=
  ↥(Set.range fun entry : slice n × Fin n => overlap (m := m) entry.1.val entry.2)

private noncomputable def pointRow {n m : ℕ} (point : slice n) (position : Fin n) :
    AttainableRow n m :=
  ⟨overlap point.val position, ⟨(point, position), rfl⟩⟩

private theorem continuous_pointRow {n m : ℕ} (position : Fin n) :
    Continuous (fun point : slice n => pointRow (m := m) point position) := by
  have underlying : Continuous (fun point : slice n => overlap (m := m) point.val position) :=
    continuous_pi fun item => (continuous_overlap position item).comp continuous_subtype_val
  exact underlying.subtype_mk fun point => ⟨(point, position), rfl⟩

/-- The scores bracket every admissible bundle and commute with relabeling its position. -/
theorem exists_two_deletion_scores {n m : ℕ} (hm : n ≤ m)
    (v : Fin n → Finset (Fin m) → ℝ) :
    ∃ score : Fin n → C(slice n, Fin n → ℝ),
      (∀ i (point : slice n) position,
        score i point position ∈ bracketedScores (v i) position point) ∧
      ∀ i (perm : Equiv.Perm (Fin n)) (point : slice n) position,
        score i ⟨relabel perm point.val, relabel_mem_slice perm point.property⟩
            (perm position) = score i point position := by
  have selectors (i : Fin n) :
      ∃ f : C(AttainableRow n m, ℝ), ∀ row, f row ∈ rowScores n (v i) row.val := by
    have sections := (hasOpenLowerSections_rowScores n (v i)).comp
      (continuous_subtype_val : Continuous (Subtype.val : AttainableRow n m → Fin m → ℝ))
    have nonempty (row : AttainableRow n m) : (rowScores n (v i) row.val).Nonempty := by
      obtain ⟨⟨point, position⟩, rowEq⟩ := row.property
      rw [← rowEq]
      exact exists_balanced_overlap_score point.property position hm (v i)
    obtain ⟨f, continuousF, valid⟩ := sections.exists_continuous_selection nonempty
      (fun row => convex_rowScores n (v i) row.val)
    exact ⟨⟨f, continuousF⟩, valid⟩
  choose select valid using selectors
  let score (i : Fin n) : C(slice n, Fin n → ℝ) :=
    ⟨fun point position => select i (pointRow point position),
      continuous_pi fun position => (select i).continuous.comp (continuous_pointRow position)⟩
  refine ⟨score, fun i point position => valid i (pointRow point position), ?_⟩
  intro i perm point position
  change select i
      (pointRow ⟨relabel perm point.val, relabel_mem_slice perm point.property⟩ (perm position)) =
    select i (pointRow point position)
  exact congrArg (fun row => select i row) (Subtype.ext (overlap_relabel perm point.val position))


end FairDivision.BF.Addendum.HeterogeneousTwoContinuousScore
