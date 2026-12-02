import BalancedFairDivision.Addendum.AdmissibleRounding
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! # Common deletion thresholds for the two-interval item theorem -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.AdmissibleScoreIntervals

open AdmissibleRounding

variable {Item Value : Type*} [DecidableEq Item] [LinearOrder Value]

/-- A finite nonempty family with a shared valid residual for every pair, including
the diagonal, has a common threshold bracketed by valid residual scores for every set. -/
theorem exists_common_threshold_of_shared_residuals
    {family : Finset (Finset Item)} (hfamily : family.Nonempty)
    {cap : ℕ} {retained : Finset Item → Prop} (score : Finset Item → Value)
    (hshared : ∀ left ∈ family, ∀ right ∈ family,
      ∃ residual, IsDeletionWitness cap retained left residual ∧
        IsDeletionWitness cap retained right residual) :
    ∃ threshold, ∀ items ∈ family, ∃ lower upper,
      IsDeletionWitness cap retained items lower ∧
        IsDeletionWitness cap retained items upper ∧
        score lower ≤ threshold ∧ threshold ≤ score upper := by
  classical
  let scores (items : Finset Item) :=
    (items.powerset.filter (IsDeletionWitness cap retained items)).image score
  have mem_scores (items residual : Finset Item)
      (hw : IsDeletionWitness cap retained items residual) : score residual ∈ scores items :=
    Finset.mem_image.mpr ⟨residual,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw.1, hw⟩, rfl⟩
  have hscores (items : {items // items ∈ family}) : (scores items.val).Nonempty := by
    obtain ⟨residual, hw, _⟩ := hshared items.val items.property items.val items.property
    exact ⟨score residual, mem_scores _ _ hw⟩
  let lowerScore (items : {items // items ∈ family}) := (scores items.val).min' (hscores items)
  let lowerScores := family.attach.image lowerScore
  have hlowerScores : lowerScores.Nonempty := by
    obtain ⟨items, hitems⟩ := hfamily
    exact ⟨lowerScore ⟨items, hitems⟩,
      Finset.mem_image.mpr ⟨⟨items, hitems⟩, Finset.mem_attach _ _, rfl⟩⟩
  let threshold := lowerScores.max' hlowerScores
  obtain ⟨pivot, _, hpivot⟩ := Finset.mem_image.mp (Finset.max'_mem lowerScores hlowerScores)
  refine ⟨threshold, ?_⟩
  intro items hitems
  let bundle : {items // items ∈ family} := ⟨items, hitems⟩
  have hmin : lowerScore bundle ∈ scores items := Finset.min'_mem _ (hscores bundle)
  obtain ⟨lower, hlower, hscore⟩ := Finset.mem_image.mp hmin
  obtain ⟨upper, hpivotUpper, hitemsUpper⟩ := hshared pivot.val pivot.property items hitems
  refine ⟨lower, upper, (Finset.mem_filter.mp hlower).2, hitemsUpper, ?_, ?_⟩
  · rw [hscore]
    exact Finset.le_max' lowerScores _
      (Finset.mem_image.mpr ⟨bundle, Finset.mem_attach _ _, rfl⟩)
  · calc
      threshold = lowerScore pivot := hpivot.symm
      _ ≤ score upper := Finset.min'_le (scores pivot.val) _ (mem_scores _ _ hpivotUpper)

/-- For distinct admissible roundings the intersection supplies the shared residual.
The diagonal needs only one valid deletion, which need not be the whole bundle. -/
theorem exists_common_threshold
    {family : Finset (Finset Item)} (hfamily : family.Nonempty)
    {baseSize cap : ℕ} {core partialItems : Finset Item} {retained : Finset Item → Prop}
    (score : Finset Item → Value) (hpartial : partialItems.card ≤ 4)
    (hadmissible : ∀ items ∈ family, IsAdmissible baseSize core partialItems items)
    (hsize : ∀ items ∈ family, items.card ≤ cap + 1)
    (hretained : ∀ left ∈ family, ∀ right ∈ family, left ≠ right → retained (left ∩ right))
    (hself : ∀ items ∈ family, ∃ residual, IsDeletionWitness cap retained items residual) :
    ∃ threshold, ∀ items ∈ family, ∃ lower upper,
      IsDeletionWitness cap retained items lower ∧
        IsDeletionWitness cap retained items upper ∧
        score lower ≤ threshold ∧ threshold ≤ score upper := by
  apply exists_common_threshold_of_shared_residuals hfamily score
  intro left hleft right hright
  by_cases heq : left = right
  · subst right
    obtain ⟨residual, hw⟩ := hself left hleft
    exact ⟨residual, hw, hw⟩
  · exact ⟨left ∩ right, inter_deletion_witnesses hpartial
      (hadmissible left hleft) (hadmissible right hright) heq
      (hsize left hleft) (hsize right hright) (hretained left hleft right hright heq)⟩

end FairDivision.BF.Addendum.AdmissibleScoreIntervals
