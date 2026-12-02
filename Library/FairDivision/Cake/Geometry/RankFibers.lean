import FairDivision.Cake.Model
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prefix rank fibers for the weighted splitter

The least representative is a proof device; legal replies need not select it
at ranks with multiple representatives.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.RankFibers

open MeasureTheory Set

/-- Physical locations in the span with the requested prefix rank. -/
def prefixFiber (a b : ℝ) (F : ℝ → ℝ) (r : ℝ) : Set ℝ :=
  Icc a b ∩ F ⁻¹' {r}

/-- Ranks at which the physical location is not unique. -/
def flatRanks (a b : ℝ) (F : ℝ → ℝ) : Set ℝ :=
  {r | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, x ≠ y ∧ F x = r ∧ F y = r}

/-- A nontrivial fiber contains a rational point between two of its locations. -/
theorem flatRanks_countable {a b : ℝ} {F : ℝ → ℝ}
    (hm : MonotoneOn F (Icc a b)) : (flatRanks a b F).Countable := by
  refine (countable_range (fun q : ℚ => F (q : ℝ))).mono ?_
  rintro r ⟨x, hx, y, hy, hne, hFx, hFy⟩
  have between (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
      (huv : u < v) (hFu : F u = r) (hFv : F v = r) :
      r ∈ range (fun q : ℚ => F (q : ℝ)) := by
    obtain ⟨q, huq, hqv⟩ := exists_rat_btwn huv
    have hq : (q : ℝ) ∈ Icc a b := ⟨hu.1.trans huq.le, hqv.le.trans hv.2⟩
    exact ⟨q, le_antisymm ((hm hq hv hqv.le).trans_eq hFv)
      (hFu.symm.le.trans (hm hu hq huq.le))⟩
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact between x y hx hy hxy hFx hFy
  · exact between y x hy hx hyx hFy hFx

/-- Outside the exceptional ranks, any two legal representatives agree. -/
theorem eq_of_mem_prefixFiber_of_not_mem_flatRanks {a b r x y : ℝ} {F : ℝ → ℝ}
    (hr : r ∉ flatRanks a b F) (hx : x ∈ prefixFiber a b F r)
    (hy : y ∈ prefixFiber a b F r) : x = y := by
  by_contra hne
  exact hr ⟨x, hx.1, y, hy.1, hne, hx.2, hy.2⟩

/-- Each normalized rank has a least location, including ranks zero and one.
The resulting section is strictly monotone and hence measurable. -/
theorem exists_leastPrefixInverse {a b : ℝ} (h : a ≤ b) (F : ℝ → ℝ)
    (hc : ContinuousOn F (Icc a b)) (hm : MonotoneOn F (Icc a b))
    (h0 : F a = 0) (h1 : F b = 1) :
    ∃ s : Point → ℝ, Measurable s ∧ StrictMono s ∧
      ∀ r : Point, IsLeast (prefixFiber a b F (r : ℝ)) (s r) := by
  have hleast (r : Point) : ∃ x, IsLeast (prefixFiber a b F (r : ℝ)) x := by
    have hr : (r : ℝ) ∈ Icc (F a) (F b) := by simpa only [h0, h1] using r.property
    obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc h hc hr
    have hclosed : IsClosed (prefixFiber a b F (r : ℝ)) :=
      hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
      ⟨x, hx, hFx⟩
  choose s hs using hleast
  have hstrict : StrictMono s := by
    intro r t hrt
    have hr : s r ∈ prefixFiber a b F (r : ℝ) := (hs r).1
    have ht : s t ∈ prefixFiber a b F (t : ℝ) := (hs t).1
    have hFr : F (s r) = (r : ℝ) := hr.2
    have hFt : F (s t) = (t : ℝ) := ht.2
    exact lt_of_not_ge fun htr =>
      (not_le_of_gt (show (r : ℝ) < (t : ℝ) from hrt))
        (hFt.symm.le.trans ((hm ht.1 hr.1 htr).trans_eq hFr))
  exact ⟨s, hstrict.monotone.measurable, hstrict, hs⟩

/-- The exceptional ranks are countable, and every rank has a measurable
monotone representative in the span. -/
theorem rankFibers {a b : ℝ} (h : a ≤ b) (F : ℝ → ℝ)
    (hc : ContinuousOn F (Icc a b)) (hm : MonotoneOn F (Icc a b))
    (h0 : F a = 0) (h1 : F b = 1) :
    (flatRanks a b F).Countable ∧
      ∃ s : Point → ℝ, Measurable s ∧ Monotone s ∧
        ∀ r, s r ∈ Icc a b ∧ F (s r) = r.val := by
  obtain ⟨s, hmeas, hmono, hs⟩ := exists_leastPrefixInverse h F hc hm h0 h1
  exact ⟨flatRanks_countable hm, s, hmeas, hmono.monotone, fun r => (hs r).1⟩

/-- A global cut at a strictly interior prefix amount stays inside the local span. -/
theorem strictPrefixCut_local (profile : Profile 2) (i : Agent 2) {a b y : Point}
    {r : ℝ} (hr : 0 < r) (hlt : r < (profile i).eval a b)
    (hy : CutQuery.Answers (i, a, r) profile y) : a < y ∧ y < b := by
  have hay : a ≤ y := hy.1
  have hmass : (profile i).eval a y = r := hy.2
  constructor
  · rcases lt_or_eq_of_le hay with h | rfl
    · exact h
    · simp [CakeMeasure.eval, Measure.real] at hmass
      exact (hr.ne' hmass.symm).elim
  · apply lt_of_not_ge
    intro hby
    exact hlt.not_ge (hmass ▸ (measureReal_mono (Icc_subset_Icc_right hby) :
      (profile i).eval a b ≤ (profile i).eval a y))

end FairDivision.Cake.RankFibers
