import FairDivision.Cake.Geometry.MeasureIntervals
import Mathlib.Topology.Order.Compact

/-! # A measurable leftmost policy for Robertson–Webb cuts -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Replay

open MeasureTheory Set

private def feasible (μ : CakeMeasure) (z : Point × ℝ) : Prop :=
  0 ≤ z.2 ∧ z.2 ≤ μ.eval z.1 1

private def answers (μ : CakeMeasure) (z : Point × ℝ) : Set Point :=
  Ici z.1 ∩ μ.eval z.1 ⁻¹' {z.2}

private theorem exists_isLeast_answer (μ : CakeMeasure) (z : Point × ℝ) (h : feasible μ z) :
    ∃ y, IsLeast (answers μ z) y := by
  have hc : IsClosed (answers μ z) :=
    isClosed_Ici.inter (isClosed_singleton.preimage (μ.continuous_cumulative z.1))
  obtain ⟨y, hy, hval⟩ := μ.exists_eval_eq (b := 1) le_top h.1 h.2
  exact (isCompact_univ.of_isClosed_subset hc (subset_univ _)).exists_isLeast
    ⟨y, hy.1, hval⟩

private def leftmost (μ : CakeMeasure) (z : Point × ℝ) : Point := by
  classical
  exact if h : feasible μ z then (exists_isLeast_answer μ z h).choose else z.1

private theorem leftmost_isLeast (μ : CakeMeasure) (z : Point × ℝ) (h : feasible μ z) :
    IsLeast (answers μ z) (leftmost μ z) := by
  simpa only [leftmost, dif_pos h] using (exists_isLeast_answer μ z h).choose_spec

/-- On feasible requests a cutoff contains the least reply exactly when the
prefix ending there can already supply the requested amount. -/
private theorem leftmost_le_iff (μ : CakeMeasure) (z : Point × ℝ) (c : Point)
    (h : feasible μ z) : leftmost μ z ≤ c ↔ z.1 ≤ c ∧ z.2 ≤ μ.eval z.1 c := by
  have hleast := leftmost_isLeast μ z h
  constructor
  · intro hc
    exact ⟨hleast.1.1.trans hc,
      (le_of_eq hleast.1.2.symm).trans (μ.monotone_eval_right z.1 hc)⟩
  · rintro ⟨hxc, hmass⟩
    obtain ⟨y, hy, hval⟩ := μ.exists_eval_eq hxc h.1 hmass
    exact (hleast.2 (show y ∈ answers μ z from ⟨hy.1, hval⟩)).trans hy.2

private theorem measurable_leftmost (μ : CakeMeasure) : Measurable (leftmost μ) := by
  have hmass (c : Point) : MeasurableSet {z : Point × ℝ | z.2 ≤ μ.eval z.1 c} := by
    have he : Continuous (fun z : Point × ℝ => μ.eval z.1 c) :=
      (continuous_eval μ).comp (continuous_fst.prodMk continuous_const)
    exact measurableSet_le measurable_snd he.measurable
  have hfeas : MeasurableSet {z | feasible μ z} :=
    (measurableSet_le measurable_const measurable_snd).inter (hmass 1)
  apply measurable_of_Iic
  intro c
  have hx : MeasurableSet {z : Point × ℝ | z.1 ≤ c} :=
    measurableSet_le measurable_fst measurable_const
  have hsub : leftmost μ ⁻¹' Iic c =
      ({z | feasible μ z} ∩ ({z | z.1 ≤ c} ∩ {z | z.2 ≤ μ.eval z.1 c})) ∪
        (({z | feasible μ z})ᶜ ∩ {z | z.1 ≤ c}) := by
    ext z
    change leftmost μ z ≤ c ↔
      (feasible μ z ∧ (z.1 ≤ c ∧ z.2 ≤ μ.eval z.1 c)) ∨ (¬ feasible μ z ∧ z.1 ≤ c)
    by_cases hz : feasible μ z
    · simp [hz, leftmost_le_iff μ z c hz]
    · simp [leftmost, hz]
  rw [hsub]
  exact (hfeas.inter (hx.inter (hmass c))).union (hfeas.compl.inter hx)

/-- A history-independent measurable policy returns the least legal answer
on each feasible request. Infeasible requests return their left endpoint. -/
theorem exists_leftmostCutPolicy {n : ℕ} (profile : Profile n) :
    ∃ policy : CutPolicy n, policy.Legal profile ∧
      (∀ h h' q, policy.reply (h, q) = policy.reply (h', q)) ∧
      (∀ (h : QueryHistory n) (q : CutQuery n) (y : Point),
        q.Answers profile y → policy.reply (h, q) ≤ y) := by
  have hreply : Measurable (fun q : CutQuery n => leftmost (profile q.1) q.2) :=
    measurable_from_prod_countable_right fun i => measurable_leftmost (profile i)
  refine ⟨⟨fun z => leftmost (profile z.2.1) z.2.2, hreply.comp measurable_snd⟩, ?_, ?_, ?_⟩
  · intro h q hq
    exact (leftmost_isLeast (profile q.1) q.2 hq).1
  · intros
    rfl
  · intro h q y hy
    have hq := (feasible_iff_exists_answer profile q).2 ⟨y, hy⟩
    exact (leftmost_isLeast (profile q.1) q.2 hq).2 hy

/-- Every profile admits a legal measurable cut policy. -/
theorem exists_legal_cutPolicy {n : ℕ} (profile : Profile n) :
    ∃ policy : CutPolicy n, policy.Legal profile := by
  obtain ⟨policy, hlegal, _, _⟩ := exists_leftmostCutPolicy profile
  exact ⟨policy, hlegal⟩

end FairDivision.Cake.Replay
