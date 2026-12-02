import FairDivision.Cake.Probability.GridSampling
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Smoothed cell suggestions at a fixed grid and history

The product law represents a fresh Bernoulli branch and independent inputs for
its two alternatives. The uniform-cell sampler is abstract: only its singleton
law is used. Exact coverage comes from a total cell map. A set description of a
cell may disagree with its fiber at finitely many endpoints under atomlessness.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.CellSampling

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval

/-- Only the selected alternative is used to determine the returned cell. -/
def branch {X Y C : Type*} (f : X → C) (g : Y → C) (z : Bool × (X × Y)) : C :=
  if z.1 then f z.2.1 else g z.2.2

/-- The law of a measurable choice between two independent inputs. -/
theorem map_bernoulli_branch {X Y C : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : I) (f : X → C) (g : Y → C) (hf : Measurable f) (hg : Measurable g) :
    ((bernoulliMeasure true false p).prod (μ.prod ν)).map (branch f g) =
      unitInterval.toNNReal p • μ.map f + unitInterval.toNNReal (σ p) • ν.map g := by
  have hm : Measurable (branch f g) :=
    (hf.comp (measurable_fst.comp measurable_snd)).ite
      (measurable_fst (measurableSet_singleton true))
      (hg.comp (measurable_snd.comp measurable_snd))
  have ht : branch f g ∘ Prod.mk true = f ∘ Prod.fst := rfl
  have he : branch f g ∘ Prod.mk false = g ∘ Prod.snd := rfl
  rw [bernoulliMeasure_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ hm]
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left, ht, he]
  rw [← Measure.map_map hf measurable_fst, ← Measure.map_map hg measurable_snd,
    (measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]

/-- Endpoint ownership, including repeated endpoints, does not affect masses
when the actual total cell map matches a description off finitely many points. -/
theorem ae_fibers_of_finite_exceptions {X C : Type*} [MeasurableSpace X]
    (μ : Measure X) [NullSingletonClass μ] (cell : X → C) (cells : C → Set X)
    (exceptional : Set X) (hfinite : exceptional.Finite)
    (hcell : ∀ j x, x ∉ exceptional → (cell x = j ↔ x ∈ cells j)) (j : C) :
    cell ⁻¹' {j} =ᵐ[μ] cells j := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hfinite.measure_zero μ)] with x hx
  exact propext (hcell j x hx)

private theorem pullback_cell_mass {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {b : ℕ} (ν : Measure S) (μ : Measure X) (point : S → X) (cell : X → Fin b)
    (hp : Measurable point) (hm : Measurable cell) (hlaw : ν.map point = μ) (j : Fin b) :
    ν.real ((cell ∘ point) ⁻¹' {j}) = μ.real (cell ⁻¹' {j}) := by
  rw [← hlaw, map_measureReal_apply hp (hm (measurableSet_singleton j)), preimage_comp]

/-- The manuscript's normalizer for `b` cells with additive smoothing `s`. -/
def normalizer (b : ℕ) (s : ℝ) : ℝ := 1 + b * s

theorem normalizer_pos (b : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < normalizer b s := by
  unfold normalizer
  positivity

/-- The probability of choosing the cut branch. -/
def cutProbability (b : ℕ) (s : ℝ) (hs : 0 ≤ s) : I :=
  ⟨1 / normalizer b s, div_nonneg zero_le_one (normalizer_pos b hs).le,
    (div_le_one (normalizer_pos b hs)).mpr (by
      unfold normalizer
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs))⟩

/-- The unused cut and uniform-cell inputs are not exposed by this law. -/
def suggestionLaw {S : Type*} [MeasurableSpace S] {b : ℕ}
    (seed : Measure S) (uniformCell : Measure (Fin b)) (toCell : S → Fin b)
    (s : ℝ) (hs : 0 ≤ s) : Measure (Fin b) :=
  ((bernoulliMeasure true false (cutProbability b s hs)).prod (seed.prod uniformCell)).map
    (branch toCell id)

/-- Smoothing adds the same mass `s` to each cell before normalization. -/
theorem smoothed_cell_law {S : Type*} [MeasurableSpace S] {b : ℕ}
    (seed : Measure S) (uniformCell : Measure (Fin b))
    [IsProbabilityMeasure seed] [IsProbabilityMeasure uniformCell]
    (toCell : S → Fin b) (hm : Measurable toCell)
    (huniform : ∀ j, uniformCell.real {j} = 1 / (b : ℝ))
    (s : ℝ) (hs : 0 ≤ s) (j : Fin b) :
    suggestionLaw seed uniformCell toCell s hs {j} =
      ENNReal.ofReal ((seed.real (toCell ⁻¹' {j}) + s) / normalizer b s) := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  have hfinite : suggestionLaw seed uniformCell toCell s hs {j} ≠ ∞ := by
    unfold suggestionLaw
    exact measure_ne_top _ _
  rw [← ofReal_measureReal hfinite]
  congr 1
  unfold suggestionLaw
  rw [map_bernoulli_branch seed uniformCell _ toCell id hm measurable_id, Measure.map_id,
    measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply, huniform j]
  rw [map_measureReal_apply hm (measurableSet_singleton j)]
  simp only [unitInterval.coe_toNNReal, cutProbability, unitInterval.symm]
  have hZ := (normalizer_pos b hs).ne'
  unfold normalizer at hZ ⊢
  field_simp [hb, hZ]
  ring

/-- Goods suggestions: the cell masses are one normalized agent's valuations. -/
theorem cut_smoothed_cell_law {b : ℕ} (μ : Measure I) [IsProbabilityMeasure μ]
    (cut : I → I) (hcut : Measurable cut)
    (hlegal : ∀ r, μ.real (Icc 0 (cut r)) = (r : ℝ))
    (cell : I → Fin b) (hm : Measurable cell) (cells : Fin b → Set I)
    (hcells : ∀ j, cell ⁻¹' {j} =ᵐ[μ] cells j)
    (uniformCell : Measure (Fin b)) [IsProbabilityMeasure uniformCell]
    (huniform : ∀ j, uniformCell.real {j} = 1 / (b : ℝ)) (s : ℝ) (hs : 0 ≤ s) (j : Fin b) :
    suggestionLaw (volume : Measure I) uniformCell (cell ∘ cut) s hs {j} =
      ENNReal.ofReal ((μ.real (cells j) + s) / normalizer b s) := by
  rw [smoothed_cell_law _ _ _ (hm.comp hcut) huniform,
    pullback_cell_mass _ μ cut cell hcut hm (GridSampling.uniform_cut_law μ cut hcut hlegal)]
  unfold Measure.real
  rw [measure_congr (hcells j)]

/-- Burnt-cake suggestions: the cells have the arithmetic mean of the agents'
physical masses. Each agent may use its own measurable legal tie rule. -/
theorem average_cut_smoothed_cell_law {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {b : ℕ}
    (μ : A → Measure I) [∀ a, IsProbabilityMeasure (μ a)]
    (cut : A × I → I) (hcut : Measurable cut)
    (hlegal : ∀ a r, (μ a).real (Icc 0 (cut (a, r))) = (r : ℝ))
    (cell : I → Fin b) (hm : Measurable cell) (cells : Fin b → Set I)
    (hcells : ∀ a j, cell ⁻¹' {j} =ᵐ[μ a] cells j)
    (uniformCell : Measure (Fin b)) [IsProbabilityMeasure uniformCell]
    (huniform : ∀ j, uniformCell.real {j} = 1 / (b : ℝ)) (s : ℝ) (hs : 0 ≤ s) (j : Fin b) :
    suggestionLaw ((uniformOn (univ : Set A)).prod (volume : Measure I))
        uniformCell (cell ∘ cut) s hs {j} =
      ENNReal.ofReal (((∑ a, (μ a).real (cells j)) / Fintype.card A + s) / normalizer b s) := by
  have hp := GridSampling.uniform_agent_cut_law μ (fun a r => cut (a, r))
    (fun a => hcut.comp (measurable_prodMk_left (x := a))) hlegal
  rw [smoothed_cell_law _ _ _ (hm.comp hcut) huniform,
    pullback_cell_mass _ _ cut cell hcut hm hp]
  simp only [Measure.real, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun a _ => measure_ne_top (μ a) _)]
  simp_rw [measure_congr (hcells _ j)]
  rw [div_eq_mul_inv ((∑ a, ((μ a) (cells j)).toReal) : ℝ), mul_comm]

/-- With `s = ℓ/k` and `Z ≤ 2`, every smoothed suggestion has the required
uniform lower bound, even when the cell has zero physical mass. -/
theorem smoothed_cell_floor (b k : ℕ) (ℓ t : ℝ) (hℓ : 0 ≤ ℓ) (ht : 0 ≤ t)
    (hZ : normalizer b (ℓ / k) ≤ 2) :
    ℓ / (2 * (k : ℝ)) ≤ (t + ℓ / k) / normalizer b (ℓ / k) := by
  have hs : 0 ≤ ℓ / (k : ℝ) := by positivity
  have hp := normalizer_pos b hs
  calc
    ℓ / (2 * (k : ℝ)) = (ℓ / (k : ℝ)) / 2 := by rw [div_div, mul_comm]
    _ ≤ (ℓ / (k : ℝ)) / normalizer b (ℓ / k) := div_le_div_of_nonneg_left hs hp hZ
    _ ≤ (t + ℓ / (k : ℝ)) / normalizer b (ℓ / k) :=
      div_le_div_of_nonneg_right (by linarith) hp.le

end FairDivision.Cake.CellSampling
