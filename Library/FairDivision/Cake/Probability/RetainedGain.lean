import Mathlib.Probability.Moments.Variance

/-!
# Retained gain under conditional discard bounds

The option draw has the finite discrete law. Only the draws need to be
independent; discard sets may depend on the full outcome. The numerical
parameters `rate` and `ell` are `K * γ` and `ℓ` in the round contract.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.RetainedGain

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-- Clipping keeps the specified expectation lower bound. If a term exceeds
the cap, that single cell contributes at least `L/2` after clipping. -/
theorem clipped_mean {b : ℕ} (k : ℕ) (ell L : ℝ) (hk : 0 < k) (he : 0 < ell)
    (hL : 0 < L) (prob gain : Fin b → ℝ) (hp : ∀ j, ell / (2 * k) ≤ prob j)
    (hg : ∀ j, 0 ≤ gain j) (hmean : L / 16 ≤ ∑ j, prob j * gain j) :
    L / 16 ≤ ∑ j, prob j * min (gain j) (k * L / ell) := by
  classical
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcap : 0 ≤ (k : ℝ) * L / ell := by positivity
  have hpn : ∀ j, 0 ≤ prob j := fun j => (by positivity : 0 ≤ ell / (2 * k)).trans (hp j)
  by_cases hall : ∀ j, gain j ≤ (k : ℝ) * L / ell
  · simpa only [min_eq_left (hall _)] using hmean
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    calc
      L / 16 ≤ L / 2 := by linarith
      _ = (ell / (2 * k)) * ((k : ℝ) * L / ell) := by field_simp
      _ ≤ prob j * ((k : ℝ) * L / ell) := mul_le_mul_of_nonneg_right (hp j) hcap
      _ = prob j * min (gain j) ((k : ℝ) * L / ell) := by rw [min_eq_right hj.le]
      _ ≤ ∑ l, prob l * min (gain l) ((k : ℝ) * L / ell) :=
        Finset.single_le_sum (fun l _ => mul_nonneg (hpn l) (le_min (hg l) hcap))
          (Finset.mem_univ j)

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {b : ℕ} [MeasurableSpace (Option (Fin b))] [MeasurableSingletonClass (Option (Fin b))]

abbrev Gain (b : ℕ) := Fin b → ℝ

def value (draw : Ω → Option (Fin b)) (c : Gain b) (ω : Ω) : ℝ := (draw ω).elim 0 c

def fiber (draw : Ω → Option (Fin b)) (j : Fin b) : Set Ω := {ω | draw ω = some j}

private theorem measurable_value (draw : Ω → Option (Fin b)) (c : Gain b)
    (h : Measurable draw) : Measurable (value draw c) :=
  (measurable_of_countable (fun x : Option (Fin b) => x.elim 0 c)).comp h

private theorem measurableSet_fiber (draw : Ω → Option (Fin b))
    (h : Measurable draw) (j : Fin b) : MeasurableSet (fiber draw j) :=
  h (measurableSet_singleton (some j))

/-- A finite expectation formula. No restriction is placed on how `E` depends
on the draw. -/
theorem integral_masked_value (draw : Ω → Option (Fin b)) (c : Gain b)
    (hd : Measurable draw) (E : Set Ω) (hE : MeasurableSet E) :
    (∫ ω, E.indicator (value draw c) ω ∂μ) = ∑ j, μ.real (fiber draw j ∩ E) * c j := by
  classical
  have hpt (ω : Ω) : E.indicator (value draw c) ω =
      ∑ j, (fiber draw j ∩ E).indicator (fun _ => c j) ω := by
    by_cases he : ω ∈ E
    · cases h : draw ω with
      | none => simp [fiber, he, value, h]
      | some j => simp [Set.indicator_apply, fiber, he, value, h]
    · simp [he]
  simp_rw [hpt]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const (c j) ((measurableSet_fiber draw hd j).inter hE), smul_eq_mul]
  · intro j _
    exact (integrable_const _).indicator ((measurableSet_fiber draw hd j).inter hE)

theorem integral_value (draw : Ω → Option (Fin b)) (c : Gain b) (hd : Measurable draw) :
    (∫ ω, value draw c ω ∂μ) = ∑ j, μ.real (fiber draw j) * c j := by
  simpa using integral_masked_value μ draw c hd Set.univ MeasurableSet.univ

/-- An intersection bound on each positive-gain cell suffices to control the
expected discarded amount. In particular, the discard event need not be
independent of the draw. -/
theorem discarded_mean_le (draw : Ω → Option (Fin b)) (c : Gain b)
    (hd : Measurable draw) (E : Set Ω) (hE : MeasurableSet E) (ε : ℝ) (hε : 0 ≤ ε)
    (hc : ∀ j, 0 ≤ c j) (hrisk : ∀ j, 0 < c j → μ (fiber draw j ∩ E) ≤
      ENNReal.ofReal ε * μ (fiber draw j)) :
    (∫ ω, E.indicator (value draw c) ω ∂μ) ≤ ε * ∫ ω, value draw c ω ∂μ := by
  rw [integral_masked_value μ draw c hd E hE, integral_value μ draw c hd, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : 0 < c j
  · have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) (hrisk j hj)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ← measureReal_def] at ht
    calc
      _ ≤ (ε * μ.real (fiber draw j)) * c j := mul_le_mul_of_nonneg_right ht (hc j)
      _ = _ := mul_assoc _ _ _
  · have hz : c j = 0 := le_antisymm (le_of_not_gt hj) (hc j)
    simp [hz]

end Measure

section Bounds

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem variance_sum_le_mean [Fintype ι] (C : ℝ) (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, X i ω ∈ Set.Icc 0 C)
    (hi : ∀ i j, i ≠ j → X i ⟂ᵢ[μ] X j) :
    variance (∑ i, X i) μ ≤ C * ∫ ω, (∑ i, X i) ω ∂μ := by
  have hLp (i : ι) : MemLp (X i) 2 μ :=
    memLp_of_bounded (ae_of_all μ (hb i)) (hm i).aestronglyMeasurable 2
  have hvar := IndepFun.variance_sum (s := (Finset.univ : Finset ι))
    (fun i _ => hLp i) (by intro i _ j _ hij; exact hi i j hij)
  rw [hvar]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h₀ : 0 ≤ ∫ ω, X i ω ∂μ := integral_nonneg fun ω => (hb i ω).1
  refine (variance_le_sub_mul_sub (ae_of_all μ (hb i)) (hm i).aemeasurable).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ h₀) h₀

/-- Chebyshev for the lower tail, Markov for the discarded mass, and a union
bound; no independence is assumed between these events. -/
theorem failure_le_of_variance_and_discard (S D R : Ω → ℝ) (C ε target : ℝ)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hS : MemLp S 2 μ) (hD : Integrable D μ)
    (hD₀ : ∀ ω, 0 ≤ D ω) (hΛ : 0 < ∫ ω, S ω ∂μ)
    (hvar : variance S μ ≤ C * ∫ ω, S ω ∂μ)
    (hdiscard : (∫ ω, D ω ∂μ) ≤ ε * ∫ ω, S ω ∂μ)
    (hR : ∀ ω, S ω - D ω ≤ R ω) (htarget : target ≤ (∫ ω, S ω ∂μ) / 4) :
    μ {ω | R ω < target} ≤ ENNReal.ofReal (4*C/(∫ ω, S ω ∂μ) + 4*ε) := by
  let Λ := ∫ ω, S ω ∂μ
  change 0 < Λ at hΛ
  let A := {ω | S ω < Λ / 2}
  let B := {ω | Λ / 4 ≤ D ω}
  have hA : μ A ≤ ENNReal.ofReal (4*C/Λ) := by
    calc
      μ A ≤ μ {ω | Λ / 2 ≤ |S ω - Λ|} := by
        apply measure_mono
        intro ω hω
        change S ω < Λ / 2 at hω
        have he : Λ / 2 ≤ -(S ω - Λ) := by linarith
        exact he.trans (neg_le_abs _)
      _ ≤ ENNReal.ofReal (variance S μ / (Λ / 2)^2) :=
        meas_ge_le_variance_div_sq hS (by positivity)
      _ ≤ ENNReal.ofReal ((C * Λ) / (Λ / 2)^2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg _))
      _ = ENNReal.ofReal (4*C/Λ) := by
        congr 1
        field_simp
        ring
  have hB : μ B ≤ ENNReal.ofReal (4*ε) := by
    have hmk : Λ / 4 * μ.real B ≤ ∫ ω, D ω ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hD₀) hD (Λ / 4)
    have hreal : μ.real B ≤ 4 * ε := by
      by_contra! hlt
      have hcontr := mul_lt_mul_of_pos_left hlt (show 0 < Λ / 4 by positivity)
      have hscale : Λ / 4 * (4 * ε) = ε * Λ := by ring
      rw [hscale] at hcontr
      exact (not_lt_of_ge (hmk.trans hdiscard)) hcontr
    calc
      μ B = ENNReal.ofReal (μ.real B) := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  have hsub : {ω | R ω < target} ⊆ A ∪ B := by
    intro ω hω
    by_contra h
    have ha : ¬ S ω < Λ / 2 := fun hs => h (Or.inl hs)
    have hb : ¬ Λ / 4 ≤ D ω := fun hd => h (Or.inr hd)
    have hh := hR ω
    change R ω < target at hω
    change target ≤ Λ / 4 at htarget
    linarith [le_of_not_gt ha, lt_of_not_ge hb]
  calc
    _ ≤ μ (A ∪ B) := measure_mono hsub
    _ ≤ μ A + μ B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (4*C/Λ) + ENNReal.ofReal (4*ε) := add_le_add hA hB
    _ = _ := (ENNReal.ofReal_add (by positivity : 0 ≤ 4*C/Λ) (by positivity)).symm

end Bounds

section Main

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {b : ℕ} [MeasurableSpace (Option (Fin b))] [MeasurableSingletonClass (Option (Fin b))]

open Classical in
/-- The retained-gain bound with scalar `rate = K * γ`. The comparator's valid
parameters imply `0 < rate` and `0 < ell`. No normalization of `prob` beyond
its given cell law, and no independence of the discard events, are required. -/
theorem retained_gain_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (rate ell L ε : ℝ) (hk : 0 < k) (hr : 0 < rate) (he : 0 < ell)
    (hL : 0 < L) (hε : 0 ≤ ε)
    (draw : ι → Ω → Option (Fin b)) (gain : ι → Gain b) (drop : ι → Set Ω)
    (prob : ι → Fin b → ℝ) (hm : ∀ i, Measurable (draw i)) (hd : ∀ i, MeasurableSet (drop i))
    (hi : iIndepFun draw μ) (hn : ∀ i j, 0 ≤ gain i j)
    (hprob : ∀ i j, ell / (2*k) ≤ prob i j ∧
      μ (fiber (draw i) j) = ENNReal.ofReal (rate*prob i j))
    (hex : (k : ℝ)/20 ≤ ((Finset.univ.filter fun i => L/16 ≤ ∑ j, prob i j * gain i j).card : ℝ))
    (hdrop : ∀ i j, 0 < gain i j → μ (fiber (draw i) j ∩ drop i) ≤
      ENNReal.ofReal ε * μ (fiber (draw i) j)) :
    μ {ω | (∑ i, if ω ∈ drop i then 0 else (draw i ω).elim 0 (gain i)) < rate*k*L/1280} ≤
      ENNReal.ofReal (1280/(rate*ell) + 4*ε) := by
  classical
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let C := (k : ℝ) * L / ell
  have hC : 0 < C := by positivity
  let clip (i : ι) (j : Fin b) := min (gain i j) C
  let X (i : ι) := value (draw i) (clip i)
  let S : Ω → ℝ := ∑ i, X i
  let D : Ω → ℝ := fun ω => ∑ i, (drop i).indicator (X i) ω
  let R : Ω → ℝ := fun ω => ∑ i, if ω ∈ drop i then 0 else value (draw i) (gain i) ω
  let Λ := ∫ ω, S ω ∂μ
  have hclip₀ (i : ι) (j : Fin b) : 0 ≤ clip i j := le_min (hn i j) hC.le
  have hXbounds (i : ι) (ω : Ω) : X i ω ∈ Set.Icc 0 C := by
    change (draw i ω).elim 0 (clip i) ∈ Set.Icc 0 C
    cases draw i ω with
    | none => exact ⟨le_rfl, hC.le⟩
    | some j => exact ⟨hclip₀ i j, min_le_right _ _⟩
  have hXm (i : ι) : Measurable (X i) := measurable_value (draw i) (clip i) (hm i)
  have hXLp (i : ι) : MemLp (X i) 2 μ :=
    memLp_of_bounded (ae_of_all μ (hXbounds i)) (hXm i).aestronglyMeasurable 2
  have hXi (i : ι) : Integrable (X i) μ := (hXLp i).integrable (by norm_num)
  have hSLp : MemLp S 2 μ := memLp_finsetSum' _ fun i _ => hXLp i
  have hDi : Integrable D μ := integrable_finsetSum _ fun i _ => (hXi i).indicator (hd i)
  have hmean (i : ι) : (∫ ω, X i ω ∂μ) = rate * ∑ j, prob i j * clip i j := by
    change (∫ ω, value (draw i) (clip i) ω ∂μ) = _
    rw [integral_value μ (draw i) (clip i) (hm i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hp : 0 ≤ prob i j := (by positivity : 0 ≤ ell / (2 * k)).trans (hprob i j).1
    rw [measureReal_def, (hprob i j).2, ENNReal.toReal_ofReal (mul_nonneg hr.le hp), mul_assoc]
  have hΛ_eq : Λ = ∑ i, ∫ ω, X i ω ∂μ := by
    change (∫ ω, (∑ i, X i) ω ∂μ) = _
    simp only [Finset.sum_apply]
    exact integral_finsetSum _ fun i _ => hXi i
  let good := Finset.univ.filter fun i => L/16 ≤ ∑ j, prob i j * gain i j
  have hlower : rate*k*L/320 ≤ Λ := by
    have hgood (i : ι) (hig : i ∈ good) : rate * (L/16) ≤ ∫ ω, X i ω ∂μ := by
      have hh := (Finset.mem_filter.mp hig).2
      rw [hmean]
      exact mul_le_mul_of_nonneg_left
        (clipped_mean k ell L hk he hL (prob i) (gain i) (fun j => (hprob i j).1) (hn i) hh) hr.le
    calc
      _ = ((k : ℝ)/20) * (rate * (L/16)) := by ring
      _ ≤ (good.card : ℝ) * (rate * (L/16)) :=
        mul_le_mul_of_nonneg_right hex (by positivity)
      _ = ∑ _i ∈ good, rate * (L/16) := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ good, ∫ ω, X i ω ∂μ := Finset.sum_le_sum hgood
      _ ≤ Λ := by
        rw [hΛ_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
          (fun i _ _ => integral_nonneg fun ω => (hXbounds i ω).1)
  have hΛ : 0 < Λ := (by positivity : 0 < rate*k*L/320).trans_le hlower
  have hvar : variance S μ ≤ C * Λ := by
    apply variance_sum_le_mean μ C X hXm hXbounds
    intro i j hij
    exact (hi.indepFun hij).comp
      (measurable_of_countable (fun d : Option (Fin b) => d.elim 0 (clip i)))
      (measurable_of_countable (fun d : Option (Fin b) => d.elim 0 (clip j)))
  have hD₀ (ω : Ω) : 0 ≤ D ω := by
    apply Finset.sum_nonneg
    intro i _
    rw [Set.indicator_apply]
    split
    · exact (hXbounds i ω).1
    · exact le_rfl
  have hDmean : (∫ ω, D ω ∂μ) ≤ ε * Λ := by
    change (∫ ω, ∑ i, (drop i).indicator (X i) ω ∂μ) ≤ _
    rw [integral_finsetSum _ (fun i _ => (hXi i).indicator (hd i)), hΛ_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply discarded_mean_le μ (draw i) (clip i) (hm i) (drop i) (hd i) ε hε (hclip₀ i)
    intro j hj
    exact hdrop i j (hj.trans_le (min_le_left _ _))
  have hR (ω : Ω) : S ω - D ω ≤ R ω := by
    change (∑ i, X i) ω - (∑ i, (drop i).indicator (X i) ω) ≤ _
    simp only [Finset.sum_apply, R, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : ω ∈ drop i
    · simp [h]
    · simp only [Set.indicator_apply, ite_eq_right h, sub_zero]
      change (draw i ω).elim 0 (clip i) ≤ (draw i ω).elim 0 (gain i)
      cases draw i ω with
      | none => exact le_rfl
      | some j => exact min_le_left _ _
  have htarget : rate * k * L / 1280 ≤ Λ / 4 := by linarith [hlower]
  have hfail := failure_le_of_variance_and_discard μ S D R C ε (rate*k*L/1280)
    hC.le hε hSLp hDi hD₀ hΛ hvar hDmean hR htarget
  refine hfail.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl))
  calc
    4*C/Λ ≤ 4*C/(rate*k*L/320) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlower
    _ = 1280/(rate*ell) := by
      dsimp [C]
      field_simp
      <;> ring

end Main

end FairDivision.Cake.RetainedGain
