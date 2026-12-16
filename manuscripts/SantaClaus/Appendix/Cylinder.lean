import SantaClaus.Appendix.SamplingData

/-! Conditional values for the finite observations of the independent edge labels. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal
open MeasureTheory Classical

variable {I : Inst} (D : RequestLaw I)

def rowLabel (i : Fin I.n) (j : ℕ) :=
  (pickBundle (rowDenominator (D.rows i)) (D.rows i) j).getD ∅

theorem pickBundle_exists {m d j : ℕ} (l : List (Finset (Fin m) × ℚ))
    (hj : j < (l.map fun x => rowMultiplicity d x.2).sum) :
    ∃ B, pickBundle d l j = some B := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons] at hj
    rw [pickBundle]
    split
    · exact ⟨_,rfl⟩
    · exact ih (by omega)

-- uses: pickBundle_exists rowDenominator_spec pickBundle_count
theorem rowLabel_eq (i : Fin I.n) {j : ℕ} (hj : j < rowDenominator (D.rows i)) :
    pickBundle (rowDenominator (D.rows i)) (D.rows i) j = some (rowLabel D i j) := by
  let d := rowDenominator (D.rows i)
  have hs := rowDenominator_spec (D.rows i)
  have hw := (pickBundle_count d (D.rows i)
    (fun x hx => ⟨D.pos i x hx,hs.2.1 x hx⟩) ∅).1
  rw [D.total,mul_one] at hw
  have hl : ((D.rows i).map fun x => rowMultiplicity d x.2).sum = d := by exact_mod_cast hw
  obtain ⟨B,hB⟩ := pickBundle_exists (D.rows i) (d := d) (j := j) (hl.symm ▸ hj)
  unfold rowLabel
  rw [hB]
  rfl

-- uses: rowLabel_eq uniformBundleLaw rowDenominator_spec
theorem rowLabel_mass (i : Fin I.n) (B : Finset (Fin I.m)) :
    let d := rowDenominator (D.rows i)
    (∑ j ∈ Finset.range d, if rowLabel D i j = B then (1 : ℝ≥0∞) else 0) / d =
      requestPMF D i B := by
  let d := rowDenominator (D.rows i)
  have hs : 0 < (d : ℝ) := by exact_mod_cast (rowDenominator_spec (D.rows i)).1
  have he := uniformBundleLaw D i B
  let A := (Finset.range d).filter fun j => pickBundle d (D.rows i) j = some B
  have hA : ((Finset.range d).filter fun j => rowLabel D i j = B) = A := by
    ext j
    by_cases hj : j < d
    · simp only [A,d,Finset.mem_filter,rowLabel_eq D i hj,Option.some.injEq]
    · simp [A,hj]
  have ha : (A.card : ℚ) / d = D.prob i (· = B) := by
    simpa only [A,d,Finset.sum_boole] using he
  change (∑ j ∈ Finset.range d, if rowLabel D i j = B then (1 : ℝ≥0∞) else 0) / d =
    ENNReal.ofReal (D.prob i (· = B) : ℝ)
  rw [Finset.sum_boole,hA,← ha,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos hs,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]

-- uses: rowLabel_mass
theorem rowLabel_pos (i : Fin I.n) {j : ℕ} (hj : j < rowDenominator (D.rows i)) :
    requestPMF D i (rowLabel D i j) ≠ 0 := by
  rw [← rowLabel_mass]
  let d := rowDenominator (D.rows i)
  have hp : 1 ≤ ∑ k ∈ Finset.range d, if rowLabel D i k = rowLabel D i j then (1 : ℝ≥0∞) else 0 := by
    simpa using Finset.single_le_sum
      (f := fun k => if rowLabel D i k = rowLabel D i j then (1 : ℝ≥0∞) else 0)
      (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
  exact (ENNReal.div_pos (zero_lt_one.trans_le hp).ne' (ENNReal.natCast_ne_top d)).ne'

-- uses: rowLabel_mass
theorem rowLabel_average (i : Fin I.n) (f : Finset (Fin I.m) → ℝ≥0∞) :
    let d := rowDenominator (D.rows i)
    (∑ j ∈ Finset.range d, f (rowLabel D i j)) / d =
      ∑ B, requestPMF D i B * f B := by
  simp_rw [← rowLabel_mass D i]
  simp only [ENNReal.div_eq_inv_mul,mul_assoc,← Finset.mul_sum]
  apply congrArg ((rowDenominator (D.rows i) : ℝ≥0∞)⁻¹ * ·)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [ite_mul]

def observed (F : Finset (ColorEdge I.n)) (ω : Labeling I) : Set (Labeling I) :=
  (F : Set (ColorEdge I.n)).pi fun e => {ω e}

def conditioned (F : Finset (ColorEdge I.n)) (ω : Labeling I) (f : Labeling I → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ η in observed F ω, f η ∂edgeMeasure D) / edgeMeasure D (observed F ω)

variable (F : Finset (ColorEdge I.n)) (ω : Labeling I)

theorem measurable_observed : MeasurableSet (observed F ω) := by
  exact MeasurableSet.pi F.countable_toSet fun _ _ => measurableSet_singleton _

theorem mem_observed {η : Labeling I} : η ∈ observed F ω ↔ Set.EqOn ω η F := by
  exact ⟨fun h _ he => (show η _ = ω _ from h _ he).symm, fun h _ he => (h he).symm⟩

theorem observed_mass :
    edgeMeasure D (observed F ω) = ∏ e ∈ F, requestPMF D e.val.1 (ω e) := by
  rw [observed,edgeMeasure,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  exact Finset.prod_congr rfl fun _ _ => PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

-- uses: observed_mass
theorem observed_insert {e : ColorEdge I.n} (he : e ∉ F) (B : Finset (Fin I.m)) :
    edgeMeasure D (observed (insert e F) (Function.update ω e B)) =
      edgeMeasure D (observed F ω) * requestPMF D e.val.1 B := by
  rw [observed_mass,observed_mass,Finset.prod_insert he,Function.update_self,mul_comm]
  apply congrArg (· * _)
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [Function.update_of_ne (fun h : z = e => he (h ▸ hz))]

-- uses: mem_observed
theorem observed_next {e : ColorEdge I.n} (he : e ∉ F) (B : Finset (Fin I.m)) (η : Labeling I) :
    η ∈ observed (insert e F) (Function.update ω e B) ↔ η ∈ observed F ω ∧ η e = B := by
  rw [mem_observed,mem_observed]
  constructor
  · intro h
    constructor
    · intro z hz
      have hh := h (Finset.mem_insert_of_mem hz)
      rwa [Function.update_of_ne (fun a : z = e => he (a ▸ hz : e ∈ F))] at hh
    · simpa using (h (Finset.mem_insert_self ..)).symm
  · rintro ⟨h,hB⟩ z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa using hB.symm
    rw [Function.update_of_ne (fun a : z = e => he (a ▸ hz))]
    exact h hz

-- uses: observed_next measurable_observed
theorem observed_split {e : ColorEdge I.n} (he : e ∉ F) (f : Labeling I → ℝ≥0∞) :
    (∫⁻ η in observed F ω, f η ∂edgeMeasure D) =
      ∑ B, ∫⁻ η in observed (insert e F) (Function.update ω e B), f η ∂edgeMeasure D := by
  let A := fun B => observed (insert e F) (Function.update ω e B)
  have hu : observed F ω = ⋃ B ∈ (Finset.univ : Finset (Finset (Fin I.m))), A B := by
    ext η
    simp [A,observed_next F ω he]
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset (Fin I.m)))) A := by
    intro B _ C _ hne
    refine Set.disjoint_left.mpr fun η hb hc => hne ?_
    exact ((observed_next F ω he B η).mp hb).2.symm.trans ((observed_next F ω he C η).mp hc).2
  rw [hu]
  exact lintegral_biUnion_finset hd (fun _ _ => measurable_observed _ _) f

theorem conditioned_empty (f : Labeling I → ℝ≥0∞) :
    conditioned D ∅ ω f = ∫⁻ η, f η ∂edgeMeasure D := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  simp [conditioned,observed]

theorem mul_conditioned (f : Labeling I → ℝ≥0∞) :
    edgeMeasure D (observed F ω) * conditioned D F ω f =
      ∫⁻ η in observed F ω, f η ∂edgeMeasure D := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  by_cases h : edgeMeasure D (observed F ω) = 0
  · rw [h,zero_mul,Measure.restrict_eq_zero.mpr h,lintegral_zero_measure]
  exact ENNReal.mul_div_cancel h (measure_ne_top _ _)

-- uses: mul_conditioned observed_insert observed_split rowLabel_average
theorem conditioned_draw {e : ColorEdge I.n} (he : e ∉ F)
    (hp : edgeMeasure D (observed F ω) ≠ 0) (f : Labeling I → ℝ≥0∞) :
    let d := rowDenominator (D.rows e.val.1)
    (∑ j ∈ Finset.range d, conditioned D (insert e F)
      (Function.update ω e (rowLabel D e.val.1 j)) f) / d = conditioned D F ω f := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  let v := fun B => conditioned D (insert e F) (Function.update ω e B) f
  refine (rowLabel_average D e.val.1 v).trans ?_
  have he : edgeMeasure D (observed F ω) * (∑ B, requestPMF D e.val.1 B * v B) =
      ∫⁻ η in observed F ω, f η ∂edgeMeasure D := by
    rw [Finset.mul_sum,observed_split D F ω he]
    apply Finset.sum_congr rfl
    intro B _
    rw [← mul_assoc,← observed_insert D F ω he B]
    exact mul_conditioned D _ _ f
  rw [conditioned,← he,ENNReal.div_eq_inv_mul,← mul_assoc,ENNReal.inv_mul_cancel hp
    (measure_ne_top _ _),one_mul]

-- uses: measurable_observed
theorem conditioned_constant (hp : edgeMeasure D (observed F ω) ≠ 0)
    {f : Labeling I → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ᵐ η ∂edgeMeasure D, η ∈ observed F ω → f η = a) :
    conditioned D F ω f = a := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  have hs : f =ᵐ[(edgeMeasure D).restrict (observed F ω)] fun _ => a := by
    filter_upwards [ae_restrict_mem (measurable_observed F ω),ae_restrict_of_ae h] with η hm he
    exact he hm
  rw [conditioned,lintegral_congr_ae hs,lintegral_const,Measure.restrict_apply_univ,
    ENNReal.div_eq_inv_mul,mul_left_comm,ENNReal.inv_mul_cancel hp (measure_ne_top _ _),mul_one]

-- uses: measurable_observed
theorem conditioned_step (hp : edgeMeasure D (observed F ω) ≠ 0)
    {f g : Labeling I → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ᵐ η ∂edgeMeasure D, η ∈ observed F ω → a + f η ≤ g η) :
    a + conditioned D F ω f ≤ conditioned D F ω g := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  have hh : (∫⁻ η in observed F ω, a + f η ∂edgeMeasure D) ≤
      ∫⁻ η in observed F ω, g η ∂edgeMeasure D := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurable_observed F ω),ae_restrict_of_ae h] with η hm he
    exact he hm
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ] at hh
  rw [conditioned,conditioned,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [mul_add,mul_left_comm _ a,ENNReal.inv_mul_cancel hp (measure_ne_top _ _),mul_one]

end
end SantaClaus
