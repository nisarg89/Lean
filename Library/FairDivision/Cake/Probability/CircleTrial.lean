import FairDivision.Cake.Model
import Mathlib.MeasureTheory.Function.Floor
import FairDivision.Cake.Probability.CircleUpperHalf
import FairDivision.Cake.Probability.CircleFourCorners

/-!
# Analytic one- and two-arc trial

The first three coordinates are independent ranks. The fourth is a separate
fair coin. This file does not choose or use physical cut replies.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.CircleTrial

open MeasureTheory Set
open scoped ENNReal NNReal

abbrev Circle := AddCircle (1 : ℝ)
abbrev TrialSeed := Fin 4 → Point
private abbrev Base := Point × Point × Point
private abbrev rankVol : Measure Point := volume
private abbrev haar : Measure Circle := volume

private def baseLaw : Measure Base := rankVol.prod (rankVol.prod rankVol)

def trialLaw : Measure TrialSeed := Measure.pi (fun _ : Fin 4 => rankVol)

def turn (x : ℝ) : Circle := (x : Circle)

def rem (x a : ℝ) : ℝ := x - (⌊x / a⌋ : ℝ) * a

private theorem rem_mem_Ico (x : ℝ) {a : ℝ} (ha : 0 < a) : rem x a ∈ Ico 0 a := by
  constructor
  · have h := (le_div_iff₀ ha).mp (Int.floor_le (x / a))
    exact sub_nonneg.mpr h
  · have h := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x / a))
    unfold rem
    linarith

/-- Real lifts before projecting to the circle; lengths are preserved even at seam ranks. -/
def arcRanks (α : ℝ) (u : TrialSeed) : ℝ × ℝ × ℝ × ℝ :=
  let x := (u 0).val
  let t := rem (u 1).val α
  let d := rem (u 2).val (1 - α)
  (x, x + t, x + t + d, x + d + α)

theorem arcRanks_ordered (α : ℝ) (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed) :
    let (a, b, c, d) := arcRanks α u
    a ≤ b ∧ b ≤ c ∧ c < d ∧ d < a + 1 ∧ (b - a) + (d - c) = α := by
  have h₀ := rem_mem_Ico (u 1).val (show 0 < α by linarith [hα.1])
  have h₁ := rem_mem_Ico (u 2).val (show 0 < 1 - α by linarith [hα.2])
  dsimp [arcRanks]
  exact ⟨by linarith [h₀.1], by linarith [h₁.1], by linarith [h₀.2],
    by linarith [h₁.2], by ring⟩

private theorem turn_add (x y : ℝ) : turn (x + y) = turn x + turn y :=
  AddCircle.coe_add 1 x y

private theorem turn_sub (x y : ℝ) : turn (x - y) = turn x - turn y :=
  AddCircle.coe_sub 1 x y

private theorem turn_int_mul (m : ℤ) (x : ℝ) : turn ((m : ℝ) * x) = m • turn x := by
  rw [← zsmul_eq_mul]
  exact AddCircle.coe_zsmul (1 : ℝ)

private theorem turn_one : turn 1 = 0 := AddCircle.coe_period 1

private theorem turn_rem_one (x : ℝ) : turn (rem x 1) = turn x := by
  simp only [rem, turn_sub, turn_int_mul, turn_one, zsmul_zero, sub_zero]

private theorem one_endpoint_interior {x y : ℝ} (hxy : x < y) (hy : y < x + 1) :
    rem x 1 ∈ Ioo (0 : ℝ) 1 ∨ rem y 1 ∈ Ioo (0 : ℝ) 1 := by
  by_contra! h
  have hxI : rem x 1 ∈ Ico (0 : ℝ) 1 := rem_mem_Ico _ zero_lt_one
  have hyI : rem y 1 ∈ Ico (0 : ℝ) 1 := rem_mem_Ico _ zero_lt_one
  have hx0 : rem x 1 = 0 := le_antisymm (le_of_not_gt fun hpos => h.1 ⟨hpos, hxI.2⟩) hxI.1
  have hy0 : rem y 1 = 0 := le_antisymm (le_of_not_gt fun hpos => h.2 ⟨hpos, hyI.2⟩) hyI.1
  have hxturn : turn x = 0 := by rw [← turn_rem_one x, hx0]; rfl
  have hyturn : turn y = 0 := by rw [← turn_rem_one y, hy0]; rfl
  have hzero : turn (y - x) = 0 := by rw [turn_sub, hxturn, hyturn, sub_zero]
  have hz : y - x = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (show y - x ∈ Ico (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)).mp hzero
  linarith

/-- On every tape, at least one endpoint of a nonempty offered arc is off the seam. -/
theorem trialHasInteriorRank (α : ℝ) (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed) :
    let (a, _, c, d) := arcRanks α u
    if (u 3).val < 1 / 2 then rem a 1 ∈ Ioo (0 : ℝ) 1 ∨ rem (a + α) 1 ∈ Ioo (0 : ℝ) 1
    else rem c 1 ∈ Ioo (0 : ℝ) 1 ∨ rem d 1 ∈ Ioo (0 : ℝ) 1 := by
  have ho := arcRanks_ordered α hα u
  dsimp [arcRanks] at ho ⊢
  split
  · exact one_endpoint_interior (by linarith [hα.1]) (by linarith [hα.2])
  · exact one_endpoint_interior ho.2.2.1 (by linarith [ho.1, ho.2.1, ho.2.2.2.1])

/-- Exact real-remainder shifts, projected to the circle. No null-tape exclusion is needed. -/
theorem rem_shift_alignment (α x t₀ d₀ : ℝ) :
    let m : ℤ := ⌊t₀ / α⌋
    let l : ℤ := ⌊d₀ / (1 - α)⌋
    turn (x + rem t₀ α) = turn (x + t₀) + (-m) • turn α ∧
    turn (x + rem t₀ α + rem d₀ (1 - α)) = turn (x + t₀ + d₀) + (l - m) • turn α ∧
    turn (x + rem d₀ (1 - α) + α) = turn (x + d₀) + (l + 1) • turn α := by
  simp only [rem, turn_add, turn_sub, turn_int_mul, turn_one, zero_sub, zsmul_neg,
    neg_zsmul, sub_zsmul, add_zsmul, one_zsmul]
  constructor
  · abel
  · constructor <;> abel

/-- Below the upper endpoints of the rank tapes, the three shift costs sum to at most nine. -/
theorem rem_shift_sizes (α : ℝ) (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (t₀ d₀ : Point)
    (ht : t₀.val < 1) (hd : d₀.val < 1) :
    let m : ℤ := ⌊t₀.val / α⌋
    let l : ℤ := ⌊d₀.val / (1 - α)⌋
    (-m).natAbs ≤ 3 ∧ (l - m).natAbs ≤ 4 ∧ (l + 1).natAbs ≤ 2 := by
  have ha : 0 < α := by linarith [hα.1]
  have hb : 0 < 1 - α := by linarith [hα.2]
  have hm₀ : 0 ≤ ⌊t₀.val / α⌋ := Int.floor_nonneg.mpr (div_nonneg t₀.property.1 ha.le)
  have hm₁ : ⌊t₀.val / α⌋ < 4 := by
    apply Int.floor_lt.mpr
    apply (div_lt_iff₀ ha).mpr
    change t₀.val < (4 : ℝ) * α
    linarith [hα.1]
  have hl₀ : 0 ≤ ⌊d₀.val / (1 - α)⌋ :=
    Int.floor_nonneg.mpr (div_nonneg d₀.property.1 hb.le)
  have hl₁ : ⌊d₀.val / (1 - α)⌋ < 2 := by
    apply Int.floor_lt.mpr
    apply (div_lt_iff₀ hb).mpr
    change d₀.val < (2 : ℝ) * (1 - α)
    linarith [hα.2]
  dsimp
  omega

private def trialCoords (u : TrialSeed) : Base × Point := ((u 0, u 1, u 2), u 3)

private theorem trialCoords_preserving :
    MeasurePreserving trialCoords trialLaw (baseLaw.prod rankVol) := by
  let h₂ := measurePreserving_piFinTwo (fun _ : Fin 2 => rankVol)
  let h₃ := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => rankVol) 0
  let h₄ := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => rankVol) (Fin.last 3)
  let hb := ((MeasurePreserving.id rankVol).prod h₂).comp h₃
  let hs := Measure.measurePreserving_swap (μ := rankVol)
    (ν := Measure.pi fun _ : Fin 3 => rankVol)
  exact (hb.prod (MeasurePreserving.id rankVol)).comp (hs.comp h₄)

/-- Wrapping a uniform unit-interval rank gives Haar volume on the circle. -/
theorem turn_rank_preserving :
    MeasurePreserving (fun x : Point => turn x.val) rankVol haar := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, Measure.restrict_congr_set (μ := volume)
    (Ioc_ae_eq_Icc' (b := (1 : ℝ)) (measure_singleton (0 : ℝ)))] at h
  exact h.comp unitInterval.measurePreserving_coe

private theorem measurable_turn : Measurable turn := AddCircle.measurable_mk'

private theorem measurable_rem (a : ℝ) : Measurable (fun x => rem x a) := by
  unfold rem
  exact measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
    (measurable_id.div_const a).floor).mul_const a)

private theorem anchored_preserving {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (g : X → ℝ) (hg : Measurable g) :
    MeasurePreserving (fun z : Point × X => turn (z.1.val + g z.2)) (rankVol.prod ν) haar := by
  let f := fun z : Point × X => turn (z.1.val + g z.2)
  have hf : Measurable f := measurable_turn.comp
    ((measurable_subtype_coe.comp measurable_fst).add (hg.comp measurable_snd))
  refine ⟨hf, ?_⟩
  ext A hA
  rw [Measure.map_apply hf hA, Measure.prod_apply_symm (hf hA)]
  have hsec (s : X) : rankVol ((fun r : Point => (r, s)) ⁻¹' (f ⁻¹' A)) = haar A := by
    let h := (measurePreserving_add_right haar (turn (g s))).comp turn_rank_preserving
    simpa only [f, turn_add, preimage_preimage, Function.comp_def] using
      h.measure_preimage hA.nullMeasurableSet
  simp_rw [hsec]
  simp

private def offsetT (α : ℝ) (z : Point × Point) : ℝ := rem z.1.val α
private def offsetD (α : ℝ) (z : Point × Point) : ℝ := rem z.2.val (1 - α)

private theorem measurable_offsetT (α : ℝ) : Measurable (offsetT α) :=
  (measurable_rem α).comp (measurable_subtype_coe.comp measurable_fst)

private theorem measurable_offsetD (α : ℝ) : Measurable (offsetD α) :=
  (measurable_rem (1 - α)).comp (measurable_subtype_coe.comp measurable_snd)

private theorem trial_anchor (g : Point × Point → ℝ) (hg : Measurable g) :
    MeasurePreserving (fun u : TrialSeed => turn ((u 0).val + g (u 1, u 2))) trialLaw haar := by
  have h := anchored_preserving (rankVol.prod rankVol) g hg
  exact h.comp ((measurePreserving_fst (μ := baseLaw) (ν := rankVol)).comp trialCoords_preserving)

/-- Every actual endpoint has uniform marginal rank, without conditioning on acceptance. -/
theorem arcRanks_marginals (α : ℝ) :
    MeasurePreserving (fun u => turn (arcRanks α u).1) trialLaw haar ∧
    MeasurePreserving (fun u => turn (arcRanks α u).2.1) trialLaw haar ∧
    MeasurePreserving (fun u => turn (arcRanks α u).2.2.1) trialLaw haar ∧
    MeasurePreserving (fun u => turn (arcRanks α u).2.2.2) trialLaw haar ∧
    MeasurePreserving (fun u => turn ((arcRanks α u).1 + α)) trialLaw haar := by
  refine ⟨?_, trial_anchor (offsetT α) (measurable_offsetT α), ?_, ?_,
    trial_anchor (fun _ => α) measurable_const⟩
  · simpa only [arcRanks, add_zero] using trial_anchor (fun _ => 0) measurable_const
  · simpa only [arcRanks, offsetT, offsetD, ← add_assoc] using
      trial_anchor (fun z => offsetT α z + offsetD α z)
        ((measurable_offsetT α).add (measurable_offsetD α))
  · simpa only [arcRanks, offsetD, ← add_assoc] using
      trial_anchor (fun z => offsetD α z + α) ((measurable_offsetD α).add_const α)

/-- The five actual endpoints simultaneously avoid any fixed countable rank set almost surely. -/
theorem arcRanks_avoid (α : ℝ) (_hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2))
    (B : Set Circle) (hB : B.Countable) :
    ∀ᵐ u ∂trialLaw,
      let (a, b, c, d) := arcRanks α u
      turn a ∉ B ∧ turn b ∉ B ∧ turn c ∉ B ∧ turn d ∉ B ∧ turn (a + α) ∉ B := by
  have : NullSingletonClass haar := ⟨fun x => by
    rw [← Metric.closedBall_zero (x := x), AddCircle.volume_closedBall]
    norm_num⟩
  have hnull : ∀ᵐ x ∂haar, x ∉ B := ae_iff.mpr (by simpa using hB.measure_zero haar)
  have avoid (f : TrialSeed → Circle) (hf : MeasurePreserving f trialLaw haar) :
      ∀ᵐ u ∂trialLaw, f u ∉ B :=
    hf.quasiMeasurePreserving.ae hnull
  obtain ⟨ha, hb, hc, hd, he⟩ := arcRanks_marginals α
  filter_upwards [avoid _ ha, avoid _ hb, avoid _ hc, avoid _ hd, avoid _ he]
  exact fun _ ha hb hc hd he => ⟨ha, hb, hc, hd, he⟩

private def rawCircle (z : Base) : Circle × Circle × Circle :=
  (turn z.1.val, turn z.2.1.val, turn z.2.2.val)

private theorem rawCircle_preserving :
    MeasurePreserving rawCircle baseLaw (haar.prod (haar.prod haar)) :=
  turn_rank_preserving.prod (turn_rank_preserving.prod turn_rank_preserving)

/-- The unwrapped rank and the two independent offsets have Haar product law. -/
theorem raw_trial_preserving :
    MeasurePreserving (fun u : TrialSeed => (turn (u 0).val, turn (u 1).val, turn (u 2).val))
      trialLaw (haar.prod (haar.prod haar)) :=
  rawCircle_preserving.comp
    ((measurePreserving_fst (μ := baseLaw) (ν := rankVol)).comp trialCoords_preserving)

private theorem offsets_lt_one : ∀ᵐ z ∂rankVol.prod rankVol, z.1.val < 1 ∧ z.2.val < 1 := by
  have h : ∀ᵐ x ∂rankVol, x.val < 1 := by
    filter_upwards [rankVol.ae_ne (1 : Point)] with x hx
    exact lt_of_le_of_ne x.property.2 (fun he => hx (Subtype.ext he))
  filter_upwards [
    (measurePreserving_fst (μ := rankVol) (ν := rankVol)).quasiMeasurePreserving.ae h,
    (measurePreserving_snd (μ := rankVol) (ν := rankVol)).quasiMeasurePreserving.ae h]
  exact fun _ ht hd => ⟨ht, hd⟩

private def anchor (g : Point × Point → ℝ) (z : Base) : Circle := turn (z.1.val + g z.2)

private def changeEvent (H : Set Circle) (g g' : Point × Point → ℝ) : Set Base :=
  {z | (anchor g z ∈ H) ≠ (anchor g' z ∈ H)}

private theorem changeEvent_measurable {H : Set Circle} (hH : MeasurableSet H)
    {g g' : Point × Point → ℝ} (hg : Measurable g) (hg' : Measurable g') :
    MeasurableSet (changeEvent H g g') := by
  have ha := (anchored_preserving (rankVol.prod rankVol) g hg).measurable hH
  have hb := (anchored_preserving (rankVol.prod rankVol) g' hg').measurable hH
  convert (ha.diff hb).union (hb.diff ha) using 1
  ext z
  simp only [changeEvent, anchor, mem_ofPred_eq, mem_union, mem_sdiff, mem_preimage,
    ne_eq, eq_iff_iff]
  tauto

private theorem changeEvent_le (ξ : Circle → ℝ) (hξ : Measurable ξ) (H : Set Circle)
    (hH : MeasurableSet H) (horder : ∀ x ∈ H, ∀ y ∉ H, ξ y ≤ ξ x)
    (s : Circle) {g g' : Point × Point → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (m : Point × Point → ℤ) (N : ℕ)
    (hshift : ∀ z : Base, anchor g' z = anchor g z + m z.2 • s)
    (hsize : ∀ᵐ z ∂rankVol.prod rankVol, (m z).natAbs ≤ N) :
    baseLaw (changeEvent H g g') ≤
      (2 * (N : ℝ≥0∞)) * haar {x | ξ (x + s) ≤ ξ x} := by
  let P := haar {x | ξ (x + s) ≤ ξ x}
  unfold baseLaw
  rw [Measure.prod_apply_symm (changeEvent_measurable hH hg hg')]
  calc
    _ ≤ ∫⁻ _, (2 * (N : ℝ≥0∞)) * P ∂(rankVol.prod rankVol) := by
      apply lintegral_mono_ae
      filter_upwards [hsize] with z hz
      let E : Set Circle := {x | (x ∈ H) ≠ (x + m z • s ∈ H)}
      have hE : MeasurableSet E := by
        have hK := (measurable_id.add_const (m z • s)) hH
        convert (hH.diff hK).union (hK.diff hH) using 1
        ext x
        by_cases hx : x ∈ H <;> by_cases hy : x + m z • s ∈ H <;> simp [E, hx, hy]
      have hpre : (fun x : Point => (x, z)) ⁻¹' changeEvent H g g' =
          (fun x : Point => turn (x.val + g z)) ⁻¹' E := by
        ext x
        change (anchor g (x, z) ∈ H) ≠ (anchor g' (x, z) ∈ H) ↔ _
        rw [hshift]
        rfl
      have hpres := (measurePreserving_add_right haar (turn (g z))).comp turn_rank_preserving
      have heq : rankVol ((fun x : Point => turn (x.val + g z)) ⁻¹' E) = haar E := by
        simpa only [turn_add, Function.comp_def] using
          hpres.measure_preimage hE.nullMeasurableSet
      rw [hpre, heq]
      have hc : ((m z).natAbs : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hz
      refine (CircleUpperHalf.upperHalf_shift ξ hξ H hH horder s (m z)).trans ?_
      change (2 * ((m z).natAbs : ℝ≥0∞)) * P ≤ (2 * (N : ℝ≥0∞)) * P
      gcongr
    _ = _ := by simp [P]

private def rawT (z : Point × Point) : ℝ := z.1.val
private def rawD (z : Point × Point) : ℝ := z.2.val
private def addOffset (f g : Point × Point → ℝ) (z : Point × Point) : ℝ := f z + g z
private def endOffset (α : ℝ) (z : Point × Point) : ℝ := offsetD α z + α

private theorem anchor_measurable (g : Point × Point → ℝ) (hg : Measurable g) :
    Measurable (anchor g) := (anchored_preserving (rankVol.prod rankVol) g hg).measurable

private def ideal (H : Set Circle) : Set Base :=
  {z | anchor (fun _ => 0) z ∈ H ∧ anchor (addOffset rawT rawD) z ∈ H ∧
    anchor rawT z ∉ H ∧ anchor rawD z ∉ H}

private def firstAccept (α : ℝ) (ξ : Circle → ℝ) : Set Base :=
  {z | ξ (anchor (fun _ => α) z) ≤ ξ (anchor (fun _ => 0) z)}

private def secondAccept (α : ℝ) (ξ : Circle → ℝ) : Set Base :=
  {z | ξ (anchor (offsetT α) z) - ξ (anchor (fun _ => 0) z) +
    (ξ (anchor (endOffset α) z) - ξ (anchor (addOffset (offsetT α) (offsetD α)) z)) ≤ 0}

private def singleAccept (s : Circle) (ξ : Circle → ℝ) : Set Circle := {x | ξ (x + s) ≤ ξ x}

/-- Acceptance on the one-arc branch or the two-arc branch, using the separate coin. -/
def analyticAccept (α : ℝ) (ξ : Circle → ℝ) (u : TrialSeed) : Prop :=
  let x := (u 0).val
  let (a, b, c, d) := arcRanks α u
  if (u 3).val < 1 / 2 then ξ (turn (x + α)) ≤ ξ (turn x)
  else ξ (turn b) - ξ (turn a) + (ξ (turn d) - ξ (turn c)) ≤ 0

private theorem base_first_mass (α : ℝ) (ξ : Circle → ℝ) (hξ : Measurable ξ) :
    baseLaw (firstAccept α ξ) = haar (singleAccept (turn α) ξ) := by
  have hS : MeasurableSet (singleAccept (turn α) ξ) :=
    measurableSet_le (hξ.comp (measurable_id.add_const _)) hξ
  have h := (anchored_preserving (rankVol.prod rankVol) (fun _ => 0) measurable_const)
  have hm := h.measure_preimage hS.nullMeasurableSet
  have he : anchor (fun _ => 0) ⁻¹' singleAccept (turn α) ξ = firstAccept α ξ := by
    ext z
    simp [anchor, singleAccept, firstAccept, turn_add]
  rw [← he]
  exact hm

private theorem ideal_mass (H : Set Circle) (hH : MeasurableSet H)
    (hhalf : haar H = (1 / 2 : ℝ≥0∞)) : (1 / 16 : ℝ≥0∞) ≤ baseLaw (ideal H) := by
  let E : Set (Circle × Circle × Circle) :=
    {z | z.1 ∈ H ∧ z.1 + z.2.1 + z.2.2 ∈ H ∧ z.1 + z.2.1 ∉ H ∧ z.1 + z.2.2 ∉ H}
  have h₂ : Measurable (fun z : Circle × Circle × Circle => z.1 + z.2.1) := by fun_prop
  have h₃ : Measurable (fun z : Circle × Circle × Circle => z.1 + z.2.2) := by fun_prop
  have hE : MeasurableSet E :=
    (measurable_fst hH).inter ((h₂.add (measurable_snd.comp measurable_snd) hH).inter
      ((h₂ hH).compl.inter (h₃ hH).compl))
  have he : rawCircle ⁻¹' E = ideal H := by
    ext z
    simp [rawCircle, E, ideal, anchor, addOffset, rawT, rawD, turn_add, add_assoc]
  have h := rawCircle_preserving.measure_preimage hE.nullMeasurableSet
  rw [he] at h
  exact (CircleFourCorners.fourCorners H hH hhalf).trans_eq h.symm

private theorem base_second_bound (α : ℝ) (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2))
    (ξ : Circle → ℝ) (hξ : Measurable ξ) (H : Set Circle) (hH : MeasurableSet H)
    (hhalf : haar H = (1 / 2 : ℝ≥0∞)) (horder : ∀ x ∈ H, ∀ y ∉ H, ξ y ≤ ξ x) :
    (1 / 16 : ℝ≥0∞) ≤ baseLaw (secondAccept α ξ) + 18 * haar (singleAccept (turn α) ξ) := by
  let B := changeEvent H rawT (offsetT α)
  let C := changeEvent H (addOffset rawT rawD) (addOffset (offsetT α) (offsetD α))
  let D := changeEvent H rawD (endOffset α)
  let p := haar (singleAccept (turn α) ξ)
  have ht₀ : Measurable rawT := measurable_subtype_coe.comp measurable_fst
  have hd₀ : Measurable rawD := measurable_subtype_coe.comp measurable_snd
  have ht := measurable_offsetT α
  have hd := measurable_offsetD α
  have hB : baseLaw B ≤ (2 * (3 : ℝ≥0∞)) * p := by
    apply changeEvent_le ξ hξ H hH horder (turn α) ht₀ ht (fun z => -⌊z.1.val / α⌋) 3
    · intro z
      exact (rem_shift_alignment α z.1.val z.2.1.val z.2.2.val).1
    · filter_upwards [offsets_lt_one] with z hz
      exact (rem_shift_sizes α hα z.1 z.2 hz.1 hz.2).1
  have hC : baseLaw C ≤ (2 * (4 : ℝ≥0∞)) * p := by
    apply changeEvent_le ξ hξ H hH horder (turn α) (ht₀.add hd₀) (ht.add hd)
      (fun z => ⌊z.2.val / (1 - α)⌋ - ⌊z.1.val / α⌋) 4
    · intro z
      simpa only [anchor, addOffset, rawT, rawD, offsetT, offsetD, Pi.add_apply, ← add_assoc] using
        (rem_shift_alignment α z.1.val z.2.1.val z.2.2.val).2.1
    · filter_upwards [offsets_lt_one] with z hz
      exact (rem_shift_sizes α hα z.1 z.2 hz.1 hz.2).2.1
  have hD : baseLaw D ≤ (2 * (2 : ℝ≥0∞)) * p := by
    apply changeEvent_le ξ hξ H hH horder (turn α) hd₀ (hd.add_const α)
      (fun z => ⌊z.2.val / (1 - α)⌋ + 1) 2
    · intro z
      simpa only [anchor, rawD, endOffset, offsetD, ← add_assoc] using
        (rem_shift_alignment α z.1.val z.2.1.val z.2.2.val).2.2
    · filter_upwards [offsets_lt_one] with z hz
      exact (rem_shift_sizes α hα z.1 z.2 hz.1 hz.2).2.2
  have hsub : ideal H ⊆ secondAccept α ξ ∪ (B ∪ (C ∪ D)) := by
    intro z hz
    by_cases hb : z ∈ B
    · exact Or.inr (Or.inl hb)
    by_cases hc : z ∈ C
    · exact Or.inr (Or.inr (Or.inl hc))
    by_cases hd' : z ∈ D
    · exact Or.inr (Or.inr (Or.inr hd'))
    have hbb : (anchor rawT z ∈ H) = (anchor (offsetT α) z ∈ H) := Classical.not_not.mp hb
    have hcc : (anchor (addOffset rawT rawD) z ∈ H) =
        (anchor (addOffset (offsetT α) (offsetD α)) z ∈ H) := Classical.not_not.mp hc
    have hdd : (anchor rawD z ∈ H) = (anchor (endOffset α) z ∈ H) := Classical.not_not.mp hd'
    have h₁ := horder _ hz.1 _ (hbb ▸ hz.2.2.1 : anchor (offsetT α) z ∉ H)
    have h₂ := horder _ (hcc ▸ hz.2.1 : anchor (addOffset (offsetT α) (offsetD α)) z ∈ H)
      _ (hdd ▸ hz.2.2.2 : anchor (endOffset α) z ∉ H)
    apply Or.inl
    change ξ (anchor (offsetT α) z) - ξ (anchor (fun _ => 0) z) +
      (ξ (anchor (endOffset α) z) - ξ (anchor (addOffset (offsetT α) (offsetD α)) z)) ≤ 0
    linarith
  calc
    (1 / 16 : ℝ≥0∞) ≤ baseLaw (ideal H) := ideal_mass H hH hhalf
    _ ≤ baseLaw (secondAccept α ξ ∪ (B ∪ (C ∪ D))) := measure_mono hsub
    _ ≤ baseLaw (secondAccept α ξ) + (baseLaw B + (baseLaw C + baseLaw D)) := by
      grw [measure_union_le, measure_union_le, measure_union_le]
    _ ≤ baseLaw (secondAccept α ξ) +
        ((2 * (3 : ℝ≥0∞)) * p + ((2 * (4 : ℝ≥0∞)) * p + (2 * (2 : ℝ≥0∞)) * p)) :=
      add_le_add (le_refl _) (add_le_add hB (add_le_add hC hD))
    _ = baseLaw (secondAccept α ξ) + 18 * p := by
      rw [← add_mul, ← add_mul]
      norm_num

private def coinMid : Point := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem coin_low : rankVol (Iio coinMid) = (1 / 2 : ℝ≥0∞) := by
  rw [unitInterval.volume_Iio]
  norm_num [coinMid, ENNReal.ofReal_div_of_pos]

private theorem coin_high : rankVol (Ici coinMid) = (1 / 2 : ℝ≥0∞) := by
  rw [unitInterval.volume_Ici, show (1 : ℝ) - coinMid.val = coinMid.val by norm_num [coinMid],
    ← unitInterval.volume_Iio, coin_low]

private theorem coe_frac {n : ℝ≥0} (hn : n ≠ 0) :
    (((1 / n) : ℝ≥0) : ℝ≥0∞) = 1 / (n : ℝ≥0∞) := by
  rw [ENNReal.coe_div hn, ENNReal.coe_one]

/-- The equal mixture succeeds with probability at least one in 1152. -/
theorem circleTrial (α : ℝ) (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2))
    (ξ : Circle → ℝ) (hξ : Measurable ξ) :
    (1 / 1152 : ℝ≥0∞) ≤ trialLaw {u | analyticAccept α ξ u} := by
  have hFirst : MeasurableSet (firstAccept α ξ) := measurableSet_le
    (hξ.comp (anchor_measurable _ measurable_const))
    (hξ.comp (anchor_measurable _ measurable_const))
  have hSecond : MeasurableSet (secondAccept α ξ) := by
    have hb := hξ.comp (anchor_measurable _ (measurable_offsetT α))
    have ha := hξ.comp (anchor_measurable (fun _ => 0) measurable_const)
    have hd := hξ.comp (anchor_measurable (endOffset α) ((measurable_offsetD α).add_const α))
    have hc := hξ.comp (anchor_measurable (addOffset (offsetT α) (offsetD α))
      ((measurable_offsetT α).add (measurable_offsetD α)))
    exact measurableSet_le ((hb.sub ha).add (hd.sub hc)) measurable_const
  let p := haar (singleAccept (turn α) ξ)
  by_cases hp : (1 / 576 : ℝ≥0∞) ≤ p
  · have hsub : trialCoords ⁻¹' (firstAccept α ξ ×ˢ Iio coinMid) ⊆ {u | analyticAccept α ξ u} := by
      rintro u ⟨hu, hcoin⟩
      have hcoin' : (u 3).val < 1 / 2 := hcoin
      simpa only [mem_ofPred_eq, analyticAccept, arcRanks, hcoin', ite_true] using
        (show ξ (turn ((u 0).val + α)) ≤ ξ (turn (u 0).val) by
          simpa only [trialCoords, firstAccept, mem_ofPred_eq, anchor, add_zero] using hu)
    have hm := trialCoords_preserving.measure_preimage
      (hFirst.prod (measurableSet_Iio (a := coinMid))).nullMeasurableSet
    rw [Measure.prod_prod, coin_low, base_first_mass α ξ hξ] at hm
    calc
      (1 / 1152 : ℝ≥0∞) = (1 / 576 : ℝ≥0∞) * (1 / 2) := by
        have h : (1 / 1152 : ℝ≥0) = (1 / 576 : ℝ≥0) * (1 / 2) := by norm_num
        simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat,
          coe_frac (show (1152 : ℝ≥0) ≠ 0 by norm_num), coe_frac (show (576 : ℝ≥0) ≠ 0 by norm_num),
          coe_frac (show (2 : ℝ≥0) ≠ 0 by norm_num)] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
      _ ≤ p * (1 / 2) := by gcongr
      _ ≤ _ := hm.symm.trans_le (measure_mono hsub)
  · obtain ⟨H, hH, hhalf, horder⟩ := CircleUpperHalf.upperHalf ξ hξ
    have hbound := base_second_bound α hα ξ hξ H hH hhalf horder
    have herr : 18 * p ≤ (1 / 32 : ℝ≥0∞) := by
      calc
        18 * p ≤ 18 * (1 / 576 : ℝ≥0∞) := by
          have hp' : p ≤ (1 / 576 : ℝ≥0∞) := le_of_not_ge hp
          gcongr
        _ = _ := by
          have h : (18 : ℝ≥0) * (1 / 576) = 1 / 32 := by norm_num
          simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat,
            coe_frac (show (576 : ℝ≥0) ≠ 0 by norm_num),
            coe_frac (show (32 : ℝ≥0) ≠ 0 by norm_num)] using
            congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
    have hq : (1 / 32 : ℝ≥0∞) ≤ baseLaw (secondAccept α ξ) := by
      apply (ENNReal.add_le_add_iff_right (a := 1 / 32) (by finiteness)).mp
      calc
        (1 / 32 : ℝ≥0∞) + 1 / 32 = 1 / 16 := by
          have h : (1 / 32 : ℝ≥0) + 1 / 32 = 1 / 16 := by norm_num
          simpa only [ENNReal.coe_add, ENNReal.coe_ofNat,
            coe_frac (show (32 : ℝ≥0) ≠ 0 by norm_num),
            coe_frac (show (16 : ℝ≥0) ≠ 0 by norm_num)] using
            congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
        _ ≤ baseLaw (secondAccept α ξ) + 18 * p := hbound
        _ ≤ _ := add_le_add (le_refl _) herr
    have hsub : trialCoords ⁻¹' (secondAccept α ξ ×ˢ Ici coinMid) ⊆ {u | analyticAccept α ξ u} := by
      rintro u ⟨hu, hcoin⟩
      have hcoin' : ¬(u 3).val < 1 / 2 := not_lt_of_ge
        (show 1 / 2 ≤ (u 3).val from hcoin)
      simpa only [mem_ofPred_eq, analyticAccept, arcRanks, hcoin', ite_false, trialCoords,
        secondAccept, anchor, addOffset, offsetT, offsetD, endOffset, ← add_assoc, add_zero]
        using hu
    have hm := trialCoords_preserving.measure_preimage
      (hSecond.prod (measurableSet_Ici (a := coinMid))).nullMeasurableSet
    rw [Measure.prod_prod, coin_high] at hm
    calc
      (1 / 1152 : ℝ≥0∞) ≤ (1 / 32 : ℝ≥0∞) * (1 / 2) := by
        have h : (1 / 1152 : ℝ≥0) ≤ (1 / 32 : ℝ≥0) * (1 / 2) := by
          rw [show (1 / 32 : ℝ≥0) * (1 / 2) = 1 / 64 by norm_num]
          exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
        simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat,
          coe_frac (show (1152 : ℝ≥0) ≠ 0 by norm_num), coe_frac (show (32 : ℝ≥0) ≠ 0 by norm_num),
          coe_frac (show (2 : ℝ≥0) ≠ 0 by norm_num)] using ENNReal.coe_le_coe.mpr h
      _ ≤ baseLaw (secondAccept α ξ) * (1 / 2) := by gcongr
      _ ≤ _ := hm.symm.trans_le (measure_mono hsub)

end FairDivision.Cake.CircleTrial
