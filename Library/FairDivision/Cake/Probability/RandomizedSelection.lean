import FairDivision.Cake.Probability.UniformChoice
import FairDivision.Cake.Protocol.FreshTape

/-! A finite fresh-tape model for capped rank selection. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open FairDivision.Cake MeasureTheory Set
open scoped ENNReal

/-- Number of candidates surviving a pivot, expressed using one-based ranks. -/
def survivingCandidates (m desired pivot : ℕ) : ℕ :=
  if pivot < desired then m - pivot else if desired < pivot then pivot - 1 else 0

private theorem sum_range_cast_real (m : ℕ) :
    (∑ r ∈ Finset.range m, (r : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem mean_surviving_le (m desired : ℕ) (hm : 1 ≤ desired) (hm' : desired ≤ m) :
    (∑ r : Fin m, (survivingCandidates m desired (r.val + 1) : ℝ)) ≤
      (7 / 8 : ℝ) * m ^ 2 := by
  let a := desired - 1
  let b := m - desired
  have ha : a + 1 = desired := by dsimp [a]; omega
  have hab : desired + b = m := by dsimp [b]; omega
  let remaining (i : ℕ) : ℝ := survivingCandidates m desired (i + 1)
  change (∑ r : Fin m, remaining r.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range, ← hab, Finset.sum_range_add, ← ha,
    Finset.sum_range_succ]
  have hmid : remaining a = 0 := by
    unfold remaining survivingCandidates
    rw [ha]
    simp
  have hleft : (∑ i ∈ Finset.range a, remaining i) =
      (a : ℝ) * ((m : ℝ) - 1) - (a : ℝ) * ((a : ℝ) - 1) / 2 := by
    calc
      _ = ∑ i ∈ Finset.range a, ((m : ℝ) - 1 - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hlt : i + 1 < desired := by omega
        unfold remaining survivingCandidates
        rw [if_pos hlt, Nat.cast_sub (by omega), Nat.cast_add,
          Nat.cast_one]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, sum_range_cast_real]
        simp
        ring
  have hright : (∑ i ∈ Finset.range b, remaining (a + 1 + i)) =
      (b : ℝ) * (desired : ℝ) + (b : ℝ) * ((b : ℝ) - 1) / 2 := by
    calc
      _ = ∑ i ∈ Finset.range b, ((desired : ℝ) + i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [remaining, survivingCandidates, ha, not_lt.mpr (show desired ≤ desired + i + 1 by omega)]
      _ = _ := by
        rw [Finset.sum_add_distrib, sum_range_cast_real]
        simp
  rw [hleft, hmid, hright, ha, hab]
  have haR : (a : ℝ) + 1 = desired := by exact_mod_cast ha
  have habR : (desired : ℝ) + b = m := by exact_mod_cast hab
  have hmR : 0 ≤ (m : ℝ) := by positivity
  nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg (m : ℝ)]

/-- A power-of-two length cap with an absolute multiplier, sufficient to
make the fallback probability at most the inverse roster size. -/
def selectionCap (k : ℕ) : ℕ := 12 * Nat.clog 2 k

theorem selectionCap_decay (k : ℕ) (_hk : 1 ≤ k) :
    (7 / 8 : ℝ) ^ selectionCap k * (k : ℝ) ^ 2 ≤ 1 := by
  let r := Nat.clog 2 k
  have hk : (k : ℝ) ≤ (2 : ℝ)^r := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k
  have hcap : (7 / 8 : ℝ) ^ (12 : ℕ) ≤ 1 / 4 := by norm_num
  calc
    _ ≤ (7 / 8 : ℝ) ^ selectionCap k * ((2 : ℝ)^r) ^ 2 := by gcongr
    _ ≤ (1 / 4 : ℝ) ^ r * ((2 : ℝ)^r) ^ 2 := by
      unfold selectionCap
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcap _) (by positivity)
    _ = 1 := by
      rw [← pow_mul, Nat.mul_comm r, pow_mul, ← mul_pow]
      norm_num

/-- The retained side uses one-based ranks, with no target after success. -/
def survivingTarget (desired pivot : ℕ) : ℕ :=
  if pivot < desired then desired-pivot else if desired < pivot then desired else 0

theorem survivingTarget_valid (m desired pivot : ℕ)
    (h : desired = 0 ∧ m = 0 ∨ 1 ≤ desired ∧ desired ≤ m)
    (hp : 1 ≤ pivot) (hm : pivot ≤ m) :
    survivingTarget desired pivot = 0 ∧ survivingCandidates m desired pivot = 0 ∨
      1 ≤ survivingTarget desired pivot ∧
        survivingTarget desired pivot ≤ survivingCandidates m desired pivot := by
  unfold survivingTarget survivingCandidates
  split_ifs <;> omega

/-- Abstract expected total scan size, with fresh uniform successive pivot
ranks and truncation after the prescribed number of trials. -/
def cappedScanExpectation : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | fuel+1, m, d =>
    (m : ℝ) + (∑ p : Fin m,
      cappedScanExpectation fuel (survivingCandidates m d (p.val+1)) (survivingTarget d (p.val+1))) / m

/-- The abstract probability that the local selection cap forces completion
by the deterministic fallback. -/
def cappedFailureProbability : ℕ → ℕ → ℕ → ℝ
  | 0, m, _ => if m = 0 then 0 else 1
  | fuel+1, m, d =>
    (∑ p : Fin m,
      cappedFailureProbability fuel (survivingCandidates m d (p.val+1)) (survivingTarget d (p.val+1))) / m

theorem cappedScanExpectation_le (fuel m d : ℕ)
    (hd : d = 0 ∧ m = 0 ∨ 1 ≤ d ∧ d ≤ m) :
    cappedScanExpectation fuel m d ≤ 8*(m : ℝ) := by
  induction fuel generalizing m d with
  | zero => simp [cappedScanExpectation]
  | succ fuel ih =>
    rcases hd with ⟨rfl,rfl⟩ | ⟨hd, hdm⟩
    · simp [cappedScanExpectation]
    have hm : (0 : ℝ) < m := by exact_mod_cast (hd.trans hdm)
    have hsum :
        (∑ p : Fin m, cappedScanExpectation fuel
          (survivingCandidates m d (p.val+1)) (survivingTarget d (p.val+1))) ≤
            8*((7/8 : ℝ)*(m : ℝ)^2) := by
      calc
        _ ≤ ∑ p : Fin m, 8*(survivingCandidates m d (p.val+1) : ℝ) :=
          Finset.sum_le_sum fun p _ => ih _ _
            (survivingTarget_valid m d _ (Or.inr ⟨hd,hdm⟩) (by omega) p.isLt)
        _ = 8*(∑ p : Fin m, (survivingCandidates m d (p.val+1) : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mean_surviving_le m d hd hdm) (by positivity)
    unfold cappedScanExpectation
    have hs := (div_le_iff₀ hm).mpr (show (∑ p : Fin m, cappedScanExpectation fuel
      (survivingCandidates m d (p.val+1)) (survivingTarget d (p.val+1))) ≤ (7*(m : ℝ))*(m : ℝ)
      by nlinarith)
    linarith

theorem cappedFailureProbability_le (fuel m d : ℕ)
    (hd : d = 0 ∧ m = 0 ∨ 1 ≤ d ∧ d ≤ m) :
    cappedFailureProbability fuel m d ≤ (7/8 : ℝ)^fuel*(m : ℝ) := by
  induction fuel generalizing m d with
  | zero =>
    rcases hd with ⟨rfl,rfl⟩ | ⟨h, hm⟩
    · simp [cappedFailureProbability]
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast h.trans hm
      simpa [cappedFailureProbability, show m ≠ 0 by omega] using hm'
  | succ fuel ih =>
    rcases hd with ⟨rfl,rfl⟩ | ⟨hd, hdm⟩
    · simp [cappedFailureProbability]
    have hm : (0 : ℝ) < m := by exact_mod_cast (hd.trans hdm)
    have hsum :
        (∑ p : Fin m, cappedFailureProbability fuel
          (survivingCandidates m d (p.val+1)) (survivingTarget d (p.val+1))) ≤
            (7/8 : ℝ)^fuel*((7/8 : ℝ)*(m : ℝ)^2) := by
      calc
        _ ≤ ∑ p : Fin m, (7/8 : ℝ)^fuel*(survivingCandidates m d (p.val+1) : ℝ) :=
          Finset.sum_le_sum fun p _ => ih _ _
            (survivingTarget_valid m d _ (Or.inr ⟨hd,hdm⟩) (by omega) p.isLt)
        _ = (7/8 : ℝ)^fuel*(∑ p : Fin m, (survivingCandidates m d (p.val+1) : ℝ)) := by
          rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mean_surviving_le m d hd hdm) (by positivity)
    rw [cappedFailureProbability, div_le_iff₀ hm, pow_succ]
    exact hsum.trans_eq (by ring)

theorem cappedFailureProbability_linearFallback (m d : ℕ) (hm : 1 ≤ d) (hd : d ≤ m) :
    cappedFailureProbability (selectionCap m) m d * (m : ℝ)^2 ≤ m := by
  calc
    _ ≤ ((7/8 : ℝ)^selectionCap m*(m : ℝ))*(m : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (cappedFailureProbability_le _ _ _ (Or.inr ⟨hm,hd⟩)) (by positivity)
    _ = ((7/8 : ℝ)^selectionCap m*(m : ℝ)^2)*(m : ℝ) := by ring
    _ ≤ 1*(m : ℝ) := mul_le_mul_of_nonneg_right (selectionCap_decay _ (hm.trans hd)) (by positivity)
    _ = _ := one_mul _

namespace RandomizedSelection

/-- Pure replay of the candidates and desired rank. A fixed key gives the
total order on labels, and the seed is read at the supplied trial indices. -/
def trialCosts {n : ℕ} {κ : Type} [LinearOrder κ] (key : Agent n → κ)
    (trialIndex : ℕ → ℕ) (seed : Seed) :
    ℕ → Finset (Agent n) → ℕ → ℕ → ℕ × Option (Agent n)
  | 0, _, _, _ => (0,none)
  | fuel+1, r, desired, trial =>
    if hn : r.Nonempty then
      let pivot := UniformChoice.draw r hn (seed (trialIndex trial))
      let below := r.filter fun i => key i < key pivot
      let rank := below.card + 1
      if rank < desired then
        let rest := trialCosts key trialIndex seed fuel ((r.erase pivot) \ below)
          (desired-rank) (trial+1)
        (r.card + rest.1, rest.2)
      else if desired < rank then
        let rest := trialCosts key trialIndex seed fuel below desired (trial+1)
        (r.card + rest.1, rest.2)
      else (r.card,some pivot)
    else (0,none)

theorem trialCosts_measurable {n : ℕ} {κ : Type} [LinearOrder κ]
    [MeasurableSpace (Option (Agent n))] (key : Agent n → κ)
    (trialIndex : ℕ → ℕ) (fuel : ℕ) (r : Finset (Agent n)) (d t : ℕ) :
    Measurable (fun seed => trialCosts key trialIndex seed fuel r d t) := by
  classical
  induction fuel generalizing r d t with
  | zero => exact measurable_const
  | succ fuel ih =>
    by_cases nonempty : r.Nonempty
    · let pivot (seed : Seed) := UniformChoice.draw r nonempty (seed (trialIndex t))
      let next (p : Agent n) (seed : Seed) :=
        let below := r.filter fun i => key i < key p
        let rank := below.card + 1
        if rank < d then
          let rest := trialCosts key trialIndex seed fuel ((r.erase p) \ below) (d-rank) (t+1)
          (r.card + rest.1, rest.2)
        else if d < rank then
          let rest := trialCosts key trialIndex seed fuel below d (t+1)
          (r.card + rest.1, rest.2)
        else (r.card,some p)
      have hm : Measurable pivot :=
        (UniformChoice.measurable_draw r nonempty).comp (measurable_pi_apply (trialIndex t))
      have nextM (p : Agent n) : Measurable (next p) := by
        unfold next
        dsimp only
        split_ifs
        · exact ((measurable_const.add (ih _ _ _).fst)).prodMk (ih _ _ _).snd
        · exact ((measurable_const.add (ih _ _ _).fst)).prodMk (ih _ _ _).snd
        · exact measurable_const
      have main := (measurable_from_prod_countable_left
        (f := fun z : Seed × Agent n => next z.2 z.1) nextM).comp (measurable_id.prodMk hm)
      have eq : (fun seed => trialCosts key trialIndex seed (fuel + 1) r d t) =
          fun seed => next (pivot seed) seed := by
        funext seed
        simp only [trialCosts, dite_eq_left nonempty, next, pivot]
      rw [eq]
      exact main
    · simpa only [trialCosts, dite_eq_right nonempty] using
        (measurable_const : Measurable (fun _ : Seed => ((0, none) : ℕ × Option (Agent n))))

private theorem trialCosts_shift {n : ℕ} {κ : Type} [LinearOrder κ] (key : Agent n → κ)
    (trialIndex : ℕ → ℕ) (seed : Seed) (fuel : ℕ) (r : Finset (Agent n)) (d t off : ℕ) :
    trialCosts key trialIndex seed fuel r d (off + t) =
      trialCosts key id (fun u => seed (trialIndex (off + u))) fuel r d t := by
  classical
  induction fuel generalizing r d t with
  | zero => rfl
  | succ fuel ih =>
    by_cases nonempty : r.Nonempty
    · simp only [trialCosts, dite_eq_left nonempty, id_eq]
      split_ifs <;> simp only [Nat.add_assoc, ih]
    · simp only [trialCosts, dite_eq_right nonempty]

private instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

private theorem sortByKey {n : ℕ} {κ : Type} [LinearOrder κ] (key : Agent n → κ)
    (injective : Function.Injective key) (r : Finset (Agent n)) :
    ∃ ordered : Fin r.card ≃ r, ∀ pivot : Fin r.card,
      (r.filter fun i => key i < key (ordered pivot)).card = pivot.val := by
  classical
  let place (i : r) : r.image key := ⟨key i, Finset.mem_image_of_mem key i.property⟩
  have placeInj : Function.Injective place := by
    intro a b h
    exact Subtype.ext (injective (congrArg Subtype.val h))
  have placeSurj : Function.Surjective place := by
    intro b
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp b.property
    exact ⟨⟨i,hi⟩, Subtype.ext eq⟩
  let placed := Equiv.ofBijective place ⟨placeInj, placeSurj⟩
  let e := (r.image key).orderIsoOfFin (Finset.card_image_of_injective r injective)
  let ordered := e.toEquiv.trans placed.symm
  refine ⟨ordered, ?_⟩
  intro pivot
  have eqKey (i : Fin r.card) : key (ordered i) = (e i).val := by
    exact congrArg Subtype.val (placed.apply_symm_apply (e i))
  let emb : Fin r.card ↪ Agent n := ⟨fun i => ordered i, Subtype.val_injective.comp ordered.injective⟩
  have filterEq : r.filter (fun i => key i < key (ordered pivot)) = (Finset.Iio pivot).map emb := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha, hp⟩ := Finset.mem_filter.mp ha
      let i := ordered.symm ⟨a, ha⟩
      have hval : (ordered i).val = a := congrArg Subtype.val (ordered.apply_symm_apply ⟨a,ha⟩)
      apply Finset.mem_map.mpr
      refine ⟨i, Finset.mem_Iio.mpr ?_, hval⟩
      rw [← hval, eqKey, eqKey] at hp
      exact e.lt_iff_lt.mp hp
    · intro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      refine Finset.mem_filter.mpr ⟨(ordered i).property, ?_⟩
      change key (ordered i) < key (ordered pivot)
      rw [eqKey, eqKey]
      exact e.strictMono (Finset.mem_Iio.mp hi)
  rw [filterEq, Finset.card_map, Fin.card_Iio]

private theorem remainingAbove_card {n : ℕ} {κ : Type} [LinearOrder κ] (key : Agent n → κ)
    {r : Finset (Agent n)} {p : Agent n} (hp : p ∈ r) :
    ((r.erase p) \ (r.filter fun i => key i < key p)).card =
      r.card - ((r.filter fun i => key i < key p).card + 1) := by
  have below : r.filter (fun i => key i < key p) ⊆ r.erase p := by
    intro i hi
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun e => lt_irrefl _ (e ▸ hl), hr⟩
  rw [Finset.card_sdiff_of_subset below, Finset.card_erase_of_mem hp]
  omega

private theorem lintegral_draw_then {n : ℕ} (r : Finset (Agent n)) (hne : r.Nonempty)
    (loss : Agent n → Seed → ℝ≥0∞) (hm : ∀ p, Measurable (loss p)) :
    (∫⁻ seed, loss (UniformChoice.draw r hne (seed 0)) (Replay.seedTail 1 seed) ∂seedLaw) =
      (∑ p ∈ r, ∫⁻ seed, loss p seed ∂seedLaw) / (r.card : ℝ≥0∞) := by
  classical
  let draw (seed : Seed) := UniformChoice.draw r hne (seed 0)
  let event (p : Agent n) : Set Seed := draw ⁻¹' {p}
  have drawM : Measurable draw :=
    (UniformChoice.measurable_draw r hne).comp (measurable_pi_apply 0)
  have eventM (p : Agent n) : MeasurableSet (event p) := drawM (measurableSet_singleton p)
  have drawLaw : seedLaw.map draw = Measure.uniformOfFinset r := by
    show seedLaw.map (UniformChoice.draw r hne ∘ fun seed => seed 0) = _
    rw [← Measure.map_map (UniformChoice.measurable_draw r hne) (measurable_pi_apply 0)]
    have marginal : seedLaw.map (fun seed => seed 0) = volume :=
      Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure Point)) 0
    rw [marginal, UniformChoice.draw_law]
  have piece (p : Agent n) (hp : p ∈ r) : seedLaw (event p) = (r.card : ℝ≥0∞)⁻¹ := by
    rw [show event p = draw ⁻¹' {p} from rfl, ← Measure.map_apply drawM (measurableSet_singleton p),
      drawLaw, Measure.uniformOfFinset_apply_singleton, if_pos hp]
  have tailM : Measurable (Replay.seedTail 1) :=
    Measurable.of_eval fun i => measurable_pi_apply (1 + i)
  have tailLaw (p : Agent n) : (seedLaw.restrict (event p)).map (Replay.seedTail 1) =
      seedLaw (event p) • seedLaw := by
    let A : Set (Fin 1 → Point) := (fun q => UniformChoice.draw r hne (q 0)) ⁻¹' {p}
    have mA : MeasurableSet A :=
      ((UniformChoice.measurable_draw r hne).comp (measurable_pi_apply 0)) (measurableSet_singleton p)
    have eq : event p = Replay.seedPrefix 1 ⁻¹' A := rfl
    rw [eq]
    exact Replay.seedTail_restrict_prefix mA
  have pointwise : (fun seed => loss (draw seed) (Replay.seedTail 1 seed)) =
      fun seed => ∑ p ∈ r, (event p).indicator (fun x => loss p (Replay.seedTail 1 x)) seed := by
    funext seed
    rw [Finset.sum_eq_single_of_mem (draw seed) (UniformChoice.draw_mem r hne _) (fun p _ ne => ?_)]
    · rw [Set.indicator_of_mem (show seed ∈ event (draw seed) from rfl)]
    · exact Set.indicator_of_notMem (show seed ∉ event p from fun h => ne h.symm) _
  change (∫⁻ seed, loss (draw seed) (Replay.seedTail 1 seed) ∂seedLaw) = _
  rw [pointwise]
  rw [lintegral_finsetSum r (f := fun p => (event p).indicator (fun x => loss p (Replay.seedTail 1 x)))
    (fun p _ => ((hm p).comp tailM).indicator (eventM p))]
  calc
    _ = ∑ p ∈ r, (r.card : ℝ≥0∞)⁻¹ * (∫⁻ seed, loss p seed ∂seedLaw) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [lintegral_indicator (eventM p), ← lintegral_map (hm p) tailM, tailLaw p, lintegral_smul_measure,
        piece p hp, smul_eq_mul]
    _ = _ := by rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

local instance {n : ℕ} : MeasurableSpace (Option (Agent n)) := ⊤

local instance {n : ℕ} : MeasurableSingletonClass (Option (Agent n)) where
  measurableSet_singleton := fun _ => trivial

private theorem cappedScanExpectation_nonneg (fuel m d : ℕ) :
    0 ≤ cappedScanExpectation fuel m d := by
  induction fuel generalizing m d with
  | zero => simp [cappedScanExpectation]
  | succ fuel ih =>
    rw [cappedScanExpectation]
    exact add_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun i _ => ih _ _) (by positivity))

private theorem cappedFailureProbability_nonneg (fuel m d : ℕ) :
    0 ≤ cappedFailureProbability fuel m d := by
  induction fuel generalizing m d with
  | zero => simp [cappedFailureProbability]; split <;> norm_num
  | succ fuel ih =>
    rw [cappedFailureProbability]
    exact div_nonneg (Finset.sum_nonneg fun i _ => ih _ _) (by positivity)

private theorem cappedScanExpectation_zero (fuel : ℕ) : cappedScanExpectation fuel 0 0 = 0 := by
  cases fuel <;> simp [cappedScanExpectation]

private theorem cappedFailureProbability_zero (fuel : ℕ) : cappedFailureProbability fuel 0 0 = 0 := by
  cases fuel <;> simp [cappedFailureProbability]

private theorem finite_mean_ofReal {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ)
    (nonneg : ∀ i, 0 ≤ f i) :
    (∑ i, ENNReal.ofReal (f i)) / m = ENNReal.ofReal ((∑ i, f i) / m) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hm : (0 : ℝ) < m),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => nonneg i), ENNReal.ofReal_natCast]

private theorem trialCosts_id_expectation {n : ℕ} {κ : Type} [LinearOrder κ]
    (key : Agent n → κ) (injective : Function.Injective key)
    (fuel : ℕ) (r : Finset (Agent n)) (d : ℕ) (hd : 1 ≤ d ∧ d ≤ r.card) :
    (∫⁻ seed, ((trialCosts key id seed fuel r d 0).1 : ℝ≥0∞) ∂seedLaw) ≤
       ENNReal.ofReal (cappedScanExpectation fuel r.card d) ∧
    (∫⁻ seed, if (trialCosts key id seed fuel r d 0).2.isNone then 1 else 0 ∂seedLaw) ≤
       ENNReal.ofReal (cappedFailureProbability fuel r.card d) := by
  classical
  induction fuel generalizing r d with
  | zero =>
    have nonempty : r.card ≠ 0 := by omega
    simp [trialCosts, cappedScanExpectation, cappedFailureProbability, nonempty]
  | succ fuel ih =>
    have positive : 0 < r.card := by omega
    have nonempty := Finset.card_pos.mp positive
    let below (p : Agent n) := r.filter fun i => key i < key p
    let rank (p : Agent n) := (below p).card + 1
    let next (p : Agent n) (seed : Seed) :=
      if rank p < d then trialCosts key id seed fuel (r.erase p \ below p) (d-rank p) 0
      else if d < rank p then trialCosts key id seed fuel (below p) d 0
      else (0, some p)
    let scan (p : Agent n) (seed : Seed) : ℝ≥0∞ := (next p seed).1
    let fail (p : Agent n) (seed : Seed) : ℝ≥0∞ := if (next p seed).2.isNone then 1 else 0
    have nextMeas (p : Agent n) : Measurable (next p) := by
      unfold next
      split_ifs
      · exact trialCosts_measurable key id fuel _ _ _
      · exact trialCosts_measurable key id fuel _ _ _
      · exact measurable_const
    have scanMeas (p : Agent n) : Measurable (scan p) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (nextMeas p).fst
    have failMeas (p : Agent n) : Measurable (fail p) :=
      (measurable_of_countable (fun value : Option (Agent n) => (if value.isNone then 1 else 0 : ℝ≥0∞))).comp
        (nextMeas p).snd
    have same (seed : Seed) :
        let pivot := UniformChoice.draw r nonempty (seed 0)
        trialCosts key id seed (fuel+1) r d 0 =
          (r.card + (next pivot (Replay.seedTail 1 seed)).1,
             (next pivot (Replay.seedTail 1 seed)).2) := by
      dsimp only
      simp only [trialCosts, dite_eq_left nonempty, id_eq, next, rank, below]
      have shift (s : Finset (Agent n)) (a : ℕ) :
          trialCosts key id seed fuel s a 1 =
            trialCosts key id (Replay.seedTail 1 seed) fuel s a 0 := by
        change _ = trialCosts key id (fun u => seed (1+u)) fuel s a 0
        simpa using trialCosts_shift key id seed fuel s a 0 1
      split_ifs <;> simp [shift]
    obtain ⟨ordered, rankEq⟩ := sortByKey key injective r
    have belowCount (i : Fin r.card) : (below (ordered i)).card = i.val := rankEq i
    have aboveCount (i : Fin r.card) :
        (r.erase (ordered i) \ below (ordered i)).card = r.card - (i.val + 1) := by
      rw [remainingAbove_card key (ordered i).property, belowCount]
    have nextBound (i : Fin r.card) :
        (∫⁻ seed, scan (ordered i) seed ∂seedLaw) ≤ ENNReal.ofReal
          (cappedScanExpectation fuel
            (survivingCandidates r.card d (i.val+1)) (survivingTarget d (i.val+1))) ∧
        (∫⁻ seed, fail (ordered i) seed ∂seedLaw) ≤ ENNReal.ofReal
          (cappedFailureProbability fuel
            (survivingCandidates r.card d (i.val+1)) (survivingTarget d (i.val+1))) := by
      have pivot : rank (ordered i) = i.val + 1 := by simp [rank, belowCount]
      by_cases goRight : i.val + 1 < d
      · have targetFit : 1 ≤ d - (i.val + 1) ∧
            d - (i.val + 1) ≤ (r.erase (ordered i) \ below (ordered i)).card := by
          rw [aboveCount]; omega
        have bound := ih _ _ targetFit
        simpa only [scan, fail, next, pivot, ite_eq_left goRight, survivingCandidates,
          survivingTarget, aboveCount] using bound
      · by_cases goLeft : d < i.val + 1
        · have targetFit : 1 ≤ d ∧ d ≤ (below (ordered i)).card := by rw [belowCount]; omega
          have bound := ih _ _ targetFit
          simpa only [scan, fail, next, pivot, ite_eq_right goRight, ite_eq_left goLeft,
            survivingCandidates, survivingTarget, belowCount, Nat.add_sub_cancel] using bound
        · simp [scan, fail, next, pivot, goRight, goLeft, survivingCandidates, survivingTarget,
            cappedScanExpectation_zero, cappedFailureProbability_zero]
    have reindex (v : Agent n → ℝ≥0∞) : (∑ p ∈ r, v p) = ∑ i : Fin r.card, v (ordered i) := by
      rw [← Finset.sum_attach]
      exact (Equiv.sum_comp ordered (fun p : ↥r => v p)).symm
    constructor
    · have eq : (fun seed => ((trialCosts key id seed (fuel+1) r d 0).1 : ℝ≥0∞)) =
          fun seed => (r.card : ℝ≥0∞) + scan (UniformChoice.draw r nonempty (seed 0))
            (Replay.seedTail 1 seed) := by
        funext seed
        rw [same]
        simp [scan]
      rw [eq, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_draw_then r nonempty scan scanMeas, reindex, cappedScanExpectation]
      calc
        _ ≤ (r.card : ℝ≥0∞) + (∑ i : Fin r.card, ENNReal.ofReal
            (cappedScanExpectation fuel
              (survivingCandidates r.card d (i.val+1)) (survivingTarget d (i.val+1)))) / r.card :=
          add_le_add (le_refl _) (ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => (nextBound i).1) _)
        _ = _ := by
          rw [finite_mean_ofReal positive _ (fun _ => cappedScanExpectation_nonneg _ _ _),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by
              exact div_nonneg (Finset.sum_nonneg fun i _ => cappedScanExpectation_nonneg _ _ _) (by positivity))]
    · have eq : (fun seed => if (trialCosts key id seed (fuel+1) r d 0).2.isNone then (1 : ℝ≥0∞) else 0) =
          fun seed => fail (UniformChoice.draw r nonempty (seed 0)) (Replay.seedTail 1 seed) := by
        funext seed
        rw [same]
      rw [eq, lintegral_draw_then r nonempty fail failMeas, reindex, cappedFailureProbability]
      calc
        _ ≤ (∑ i : Fin r.card, ENNReal.ofReal
            (cappedFailureProbability fuel
              (survivingCandidates r.card d (i.val+1)) (survivingTarget d (i.val+1)))) / r.card :=
          ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => (nextBound i).2) _
        _ = _ := finite_mean_ofReal positive _ (fun _ => cappedFailureProbability_nonneg _ _ _)

theorem trialCosts_expectation {n : ℕ} {κ : Type} [LinearOrder κ] (key : Agent n → κ)
    (injective : Function.Injective key) (trialIndex : ℕ → ℕ) (fresh : Function.Injective trialIndex)
    (fuel : ℕ) (r : Finset (Agent n)) (d : ℕ) (hd : 1 ≤ d ∧ d ≤ r.card) :
    (∫⁻ seed, ((trialCosts key trialIndex seed fuel r d 0).1 : ℝ≥0∞) ∂seedLaw) ≤
       ENNReal.ofReal (cappedScanExpectation fuel r.card d) ∧
    (∫⁻ seed, if (trialCosts key trialIndex seed fuel r d 0).2.isNone then 1 else 0 ∂seedLaw) ≤
       ENNReal.ofReal (cappedFailureProbability fuel r.card d) := by
  let project (seed : Seed) : Seed := fun t => seed (trialIndex t)
  have projectM : Measurable project := Measurable.of_eval fun t => measurable_pi_apply (trialIndex t)
  have projectLaw : seedLaw.map project = seedLaw :=
    Measure.map_infinitePi_infinitePi_of_inj (f := trialIndex) fresh
  have equal (seed : Seed) : trialCosts key trialIndex seed fuel r d 0 =
      trialCosts key id (project seed) fuel r d 0 := by
    simpa [project] using trialCosts_shift key trialIndex seed fuel r d 0 0
  let scan (seed : Seed) : ℝ≥0∞ := (trialCosts key id seed fuel r d 0).1
  let fail (seed : Seed) : ℝ≥0∞ := if (trialCosts key id seed fuel r d 0).2.isNone then 1 else 0
  have scanM : Measurable scan :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
      (trialCosts_measurable key id fuel r d 0).fst
  have failM : Measurable fail :=
    (measurable_of_countable (fun value : Option (Agent n) => (if value.isNone then 1 else 0 : ℝ≥0∞))).comp
      (trialCosts_measurable key id fuel r d 0).snd
  simp_rw [equal]
  change (∫⁻ seed, scan (project seed) ∂seedLaw) ≤ _ ∧
    (∫⁻ seed, fail (project seed) ∂seedLaw) ≤ _
  rw [← lintegral_map scanM projectM, ← lintegral_map failM projectM, projectLaw]
  exact trialCosts_id_expectation key injective fuel r d hd

end RandomizedSelection

end FairDivision.Cake
