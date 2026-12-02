import BalancedFairDivision.Addendum.CommonLowerConstants
import BalancedFairDivision.Addendum.QueryTruncation
import BalancedFairDivision.Addendum.QueryRandomizedAveraging
import BalancedFairDivision.Addendum.CommonSparsePairs
import BalancedFairDivision.Addendum.CommonDenseProtocol
import BalancedFairDivision.Addendum.CommonLargeCoreProtocol
import BalancedFairDivision.Addendum.CommonCoreWallis

namespace FairDivision.BF.Addendum.CommonLowerAssembly

open MeasureTheory CommonCappedTranscript HeterogeneousCoverage QueryTruncation
open scoped ENNReal NNReal
open BalancedFairDivision.Addendum.CommonLowerConstants
open FairDivision

def capProgram {n m : ℕ} {Output : Type} (fallback : Output) :
    ℕ → ValueProgram n m Output → ValueProgram n m Output
  | _, .done output => .done output
  | 0, .ask _ _ _ => .done fallback
  | budget + 1, .ask agent items next =>
      .ask agent items (fun answer => capProgram fallback budget (next answer))

theorem capProgram_length {n m budget : ℕ} {Output : Type} (fallback : Output)
    (program : ValueProgram n m Output) (oracle : Valuation n m) :
    ((capProgram fallback budget program).run oracle).2.length ≤ budget := by
  induction budget generalizing program with
  | zero => cases program <;> simp [capProgram, ValueProgram.run]
  | succ budget ih =>
    cases program with
    | done output => simp [capProgram, ValueProgram.run]
    | ask agent items next =>
      simpa [capProgram, ValueProgram.run] using Nat.succ_le_succ (ih (next (oracle agent items)))

theorem capProgram_output {n m budget : ℕ} {Output : Type} (fallback : Output)
    (program : ValueProgram n m Output) (oracle : BooleanOracle n m) :
    ((capProgram fallback budget program).run (asReal oracle)).1 =
      replay fallback budget program (transcript oracle budget program) := by
  induction budget generalizing program with
  | zero => cases program <;> rfl
  | succ budget ih =>
    cases program with
    | done output => rfl
    | ask agent items next =>
      simpa only [capProgram, ValueProgram.run, replay, transcript, Fin.cons_zero,
        Fin.cons_succ, asReal] using ih (next (asReal oracle agent items))

private theorem capProgram_output_if {n m budget : ℕ} {Output : Type} (fallback : Output)
    (program : ValueProgram n m Output) (oracle : Valuation n m) :
    ((capProgram fallback budget program).run oracle).1 =
      if (program.run oracle).2.length ≤ budget then (program.run oracle).1 else fallback := by
  induction budget generalizing program with
  | zero => cases program <;> simp [capProgram, ValueProgram.run]
  | succ budget ih =>
    cases program with
    | done output => simp [capProgram, ValueProgram.run]
    | ask agent items next =>
      simpa only [capProgram, ValueProgram.run, List.length_cons, Nat.succ_le_succ_iff]
        using ih (next (oracle agent items))

/-- The deterministic hypothesis is a bound on the fraction of successful inputs
for every fixed seed of the capped program. -/
def DeterministicCapContract {Input Seed : Type*} (inputs : Finset Input)
    (cappedSuccess : Input → Set Seed) (bound : ℝ) : Prop := by
  classical
  exact ∀ seed, ((inputs.filter (fun input => seed ∈ cappedSuccess input)).card : ℝ) /
    inputs.card ≤ bound

theorem cap_bound_of_pointwise_success {Input Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] (inputs : Finset Input)
    (hne : inputs.Nonempty) (cappedSuccess : Input → Set Seed) {bound : ℝ}
    (hmeas : ∀ input ∈ inputs, MeasurableSet (cappedSuccess input))
    (hsuccess : ∀ input ∈ inputs, 7 / 12 ≤ μ (cappedSuccess input))
    (hcap : DeterministicCapContract inputs cappedSuccess bound) : 7 / 12 ≤ bound := by
  classical
  have hcard : (0 : ℝ) < inputs.card := by exact_mod_cast Finset.card_pos.mpr hne
  let capCount := ⌊bound * (inputs.card : ℝ)⌋₊
  have hcount (seed : Seed) :
      (inputs.filter (fun input => seed ∈ cappedSuccess input)).card ≤ capCount :=
    Nat.le_floor ((div_le_iff₀ hcard).mp (hcap seed))
  obtain ⟨seed⟩ := nonempty_of_isProbabilityMeasure μ
  have hnonneg : 0 ≤ bound * (inputs.card : ℝ) :=
    (Nat.cast_nonneg _).trans ((div_le_iff₀ hcard).mp (hcap seed))
  have haverage := QueryRandomizedAveraging.pointwise_success_mul_card_le
    μ inputs cappedSuccess (7 / 12) capCount hmeas hsuccess hcount
  have hreal := (ENNReal.toReal_le_toReal (a := (7 / 12 : ℝ≥0∞) * inputs.card)
    (b := (capCount : ℝ≥0∞))
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) (by simp)) (by simp)).mpr haverage
  have hscaled : (7 / 12 : ℝ) * inputs.card ≤ (capCount : ℝ) := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_div] using hreal
  exact le_of_mul_le_mul_right (hscaled.trans (Nat.floor_le hnonneg)) hcard

private theorem queryCap_lt (Q : ℝ≥0) : (queryCap Q : ℝ) < 12 * (Q : ℝ) + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- The three finite-family bounds, evaluated at the same deterministic cap. -/
inductive CommonLowerRegime (n m : ℕ)
  | core (hm : 2 * n ≤ m) (a q : ℝ) (ha : 2 ≤ a) (hq : 0 < q) (hqa : q ≤ a + 2)
  | sparse (hnm : n < m) (hm : m < 2 * n) (hsparse : 4 * (m - n) ≤ m)
  | dense (hnm : n < m) (hm : m < 2 * n) (hdense : m < 4 * (m - n))

noncomputable def CommonLowerRegime.capProbability {n m : ℕ} :
    CommonLowerRegime n m → ℕ → ℝ
  | .core _ a _ _ _ _, cap =>
      (2 : ℝ) ^ cap * Real.sqrt (2 * n * a) / (a + 1) ^ ((n : ℝ) / 2)
  | .sparse .., cap => ((cap : ℝ) + 2 * ((m - n : ℕ) : ℝ)) / m
  | .dense .., cap => (2 : ℝ) ^ cap * ((2 : ℝ) ^ (m - n) / (m.choose (m - n) : ℝ))

noncomputable def CommonLowerRegime.expectedLowerBound {n m : ℕ} : CommonLowerRegime n m → ℝ
  | .core _ _ q _ _ _ =>
      if 6 ≤ n then ((n : ℝ) * Real.logb 2 q / 24 - 1) / 12
      else ((n : ℝ) * Real.logb 2 q / 8 - 4) / 12
  | .sparse .. => ((m : ℝ) / 12 - 1) / 12
  | .dense .. => ((m : ℝ) / 8 - 5 / 2) / 12

theorem expectedLowerBound_lt_of_capProbability {n m : ℕ} (hn : 2 ≤ n)
    (regime : CommonLowerRegime n m) (Q : ℝ≥0)
    (hcap : 7 / 12 ≤ regime.capProbability (queryCap Q)) :
    regime.expectedLowerBound < (Q : ℝ) := by
  have hceil := queryCap_lt Q
  cases regime with
  | core hm a q ha hq hqa =>
      by_cases hlarge : 6 ≤ n
      · have hlower := uniform_lower_bound hlarge ha hq hqa (le_refl (7 / 12 : ℝ)) hcap
        simp only [CommonLowerRegime.expectedLowerBound, ite_eq_left hlarge]
        linarith
      · have hlower := small_n_lower_bound hn (Nat.lt_of_not_ge hlarge) ha hq hqa
          (le_refl (7 / 12 : ℝ)) hcap
        simp only [CommonLowerRegime.expectedLowerBound, ite_eq_right hlarge]
        linarith
  | sparse hnm hm hsparse =>
      have hlower := sparse_pair_lower_bound (show 0 < m by omega) hsparse
        (le_refl (7 / 12 : ℝ)) hcap
      change ((m : ℝ) / 12 - 1) / 12 < (Q : ℝ)
      linarith
  | dense hnm hm hdense =>
      have hlower := dense_pair_lower_bound (show 2 * (m - n) ≤ m by omega) hdense
        (le_refl (7 / 12 : ℝ)) hcap
      change ((m : ℝ) / 8 - 5 / 2) / 12 < (Q : ℝ)
      linarith

/-- Randomized common-valuation lower bound, conditional on the deterministic
cap contract for the chosen finite input family and correctness predicate. -/
theorem randomized_common_lower_bound {n m : ℕ} (hn : 2 ≤ n)
    (regime : CommonLowerRegime n m)
    {Input Seed : Type*} {Output : Type} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] (inputs : Finset Input)
    (hne : inputs.Nonempty) (oracle : Input → BooleanOracle n m)
    (program : Seed → ValueProgram n m Output) (fallback : Output)
    (correct : Input → Output → Prop) (Q : ℝ≥0)
    (hqueries : ∀ input ∈ inputs, AEMeasurable
      (fun seed => (((program seed).run (asReal (oracle input))).2.length : ℝ≥0∞)) μ)
    (hexpected : ∀ input ∈ inputs,
      (∫⁻ seed, (((program seed).run (asReal (oracle input))).2.length : ℝ≥0∞) ∂μ) ≤ Q)
    (hsuccess : ∀ input ∈ inputs,
      2 / 3 ≤ μ {seed | correct input ((program seed).run (asReal (oracle input))).1}) :
    let cappedSuccess : Input → Set Seed := fun input =>
      {seed | correct input (replay fallback (queryCap Q) (program seed)
        (transcript (oracle input) (queryCap Q) (program seed)))}
    (∀ input ∈ inputs, MeasurableSet (cappedSuccess input)) →
    DeterministicCapContract inputs cappedSuccess (regime.capProbability (queryCap Q)) →
    regime.expectedLowerBound < (Q : ℝ) := by
  intro cappedSuccess hmeas hcap
  apply expectedLowerBound_lt_of_capProbability hn regime Q
  refine cap_bound_of_pointwise_success μ inputs hne cappedSuccess hmeas ?_ hcap
  intro input hinput
  exact replay_success_after_truncation μ program fallback (oracle input) (correct input) Q
    (hqueries input hinput) (hexpected input hinput) (hsuccess input hinput)

private def Good {n m : ℕ} (oracle : Valuation n m) (output : Allocation n m) : Prop :=
  IsBalanced output ∧ IsEF11 oracle output

/-- Pointwise guarantees of the original program, with a uniform expected-cost bound. -/
structure CommonProgramGuarantee {n m : ℕ} {Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) (program : Seed → ValueProgram n m (Allocation n m)) (Q : ℝ≥0) : Prop where
  queries : ∀ v : Finset (Fin m) → ℝ, v ∅ = 0 → Monotone v →
    Measurable (fun seed => ((program seed).run (fun _ => v)).2.length)
  expected : ∀ v : Finset (Fin m) → ℝ, v ∅ = 0 → Monotone v →
    (∫⁻ seed, (((program seed).run (fun _ => v)).2.length : ℝ≥0∞) ∂μ) ≤ Q
  measSuccess : ∀ v : Finset (Fin m) → ℝ, v ∅ = 0 → Monotone v →
    MeasurableSet {seed | Good (fun _ => v) ((program seed).run (fun _ => v)).1}
  success : ∀ v : Finset (Fin m) → ℝ, v ∅ = 0 → Monotone v →
    2 / 3 ≤ μ {seed | Good (fun _ => v) ((program seed).run (fun _ => v)).1}

private theorem lower_of_family {n m : ℕ} (hn : 2 ≤ n) (regime : CommonLowerRegime n m)
    {Input Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]
    (program : Seed → ValueProgram n m (Allocation n m)) (Q : ℝ≥0)
    (guarantee : CommonProgramGuarantee μ program Q) (inputs : Finset Input) (hne : inputs.Nonempty)
    (v : Input → Finset (Fin m) → ℝ) (hzero : ∀ input ∈ inputs, v input ∅ = 0)
    (hmono : ∀ input ∈ inputs, Monotone (v input))
    (fallback : Allocation n m)
    (count : ∀ p : ValueProgram n m (Allocation n m),
      (∀ input ∈ inputs, (p.run (fun _ => v input)).2.length ≤ queryCap Q) →
      DeterministicCapContract inputs (fun input => {_seed : Unit |
        Good (fun _ => v input) (p.run (fun _ => v input)).1})
        (regime.capProbability (queryCap Q))) : regime.expectedLowerBound < (Q : ℝ) := by
  classical
  let capped := fun seed => capProgram fallback (queryCap Q) (program seed)
  let success := fun input => {seed | Good (fun _ => v input) ((capped seed).run (fun _ => v input)).1}
  have capped_output (input : Input) (seed : Seed) :
      ((capped seed).run (fun _ => v input)).1 =
        if ((program seed).run (fun _ => v input)).2.length ≤ queryCap Q then
          ((program seed).run (fun _ => v input)).1 else fallback := capProgram_output_if _ _ _
  apply expectedLowerBound_lt_of_capProbability hn regime Q
  refine cap_bound_of_pointwise_success μ inputs hne success ?_ ?_ ?_
  · intro input hin
    have hquery := guarantee.queries _ (hzero input hin) (hmono input hin)
    have within : MeasurableSet {seed | ((program seed).run (fun _ => v input)).2.length ≤ queryCap Q} :=
      measurableSet_le hquery measurable_const
    have original := guarantee.measSuccess _ (hzero input hin) (hmono input hin)
    by_cases hf : Good (fun _ => v input) fallback
    · convert ((within.inter original).union within.compl) using 1
      ext seed
      simp only [success, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        capped_output]
      split_ifs <;> simp_all
    · convert within.inter original using 1
      ext seed
      simp only [success, Set.mem_ofPred_eq, Set.mem_inter_iff, capped_output]
      split_ifs <;> simp_all
  · intro input hin
    have hquery := guarantee.queries _ (hzero input hin) (hmono input hin)
    refine success_after_truncation μ (fun seed => ((program seed).run (fun _ => v input)).2.length)
      Q _ _ (((MeasurableEmbedding.natCast (α := ℝ≥0∞)).measurable.comp hquery).aemeasurable)
      (guarantee.expected _ (hzero input hin) (hmono input hin))
      (guarantee.success _ (hzero input hin) (hmono input hin)) ?_
    intro seed hs hwithin
    simpa only [success, Set.mem_ofPred_eq, capped_output, ite_eq_left hwithin] using hs
  · intro seed
    exact count (capped seed) (fun _ _ => capProgram_length _ _ _) ()

private theorem hiddenThreshold_monotone {m : ℕ} (hidden : Finset (Fin m)) (threshold : ℕ) :
    Monotone (hiddenThresholdValue hidden threshold) := by
  intro small large hsub
  have hcard : (small ∩ hidden).card ≤ (large ∩ hidden).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  by_cases hlarge : threshold ≤ (large ∩ hidden).card
  · by_cases hsmall : threshold ≤ (small ∩ hidden).card <;>
      norm_num [hiddenThresholdValue, hlarge, hsmall]
  · have hsmall : ¬ threshold ≤ (small ∩ hidden).card := fun h => hlarge (h.trans hcard)
    simp [hiddenThresholdValue, hlarge, hsmall]

section ConcreteFamilies

variable {n m : ℕ} {Seed : Type*} [MeasurableSpace Seed]
variable (μ : Measure Seed) [IsProbabilityMeasure μ] {Q : ℝ≥0}
variable {program : Seed → ValueProgram n m (Allocation n m)}

private theorem sparse_lower (hn : 2 ≤ n) (hnm : n < m) (hm : m < 2 * n)
    (hsparse : 4 * (m - n) ≤ m) (guarantee : CommonProgramGuarantee μ program Q) :
    ((m : ℝ) / 12 - 1) / 12 < (Q : ℝ) := by
  classical
  let agent : Fin n := ⟨0, by omega⟩
  refine lower_of_family hn (.sparse hnm hm hsparse) μ program Q guarantee
    (Finset.univ : Finset (Fin m)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun special => CommonSparsePairs.specialOracle special agent)
    (fun special _ => (CommonSparsePairs.specialOracle_normalizedMonotone special agent).1)
    (fun special _ => (CommonSparsePairs.specialOracle_normalizedMonotone special agent).2)
    (fun _ => agent) ?_
  intro p hp seed
  have hcount := CommonSparsePairs.card_capped_successes_le hnm hm p
    (fun special => hp special (Finset.mem_univ _))
  have hcountReal : (((Finset.univ : Finset (Fin m)).filter fun special =>
      IsBalanced (p.run (CommonSparsePairs.specialOracle special)).1 ∧
        IsEF11 (CommonSparsePairs.specialOracle special)
          (p.run (CommonSparsePairs.specialOracle special)).1).card : ℝ) ≤
      (queryCap Q : ℝ) + 2 * ((m - n : ℕ) : ℝ) := by exact_mod_cast hcount
  simp only [CommonLowerRegime.capProbability, Finset.card_univ, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hcountReal
  intro special hspecial
  have hgood := (Finset.mem_filter.mp hspecial).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩

private theorem dense_lower {b : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (hbn : b < n)
    (hdense : n + b < 4 * b) {p : Seed → ValueProgram n (n + b) (Allocation n (n + b))}
    (guarantee : CommonProgramGuarantee μ p Q) :
    (((n + b : ℕ) : ℝ) / 8 - 5 / 2) / 12 < (Q : ℝ) := by
  classical
  let agent : Fin n := ⟨0, by omega⟩
  let regime : CommonLowerRegime n (n + b) := .dense (by omega) (by omega) (by simpa using hdense)
  have hne : (densePairInputs n b).Nonempty := by
    rw [← Finset.card_pos, densePairInputs_card]
    exact Nat.choose_pos (by omega)
  refine lower_of_family hn regime μ p Q guarantee (densePairInputs n b) hne densePairValue
    (by intro _ _; simp [densePairValue, hiddenThresholdValue])
    (fun hidden _ => hiddenThreshold_monotone hidden 1) (fun _ => agent) ?_
  intro capped hcapped seed
  have hcount := card_densePairProgramSuccesses_le hb hbn capped hcapped
  have hcountReal : ((densePairProgramSuccesses capped).card : ℝ) ≤
      (2 : ℝ) ^ queryCap Q * (2 : ℝ) ^ b := by exact_mod_cast hcount
  simp only [regime, CommonLowerRegime.capProbability, densePairInputs_card, Nat.add_sub_cancel_left,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hcountReal
  intro hidden hhidden
  obtain ⟨hin, hgood⟩ := Finset.mem_filter.mp hhidden
  unfold densePairProgramSuccesses
  exact Finset.mem_filter.mpr ⟨hin, hgood⟩

private theorem core_lower (hn : 2 ≤ n) (hm : 2 * n ≤ m) {half : ℕ} (hhalf : 0 < half)
    (hfit : n * (2 * half) ≤ m) (hq : (0 : ℝ) < upperSize n m)
    (hqa : (upperSize n m : ℝ) ≤ 2 * (half : ℝ) + 2)
    (guarantee : CommonProgramGuarantee μ program Q) :
    (CommonLowerRegime.core hm (2 * (half : ℝ)) (upperSize n m)
      (by exact_mod_cast (show 2 ≤ 2 * half by omega)) hq hqa).expectedLowerBound < (Q : ℝ) := by
  classical
  let agent : Fin n := ⟨0, by omega⟩
  let regime := CommonLowerRegime.core hm (2 * (half : ℝ)) (upperSize n m)
      (by exact_mod_cast (show 2 ≤ 2 * half by omega)) hq hqa
  obtain ⟨core, _, hcore⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin m))) (by simpa using hfit)
  have hinputs : (core.powersetCard (n * half)).card = (2 * (n * half)).choose (n * half) := by
    rw [Finset.card_powersetCard, hcore, show n * (2 * half) = 2 * (n * half) by ring]
  have hne : (core.powersetCard (n * half)).Nonempty := by
    rw [← Finset.card_pos, hinputs]
    exact Nat.choose_pos (by omega)
  refine lower_of_family hn regime μ program Q guarantee (core.powersetCard (n * half)) hne
    (fun hidden => hiddenThresholdValue hidden half)
    (by intro _ _; simp [hiddenThresholdValue, Nat.ne_of_gt hhalf])
    (fun hidden _ => hiddenThreshold_monotone hidden half) (fun _ => agent) ?_
  intro capped hcapped seed
  have hdiv : (2 * half) / 2 = half := by omega
  have hcount := card_largeCoreProgramSuccesses_le (budget := queryCap Q) core hcore capped
    (by simpa only [hdiv] using hcapped)
  have hratio := BalancedFairDivision.Addendum.CommonCoreWallis.uniform_choose_ratio_le
    n half (by omega) hhalf
  change ((_ : ℕ) : ℝ) / ((core.powersetCard (n * half)).card : ℝ) ≤ _
  rw [hinputs]
  calc
    _ ≤ ((largeCoreProgramSuccesses core (2 * half) capped).card : ℝ) /
        ((2 * (n * half)).choose (n * half) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro hidden hhidden
      obtain ⟨hin, hgood⟩ := Finset.mem_filter.mp hhidden
      unfold largeCoreProgramSuccesses
      apply Finset.mem_filter.mpr
      have hgood' : Good (fun _ => hiddenThresholdValue hidden half)
          (capped.run (fun _ => hiddenThresholdValue hidden half)).1 := hgood
      simpa only [hdiv, Good] using And.intro hin hgood'
    _ ≤ ((2 ^ queryCap Q * (2 * half).choose half ^ n : ℕ) : ℝ) /
        ((2 * (n * half)).choose (n * half) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by simpa only [hdiv] using hcount))
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (2 : ℝ) ^ queryCap Q by positivity)
      simpa only [regime, CommonLowerRegime.capProbability, mul_div_assoc,
        show (2 : ℝ) * n * (2 * (half : ℝ)) = 4 * n * half by ring] using h

end ConcreteFamilies

/-- Explicit all-regime form of the manuscript's common-valuation query lower bound.
`Q` is any uniform upper bound on the expected query count over normalized monotone
common valuations. Success is required on every such input. -/
theorem commonlower {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]
    (program : Seed → ValueProgram n m (Allocation n m)) (Q : ℝ≥0)
    (guarantee : CommonProgramGuarantee μ program Q) :
    (n : ℝ) * Real.logb 2 (upperSize n m : ℝ) / 288 - 1 / 3 < (Q : ℝ) := by
  have hnpos : 0 < n := by omega
  have hfloor : 1 ≤ m / n := (Nat.le_div_iff_mul_le hnpos).2 (by simpa using hnm.le)
  have hqOne : 1 ≤ upperSize n m := hfloor.trans (Nat.le_add_right _ _)
  have hq : (0 : ℝ) < upperSize n m := by exact_mod_cast (show 0 < upperSize n m by omega)
  have hlog : 0 ≤ Real.logb 2 (upperSize n m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hqOne)
  have hscale : 0 ≤ (n : ℝ) * Real.logb 2 (upperSize n m : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) hlog
  by_cases hm : 2 * n ≤ m
  · let half := m / (2 * n)
    have hden : 0 < 2 * n := by omega
    have hhalf : 0 < half := (Nat.le_div_iff_mul_le hden).2 (by simpa using hm)
    have hfit : n * (2 * half) ≤ m := by
      rw [show n * (2 * half) = (2 * n) * half by ring]
      exact Nat.mul_div_le m (2 * n)
    have hroom : m < (2 * half + 2) * n := by
      calc
        m = (2 * n) * half + m % (2 * n) := by
          simpa only [half, Nat.add_comm] using (Nat.mod_add_div m (2 * n)).symm
        _ < (2 * n) * half + 2 * n := Nat.add_lt_add_left (Nat.mod_lt _ hden) _
        _ = _ := by ring
    have hsmall := (Nat.div_lt_iff_lt_mul hnpos).2 hroom
    have hqa : (upperSize n m : ℝ) ≤ 2 * (half : ℝ) + 2 := by
      have h : upperSize n m ≤ 2 * half + 2 := by unfold upperSize; split <;> omega
      exact_mod_cast h
    have hlower := core_lower μ hn hm hhalf hfit hq hqa guarantee
    by_cases hlarge : 6 ≤ n
    · simp only [CommonLowerRegime.expectedLowerBound, ite_eq_left hlarge] at hlower
      linarith only [hlower]
    · simp only [CommonLowerRegime.expectedLowerBound, ite_eq_right hlarge] at hlower
      linarith only [hlower, hscale]
  · have hlt : m < 2 * n := by omega
    have hdiv : m / n = 1 := by
      have := (Nat.div_lt_iff_lt_mul hnpos).2 (show m < 2 * n from hlt)
      omega
    have hmod : m % n ≠ 0 := by
      have h := Nat.mod_add_div m n
      simp only [hdiv, mul_one] at h
      omega
    have hqTwo : upperSize n m = 2 := by simp [upperSize, hdiv, hmod]
    have hlogTwo : Real.logb 2 (upperSize n m : ℝ) = 1 := by
      rw [hqTwo]
      exact Real.logb_self_eq_one (by norm_num)
    rw [hlogTwo, mul_one]
    have hcast : (n : ℝ) ≤ m := by exact_mod_cast hnm.le
    have hmNonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hsparse : 4 * (m - n) ≤ m
    · have h := sparse_lower μ hn hnm hlt hsparse guarantee
      linarith only [h, hcast, hmNonneg]
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
      have h := dense_lower μ hn (show 0 < b by omega) (show b < n by omega)
        (show n + b < 4 * b by omega) guarantee
      linarith only [h, hcast, hmNonneg]


end FairDivision.BF.Addendum.CommonLowerAssembly
