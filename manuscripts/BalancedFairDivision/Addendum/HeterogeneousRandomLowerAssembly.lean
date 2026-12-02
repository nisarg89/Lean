import BalancedFairDivision.Addendum.HeterogeneousRandomExposure
import BalancedFairDivision.Addendum.HeterogeneousCollisionLower
import BalancedFairDivision.Addendum.HeterogeneousCollisionProbability
import BalancedFairDivision.Addendum.HeterogeneousCoverageLower
import BalancedFairDivision.Addendum.CommonLowerAssembly
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace FairDivision.BF.Addendum.HeterogeneousRandomLowerAssembly

open HeterogeneousRandomTranscript HeterogeneousRandomExposure
open FairDivision.Addendum.HeterogeneousCollisionProbability (average collision)

theorem conditional_success_le {Agent : Type*} (light : Finset Agent)
    (n : ℕ) (miss : Agent → ℝ) (success : ℝ)
    (hsize : n ≤ 2 * light.card)
    (hnonneg : ∀ agent ∈ light, 0 ≤ miss agent)
    (hmiss : ∀ agent ∈ light, miss agent ≤ 1 - 5 / (2 * ((n : ℝ) + 5)))
    (hsuccess : success ≤ ∏ agent ∈ light, miss agent) :
    success ≤ Real.exp (-5 * (n : ℝ) / (4 * ((n : ℝ) + 5))) := by
  let rate : ℝ := 5 / (2 * ((n : ℝ) + 5))
  have hrate : 0 ≤ rate := by dsimp [rate]; positivity
  have hsize' : (n : ℝ) ≤ 2 * (light.card : ℝ) := by exact_mod_cast hsize
  calc
    success ≤ ∏ agent ∈ light, miss agent := hsuccess
    _ ≤ ∏ _agent ∈ light, Real.exp (-rate) := by
      apply Finset.prod_le_prod₀ hnonneg
      intro agent ha
      exact (hmiss agent ha).trans (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-rate))
    _ = Real.exp (-rate * (light.card : ℝ)) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hmul := mul_le_mul_of_nonneg_left (show (n : ℝ) / 2 ≤ light.card by linarith) hrate
      calc
        -rate * (light.card : ℝ) ≤ -(rate * ((n : ℝ) / 2)) := by linarith
        _ = _ := by
          dsimp [rate]
          have hdenom : (n : ℝ) + 5 ≠ 0 := by positivity
          field_simp
          ring)

private theorem law_mono {Sample : Type*} (samples : Finset Sample) {event other : Sample → Prop}
    (h : ∀ sample ∈ samples, event sample → other sample) :
    countingLaw samples event ≤ countingLaw samples other := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (by
    intro sample hs
    obtain ⟨hmem, hevent⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hmem, h sample hmem hevent⟩ :
      samples.filter event ⊆ samples.filter other)

private theorem law_add_compl {Sample : Type*} {samples : Finset Sample}
    (h : samples.Nonempty) (event : Sample → Prop) :
    countingLaw samples event + countingLaw samples (fun sample => ¬ event sample) = 1 := by
  classical
  rw [countingLaw, countingLaw, ← add_div, ← Nat.cast_add,
    Finset.card_filter_add_card_filter_not, div_self (by exact_mod_cast h.card_ne_zero)]

theorem exp_bound_le_half {n : ℕ} (hn : 32 ≤ n) :
    Real.exp (-5 * (n : ℝ) / (4 * ((n : ℝ) + 5))) ≤ 1 / 2 := by
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  refine (Real.exp_le_exp.mpr ?_).trans Real.exp_neg_one_lt_half.le
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

section Rows

variable {Item Index : Type*} [DecidableEq Item]

def rowFails (own : Finset Item) (others : Finset Index) (bundles : Index → Finset Item)
    (row : Finset Item) : Prop :=
  ¬ batchHit own row ∧ 0 < ∑ index ∈ others, collision row (bundles index)

theorem row_failure_ge (available own : Finset Item) (others : Finset Index)
    (bundles : Index → Finset Item) {n q : ℕ} (hn : 32 ≤ n) (hq : 2 ≤ q)
    (hcount : others.card = n - 1)
    (hcontained : ∀ index ∈ others, bundles index ⊆ available \ own)
    (hdisjoint : ∀ first ∈ others, ∀ second ∈ others, first ≠ second →
      Disjoint (bundles first) (bundles second))
    (htotal : ∑ index ∈ others, (bundles index).card = (available \ own).card)
    (hbounded : ∀ index ∈ others, (bundles index).card ≤ q)
    (hremaining : (q : ℝ) * (3 * (n : ℝ) / 4 - 1) ≤ (available \ own).card)
    (hmiss : (1 : ℝ) / 2 ≤ countingLaw (available.powersetCard 8) (fun row => ¬ batchHit own row)) :
    5 / (2 * ((n : ℝ) + 5)) ≤ countingLaw (available.powersetCard 8) (rowFails own others bundles) := by
  classical
  let population := available \ own
  let samples := population.powersetCard 8
  let count := fun row => ∑ index ∈ others, collision row (bundles index)
  have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpop : 8 ≤ population.card := by
    have hscale := mul_le_mul_of_nonneg_right hq' (show 0 ≤ 3 * (n : ℝ) / 4 - 1 by linarith)
    have : (8 : ℝ) ≤ population.card := by linarith only [hscale, hremaining, hn']
    exact_mod_cast this
  have hpos : (0 : ℝ) < samples.card := by
    exact_mod_cast (Finset.powersetCard_nonempty.mpr hpop).card_pos
  have hrestrict : @Finset.filter _ (fun row => ¬ batchHit own row)
      (fun row => Classical.propDecidable (¬ batchHit own row)) (available.powersetCard 8) = samples := by
    ext row
    simp only [Finset.mem_filter, samples, population, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hno⟩
      exact ⟨fun item hitem => Finset.mem_sdiff.mpr ⟨hsub hitem, fun hown => hno ⟨item, hown, hitem⟩⟩, hcard⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨fun item hitem => (Finset.mem_sdiff.mp (hsub hitem)).1, hcard⟩, ?_⟩
      rintro ⟨item, hown, hrow⟩
      exact (Finset.mem_sdiff.mp (hsub hrow)).2 hown
  have hfilter : @Finset.filter _ (rowFails own others bundles)
      (fun row => Classical.propDecidable (rowFails own others bundles row)) (available.powersetCard 8) =
      @Finset.filter _ (fun row => 0 < count row) (fun row => Classical.propDecidable (0 < count row))
        samples := by
    rw [← hrestrict]
    ext row
    simp only [Finset.mem_filter, rowFails, count]
    tauto
  have hmu : 5 / (n : ℝ) < average samples count := by
    simpa only [average, samples, population, count, collision, Finset.card_powersetCard] using
      FairDivision.Addendum.HeterogeneousCollisionLower.expected_collisions_gt_five_div
        population others bundles hcontained hn hq hcount htotal hbounded hremaining
  have hcollision := FairDivision.Addendum.HeterogeneousCollisionProbability.collision_probability_ge
    population others bundles hdisjoint
  change average samples count / (1 + average samples count) ≤
    average samples (fun row => if 0 < count row then 1 else 0) at hcollision
  have hindicator : average samples (fun row => if 0 < count row then 1 else 0) =
      countingLaw samples (fun row => 0 < count row) := mean_indicator _ _
  have hcond : 5 / ((n : ℝ) + 5) ≤ countingLaw samples (fun row => 0 < count row) := by
    rw [← hindicator]
    refine le_trans ?_ hcollision
    have hnpos : 0 < (n : ℝ) := by linarith
    have hmupos : 0 < average samples count := (by positivity : 0 < 5 / (n : ℝ)).trans hmu
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [(div_lt_iff₀ hnpos).mp hmu]
  have hmul : countingLaw samples (fun row => 0 < count row) *
      countingLaw (available.powersetCard 8) (fun row => ¬ batchHit own row) =
        countingLaw (available.powersetCard 8) (rowFails own others bundles) := by
    rw [countingLaw, countingLaw, countingLaw, hrestrict, hfilter]
    rw [div_mul_div_comm, mul_comm (samples.card : ℝ), mul_div_mul_right _ _ hpos.ne']
  calc
    _ = (5 / ((n : ℝ) + 5)) * (1 / 2) := by rw [mul_comm, div_mul_div_comm]; norm_num
    _ ≤ _ := mul_le_mul hcond hmiss (by norm_num) (hcond.trans' (by positivity))
    _ = _ := hmul

end Rows

theorem transcript_success_le {Agent Item : Type*} [Fintype Agent] [DecidableEq Agent]
    [DecidableEq Item] {items : Finset Item} {queried hits : Agent → Finset Item}
    (hfeasible : (transcriptFiber items queried hits).Nonempty) (light : Finset Agent)
    (n : ℕ) (hsize : n ≤ 2 * light.card) (failure : Agent → Finset Item → Prop)
    (success : (Agent → Finset Item) → Prop)
    (hcorrect : ∀ marked ∈ transcriptFiber items queried hits, success marked →
      ∀ agent ∈ light, ¬ failure agent (marked agent))
    (hfailure : ∀ agent ∈ light, 5 / (2 * ((n : ℝ) + 5)) ≤
      countingLaw (compatibleRows items (queried agent) (hits agent)) (failure agent)) :
    countingLaw (transcriptFiber items queried hits) success ≤
      Real.exp (-5 * (n : ℝ) / (4 * ((n : ℝ) + 5))) := by
  classical
  let rows := fun agent => compatibleRows items (queried agent) (hits agent)
  let miss := fun agent => countingLaw (rows agent) (fun row => ¬ failure agent row)
  have hrow (agent : Agent) : (rows agent).Nonempty := by
    obtain ⟨marked, hmarked⟩ := hfeasible
    exact ⟨marked agent, Fintype.mem_piFinset.mp hmarked agent⟩
  apply conditional_success_le light n miss _ hsize
  · intro agent _
    unfold miss countingLaw
    positivity
  · intro agent hagent
    have hcompl := law_add_compl (hrow agent) (failure agent)
    change countingLaw (rows agent) (failure agent) + miss agent = 1 at hcompl
    linarith only [hcompl, hfailure agent hagent]
  · calc
      _ ≤ countingLaw (transcriptFiber items queried hits)
          (fun marked => ∀ agent, agent ∈ light → ¬ failure agent (marked agent)) :=
        law_mono _ hcorrect
      _ = ∏ agent, countingLaw (rows agent) (fun row => agent ∈ light → ¬ failure agent row) :=
        countingLaw_transcript items queried hits (fun agent row => agent ∈ light → ¬ failure agent row)
      _ = ∏ agent, if agent ∈ light then miss agent else 1 := by
        apply Finset.prod_congr rfl
        intro agent _
        by_cases hagent : agent ∈ light
        · simp [hagent, miss]
        · simp [hagent, countingLaw, (hrow agent).card_ne_zero]
      _ = ∏ agent ∈ light, miss agent := by rw [← Finset.prod_filter]; simp

theorem success_bound_of_good_fibers {Sample State : Type*} [DecidableEq State]
    {samples : Finset Sample} (hne : samples.Nonempty) (history : Sample → State)
    (success bad : Sample → Prop) (hbad : countingLaw samples bad ≤ 1 / 24)
    (hgood : ∀ reference ∈ samples, ¬ bad reference →
      countingLaw (prefixFiber samples history (history reference)) success ≤ 1 / 2) :
    countingLaw samples success ≤ 13 / 24 := by
  classical
  let goodSuccess := fun sample => success sample ∧ ¬ bad sample
  let goodFilter := fun set : Finset Sample =>
    @Finset.filter _ goodSuccess (fun sample => Classical.propDecidable (goodSuccess sample)) set
  have hgoodSuccess : countingLaw samples goodSuccess ≤ 1 / 2 := by
    rw [← mean_indicator samples goodSuccess]
    apply mean_le_of_prefix hne history
    intro state _
    rw [mean_indicator]
    by_cases hw : ∃ reference ∈ prefixFiber samples history state, ¬ bad reference
    · obtain ⟨reference, href, hnotbad⟩ := hw
      obtain ⟨hin, heq⟩ := Finset.mem_filter.mp href
      rw [← heq]
      apply le_trans (law_mono _ (event := goodSuccess) (other := success) (fun _ _ h => h.1))
      exact hgood reference hin hnotbad
    · have hempty : goodFilter (prefixFiber samples history state) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro sample hmem
        simp only [goodFilter, Finset.mem_filter] at hmem
        obtain ⟨hsample, hsuccess⟩ := hmem
        exact hw ⟨sample, hsample, hsuccess.2⟩
      unfold countingLaw
      change ((goodFilter _).card : ℝ) / _ ≤ _
      simp only [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      norm_num
  have hsplit : countingLaw samples success ≤ countingLaw samples goodSuccess + countingLaw samples bad := by
    unfold countingLaw
    rw [← add_div, ← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsub : samples.filter success ⊆ goodFilter samples ∪ samples.filter bad := by
      intro sample hsample
      obtain ⟨hmem, hsuccess⟩ := Finset.mem_filter.mp hsample
      apply Finset.mem_union.mpr
      by_cases h : bad sample
      · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, h⟩)
      · left
        simp only [goodFilter, Finset.mem_filter]
        exact ⟨hmem, hsuccess, h⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith only [hsplit, hgoodSuccess, hbad]

structure BalancedBundles {Agent Item : Type*} [Fintype Agent] [DecidableEq Item]
    (items : Finset Item) (q : ℕ) (bundles : Agent → Finset Item) : Prop where
  cover : Finset.univ.biUnion bundles = items
  disjoint : Pairwise (fun first second => Disjoint (bundles first) (bundles second))
  size : ∀ agent, (bundles agent).card = q

theorem balanced_row_failure_ge {Item : Type*} [DecidableEq Item] {n q : ℕ}
    (hn : 32 ≤ n) (hq : 2 ≤ q) (items queried : Finset Item) (hitems : items.card = n * q)
    (hqueried : queried.card ≤ n / 4 * q) (bundles : Fin n → Finset Item)
    (hbalanced : BalancedBundles items q bundles) (agent : Fin n)
    (hmiss : (1 : ℝ) / 2 ≤ countingLaw ((items \ queried).powersetCard 8)
      (fun row => ¬ batchHit (bundles agent) row)) :
    5 / (2 * ((n : ℝ) + 5)) ≤ countingLaw ((items \ queried).powersetCard 8)
      (rowFails (bundles agent) (Finset.univ.erase agent) bundles) := by
  classical
  let available := items \ queried
  let population := available \ bundles agent
  let others := Finset.univ.erase agent
  let trim := fun other => population ∩ bundles other
  have hcover : others.biUnion trim = population := by
    ext item
    constructor
    · intro hitem
      obtain ⟨other, _, hmem⟩ := Finset.mem_biUnion.mp hitem
      exact (Finset.mem_inter.mp hmem).1
    · intro hitem
      have hitems' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hitem).1).1
      rw [← hbalanced.cover] at hitems'
      obtain ⟨other, _, hmem⟩ := Finset.mem_biUnion.mp hitems'
      have hne : other ≠ agent := fun heq => (Finset.mem_sdiff.mp hitem).2 (heq ▸ hmem)
      exact Finset.mem_biUnion.mpr ⟨other, by simp [others, hne], Finset.mem_inter.mpr ⟨hitem, hmem⟩⟩
  have hdisjoint : ∀ first ∈ others, ∀ second ∈ others, first ≠ second →
      Disjoint (trim first) (trim second) := by
    intro first _ second _ hne
    exact (hbalanced.disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have htotal : ∑ other ∈ others, (trim other).card = population.card := by
    rw [← hcover, Finset.card_biUnion]
    exact fun first hfirst second hsecond hne => hdisjoint first hfirst second hsecond hne
  have hlarge : (q : ℝ) * (3 * (n : ℝ) / 4 - 1) ≤ population.card := by
    have hrest : 3 * ((n : ℝ) * q) ≤ 4 * (available.card : ℝ) := by
      exact_mod_cast card_remaining_bound items queried hitems hqueried
    have hremove : (available.card : ℝ) ≤ (population.card : ℝ) + q := by
      exact_mod_cast (show available.card ≤ population.card + q by
        simpa [population, hbalanced.size agent] using
          (Finset.card_le_card_sdiff_add_card (s := available) (t := bundles agent)))
    linarith only [hrest, hremove]
  have hcount : others.card = n - 1 := by simp [others, Finset.card_erase_of_mem (Finset.mem_univ agent)]
  have hprob := row_failure_ge available (bundles agent) others trim hn hq hcount
    (fun _ _ => Finset.inter_subset_left) hdisjoint htotal
    (fun other _ => (Finset.card_le_card Finset.inter_subset_right).trans (hbalanced.size other).le)
    hlarge hmiss
  refine hprob.trans (law_mono _ ?_)
  intro row _ hfail
  refine ⟨hfail.1, hfail.2.trans_le (Finset.sum_le_sum ?_)⟩
  intro other _
  by_cases h : 2 ≤ (row ∩ trim other).card
  · have h' := h.trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_right))
    simpa only [collision, ite_eq_left h, ite_eq_left h'] using (le_rfl : (1 : ℝ) ≤ 1)
  · simp only [collision, ite_eq_right h]
    split <;> norm_num

section Schedule

variable {Agent Item : Type*} [DecidableEq Agent] [DecidableEq Item]

private def observations (choose : List (Finset Item) → Option (Agent × Finset Item)) :
    List (Finset Item) → Agent → List (Finset Item × Finset Item)
  | [], _ => []
  | answer :: previous, agent =>
      match choose previous with
      | none => observations choose previous agent
      | some (target, batch) =>
        if target = agent then (batch, answer) :: observations choose previous agent
        else observations choose previous agent

private def clean (seen : List (Finset Item × Finset Item)) : Prop :=
  ∀ record ∈ seen, record.2 = ∅

private def eligible (choose : List (Finset Item) → Option (Agent × Finset Item))
    (n : ℕ) (state : List (Finset Item)) (agent : Agent) : Prop :=
  (observations choose state agent).length ≤ n / 4 ∧ clean (observations choose state agent)

private theorem observations_spec (choose : List (Finset Item) → Option (Agent × Finset Item))
    (marked : Agent → Finset Item) {q : ℕ}
    (hbatch : ∀ state target batch, choose state = some (target, batch) → batch.card ≤ q)
    (steps : ℕ) (agent : Agent) :
    let seen := observations choose (answerHistory choose membershipAnswer marked steps) agent
    (seen.map Prod.fst).toFinset = membershipBatches choose marked steps agent ∧
      ∀ record ∈ seen, record.2 = marked agent ∩ record.1 ∧ record.1.card ≤ q := by
  induction steps with
  | zero => simp [observations, answerHistory, membershipBatches]
  | succ steps ih =>
      obtain ⟨hbatches, hrecord⟩ := ih
      simp only [answerHistory, observations]
      have hstep : membershipBatches choose marked (steps + 1) agent =
          (match choose (answerHistory choose membershipAnswer marked steps) with
           | none => ∅
           | some (target, batch) => if target = agent then {batch} else ∅) ∪
            membershipBatches choose marked steps agent := by
        simp only [membershipBatches, Finset.range_add_one, Finset.biUnion_insert]
        cases choose (answerHistory choose membershipAnswer marked steps) with
        | none => rfl
        | some query => cases query; rfl
      rw [hstep]
      cases hquery : choose (answerHistory choose membershipAnswer marked steps) with
      | none => simpa [hbatches] using hrecord
      | some query =>
          obtain ⟨target, batch⟩ := query
          by_cases htarget : target = agent
          · subst target
            have hsize := hbatch _ _ _ hquery
            simpa [membershipAnswer, hbatches, hsize, Finset.singleton_union] using hrecord
          · simpa [htarget, hbatches] using hrecord

private theorem eligible_unhit_light (choose : List (Finset Item) → Option (Agent × Finset Item))
    (marked : Agent → Finset Item) {n q : ℕ}
    (hbatch : ∀ state target batch, choose state = some (target, batch) → batch.card ≤ q)
    (steps : ℕ) (agent : Agent)
    (heligible : eligible choose n (answerHistory choose membershipAnswer marked steps) agent) :
    let queried := (membershipBatches choose marked steps agent).biUnion id
    marked agent ∩ queried = ∅ ∧ queried.card ≤ n / 4 * q := by
  let seen := observations choose (answerHistory choose membershipAnswer marked steps) agent
  obtain ⟨hbatches, hrecord⟩ := observations_spec choose marked hbatch steps agent
  have hrecordFor (batch : Finset Item) (hmem : batch ∈ membershipBatches choose marked steps agent) :
      ∃ record ∈ seen, record.1 = batch := by
    rw [← hbatches, List.mem_toFinset, List.mem_map] at hmem
    exact hmem
  refine ⟨?_, ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro item hitem
    obtain ⟨hmarked, hqueried⟩ := Finset.mem_inter.mp hitem
    obtain ⟨batch, hmem, hitem⟩ := Finset.mem_biUnion.mp hqueried
    obtain ⟨record, hseen, rfl⟩ := hrecordFor batch hmem
    have hhit : item ∈ marked agent ∩ record.1 := Finset.mem_inter.mpr ⟨hmarked, hitem⟩
    rw [← (hrecord record hseen).1, heligible.2 record hseen] at hhit
    exact Finset.notMem_empty _ hhit
  · have hcount : (membershipBatches choose marked steps agent).card ≤ n / 4 := by
      rw [← hbatches]
      exact (List.toFinset_card_le (seen.map Prod.fst)).trans
        (by simpa only [List.length_map] using heligible.1)
    apply (Finset.card_biUnion_le_card_mul _ id q ?_).trans (Nat.mul_le_mul_right _ hcount)
    intro batch hmem
    obtain ⟨record, hseen, rfl⟩ := hrecordFor batch hmem
    exact (hrecord record hseen).2

private theorem observation_lengths [Fintype Agent]
    (choose : List (Finset Item) → Option (Agent × Finset Item))
    (marked : Agent → Finset Item) (steps : ℕ) :
    (∑ agent, (observations choose (answerHistory choose membershipAnswer marked steps) agent).length) ≤ steps := by
  classical
  induction steps with
  | zero => simp [answerHistory, observations]
  | succ steps ih =>
      cases hquery : choose (answerHistory choose membershipAnswer marked steps) with
      | none =>
          simpa [answerHistory, observations, hquery] using ih.trans (Nat.le_succ _)
      | some query =>
          obtain ⟨target, batch⟩ := query
          have hlength (agent : Agent) :
              (observations choose (answerHistory choose membershipAnswer marked (steps + 1)) agent).length =
                (observations choose (answerHistory choose membershipAnswer marked steps) agent).length +
                  if target = agent then 1 else 0 := by
            by_cases htarget : target = agent <;> simp [answerHistory, observations, hquery, htarget]
          simp_rw [hlength]
          rw [Finset.sum_add_distrib]
          simpa [Finset.sum_ite_eq] using Nat.add_le_add_right ih 1

private theorem first_hit_of_observations (choose : List (Finset Item) → Option (Agent × Finset Item))
    (marked : Agent → Finset Item) (n steps : ℕ) (agent : Agent)
    (hlight : (observations choose (answerHistory choose membershipAnswer marked steps) agent).length ≤ n / 4)
    (hhit : ¬ clean (observations choose (answerHistory choose membershipAnswer marked steps) agent)) :
    ∃ step < steps, ∃ batch,
      choose (answerHistory choose membershipAnswer marked step) = some (agent, batch) ∧
      eligible choose n (answerHistory choose membershipAnswer marked step) agent ∧
      batchHit batch (marked agent) := by
  induction steps with
  | zero => simp [answerHistory, observations, clean] at hhit
  | succ steps ih =>
      cases hquery : choose (answerHistory choose membershipAnswer marked steps) with
      | none =>
          obtain ⟨step, hstep, batch, hrest⟩ := ih
            (by simpa [answerHistory, observations, hquery] using hlight)
            (by simpa [answerHistory, observations, hquery] using hhit)
          exact ⟨step, hstep.trans (Nat.lt_succ_self _), batch, hrest⟩
      | some query =>
          obtain ⟨target, batch⟩ := query
          by_cases htarget : target = agent
          · subst target
            have hlength : (observations choose (answerHistory choose membershipAnswer marked steps) agent).length + 1 ≤ n / 4 := by
              simpa [answerHistory, observations, hquery] using hlight
            by_cases hprior : clean (observations choose (answerHistory choose membershipAnswer marked steps) agent)
            · have hne : marked agent ∩ batch ≠ ∅ := by
                intro heq
                apply hhit
                simpa [answerHistory, observations, hquery, membershipAnswer, clean, heq] using hprior
              obtain ⟨item, hitem⟩ := Finset.nonempty_iff_ne_empty.mpr hne
              obtain ⟨hmarked, hbatch⟩ := Finset.mem_inter.mp hitem
              exact ⟨steps, Nat.lt_succ_self _, batch, hquery,
                ⟨by omega, hprior⟩, item, hbatch, hmarked⟩
            · obtain ⟨step, hstep, earlier, hrest⟩ := ih (by omega) hprior
              exact ⟨step, hstep.trans (Nat.lt_succ_self _), earlier, hrest⟩
          · obtain ⟨step, hstep, earlier, hrest⟩ := ih
              (by simpa [answerHistory, observations, hquery, htarget] using hlight)
              (by simpa [answerHistory, observations, hquery, htarget] using hhit)
            exact ⟨step, hstep.trans (Nat.lt_succ_self _), earlier, hrest⟩

end Schedule

open Classical in
private theorem good_has_half_eligible {Item : Type*} [DecidableEq Item] {n budget : ℕ}
    (hn : 0 < n) (hbudget : 1024 * budget ≤ n * n)
    (choose : List (Finset Item) → Option (Fin n × Finset Item)) (marked : Fin n → Finset Item)
    (hgood : ¬ (n : ℝ) / 4 ≤ (hitCount (eligibleHit choose (eligible choose n) (budget := budget)) marked : ℝ)) :
    n ≤ 2 * (Finset.univ.filter (eligible choose n (answerHistory choose membershipAnswer marked budget))).card := by
  classical
  let history := answerHistory choose membershipAnswer marked
  let seen := observations choose (history budget)
  let light := Finset.univ.filter (eligible choose n (history budget))
  let bad := Finset.univ.filter (fun agent => ¬ eligible choose n (history budget) agent)
  let heavy := Finset.univ.filter (fun agent => n / 4 < (seen agent).length)
  let hitLight := Finset.univ.filter (fun agent => (seen agent).length ≤ n / 4 ∧ ¬ clean (seen agent))
  let hit := eligibleHit choose (eligible choose n) (budget := budget)
  let stepsHit := @Finset.filter (Fin budget) (fun step => hit step marked)
    (fun step => Classical.propDecidable (hit step marked)) Finset.univ
  let target := fun step : Fin budget => (choose (history step.val)).map Prod.fst
  have hhit : (hitLight.image some) ⊆ stepsHit.image target := by
    intro tagged htagged
    obtain ⟨agent, hagent, rfl⟩ := Finset.mem_image.mp htagged
    have hagent' : (seen agent).length ≤ n / 4 ∧ ¬ clean (seen agent) := by
      simpa only [hitLight, Finset.mem_filter, Finset.mem_univ, true_and] using hagent
    obtain ⟨step, hstep, batch, hquery, heligible, hbatch⟩ :=
      first_hit_of_observations choose marked n budget agent hagent'.1 hagent'.2
    refine Finset.mem_image.mpr ⟨⟨step, hstep⟩, ?_, ?_⟩
    · simp only [stepsHit, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨agent, batch, hquery, heligible, hbatch⟩
    · change (choose (answerHistory choose membershipAnswer marked step)).map Prod.fst = _
      simp [hquery]
  have hhitCount : hitLight.card ≤ hitCount hit marked := by
    calc
      _ = (hitLight.image some).card :=
        (Finset.card_image_of_injective hitLight (fun _ _ heq => Option.some.inj heq)).symm
      _ ≤ (stepsHit.image target).card := Finset.card_le_card hhit
      _ ≤ stepsHit.card := Finset.card_image_le
  have hbad : bad ⊆ heavy ∪ hitLight := by
    intro agent hagent
    have hnot : ¬ eligible choose n (history budget) agent := by
      simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and] using hagent
    apply Finset.mem_union.mpr
    by_cases hheavy : n / 4 < (seen agent).length
    · left
      simp [heavy, hheavy]
    · right
      have hlight := le_of_not_gt hheavy
      have hhit : ¬ clean (seen agent) := fun hc => hnot ⟨hlight, hc⟩
      simp [hitLight, hlight, hhit]
  have htotal : light.card + bad.card = n := by
    simpa only [light, bad, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (eligible choose n (history budget)))
  have hheavyCount : (heavy.card : ℝ) ≤ (n : ℝ) / 4 := by
    have hbudget' : 1024 * (budget : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast hbudget
    refine (heavy_agents_le hn (fun agent => (seen agent).length)
      (observation_lengths choose marked budget)).trans ?_
    apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mpr
    nlinarith only [hbudget', sq_nonneg (n : ℝ)]
  have hbad' : (bad.card : ℝ) ≤ (heavy.card : ℝ) + (hitLight.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hbad).trans (Finset.card_union_le _ _)
  have hhit' : (hitLight.card : ℝ) ≤ (hitCount hit marked : ℝ) := by exact_mod_cast hhitCount
  have htotal' : (light.card : ℝ) + (bad.card : ℝ) = n := by exact_mod_cast htotal
  have hgood' : (hitCount hit marked : ℝ) ≤ (n : ℝ) / 4 := (lt_of_not_ge hgood).le
  have : (n : ℝ) ≤ 2 * (light.card : ℝ) := by
    linarith only [hbad', hheavyCount, hhit', htotal', hgood']
  exact_mod_cast this

def hardFamilySuccess {Item : Type*} [DecidableEq Item] {n : ℕ}
    (items : Finset Item) (q : ℕ) (bundles marked : Fin n → Finset Item) : Prop :=
  BalancedBundles items q bundles ∧
    ∀ agent, ¬ rowFails (bundles agent) (Finset.univ.erase agent) bundles (marked agent)

set_option maxHeartbeats 600000 in
theorem membership_fiber_success_le {Item : Type*} [DecidableEq Item] {n q budget : ℕ}
    (hn : 32 ≤ n) (hq : 2 ≤ q) (items : Finset Item) (hitems : items.card = n * q)
    (choose : List (Finset Item) → Option (Fin n × Finset Item))
    (output : List (Finset Item) → Fin n → Finset Item)
    {reference : Fin n → Finset Item} (href : reference ∈ profiles items)
    (light : Finset (Fin n)) (hsize : n ≤ 2 * light.card)
    (hrows : ∀ agent ∈ light,
      let queried := (membershipBatches choose reference budget agent).biUnion id
      reference agent ∩ queried = ∅ ∧ queried.card ≤ n / 4 * q) :
    let history := fun marked => answerHistory choose membershipAnswer marked budget
    countingLaw (prefixFiber (profiles items) history (history reference))
      (fun marked => hardFamilySuccess items q (output (history marked)) marked) ≤
        Real.exp (-5 * (n : ℝ) / (4 * ((n : ℝ) + 5))) := by
  classical
  let history := fun marked => answerHistory choose membershipAnswer marked budget
  let batches := membershipBatches choose reference budget
  let queried := fun agent => (batches agent).biUnion id
  let hits := fun agent => reference agent ∩ queried agent
  let bundles := output (history reference)
  let success := fun marked => hardFamilySuccess items q (output (history marked)) marked
  let fiber := prefixFiber (profiles items) history (history reference)
  change countingLaw fiber success ≤ _
  have hreplay (marked : Fin n → Finset Item) (_ : marked ∈ profiles items) :
      history marked = history reference ↔
        ∀ agent, ∀ batch ∈ batches agent, marked agent ∩ batch = reference agent ∩ batch :=
    membership_replay choose marked reference budget
  have hfiber : fiber = transcriptFiber items queried hits :=
    prefixFiber_eq_transcriptFiber items history batches reference hreplay
  have hrefFiber : reference ∈ fiber := Finset.mem_filter.mpr ⟨href, rfl⟩
  have hlocal (marked : Fin n → Finset Item) (hmarked : marked ∈ fiber) (hsuccess : success marked) :
      hardFamilySuccess items q bundles marked := by
    have heq := (Finset.mem_filter.mp hmarked).2
    simpa only [success, bundles, heq] using hsuccess
  by_cases hbalanced : BalancedBundles items q bundles
  · have hfeasible : (transcriptFiber items queried hits).Nonempty := ⟨reference, hfiber ▸ hrefFiber⟩
    rw [hfiber]
    refine transcript_success_le hfeasible light n hsize
      (fun agent => rowFails (bundles agent) (Finset.univ.erase agent) bundles) success ?_ ?_
    · intro marked hmarked hsuccess agent _
      exact (hlocal marked (hfiber.symm ▸ hmarked) hsuccess).2 agent
    · intro agent hagent
      obtain ⟨hmiss, hqueried⟩ := hrows agent hagent
      have hzero : hits agent = ∅ := hmiss
      have hrow : ((items \ queried agent).powersetCard 8).Nonempty := by
        have hr := Fintype.mem_piFinset.mp (show reference ∈ transcriptFiber items queried hits from
          hfiber ▸ hrefFiber) agent
        rw [hzero, compatibleRows_noHits] at hr
        exact ⟨reference agent, hr⟩
      have hown := countingLaw_prefix_firstHit_le (by omega : 0 < n) (by omega : 0 < q)
        items hitems history batches href hreplay agent hmiss hqueried
        (bundles agent) (hbalanced.size agent).le
      change countingLaw fiber (fun marked => batchHit (bundles agent) (marked agent)) ≤ _ at hown
      rw [hfiber, countingLaw_unhitRow hfeasible agent hzero] at hown
      have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
      have hhalf : (32 : ℝ) / (3 * n) ≤ 1 / 2 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hcompl := law_add_compl hrow (batchHit (bundles agent))
      have hownMiss : (1 : ℝ) / 2 ≤ countingLaw ((items \ queried agent).powersetCard 8)
          (fun row => ¬ batchHit (bundles agent) row) := by linarith only [hcompl, hown.trans hhalf]
      rw [hzero, compatibleRows_noHits]
      exact balanced_row_failure_ge hn hq items (queried agent) hitems hqueried bundles hbalanced agent hownMiss
  · calc
      _ ≤ countingLaw fiber (fun _ => False) :=
        law_mono _ (fun marked hmarked hsuccess => hbalanced (hlocal marked hmarked hsuccess).1)
      _ ≤ _ := by simpa [countingLaw] using (Real.exp_pos _).le

private theorem hard_profiles_nonempty {Item : Type*} [DecidableEq Item] {n q : ℕ}
    (hn : 32 ≤ n) (hq : 2 ≤ q) {items : Finset Item} (hitems : items.card = n * q) :
    (profiles (Agent := Fin n) items).Nonempty := by
  have hsize : 8 ≤ items.card := by
    rw [hitems]
    exact (by decide : 8 ≤ 32 * 2).trans (Nat.mul_le_mul hn hq)
  obtain ⟨row, hrow⟩ := Finset.powersetCard_nonempty.mpr hsize
  exact ⟨fun _ => row, Fintype.mem_piFinset.mpr (fun _ => hrow)⟩

set_option maxHeartbeats 600000 in
theorem capped_membership_success_le {Item : Type*} [DecidableEq Item] {n q budget : ℕ}
    (hn : 32 ≤ n) (hq : 2 ≤ q) (hbudget : 1024 * budget ≤ n * n)
    (items : Finset Item) (hitems : items.card = n * q)
    (choose : List (Finset Item) → Option (Fin n × Finset Item))
    (hbatch : ∀ state agent batch, choose state = some (agent, batch) → batch.card ≤ q)
    (output : List (Finset Item) → Fin n → Finset Item) :
    countingLaw (profiles items) (fun marked => hardFamilySuccess items q
      (output (answerHistory choose membershipAnswer marked budget)) marked) ≤ 13 / 24 := by
  classical
  have hnpos : 0 < n := by omega
  have hqpos : 0 < q := by omega
  have hne := hard_profiles_nonempty hn hq hitems
  let history := fun marked => answerHistory choose membershipAnswer marked budget
  let bad := fun marked => (n : ℝ) / 4 ≤
    (hitCount (eligibleHit choose (eligible choose n) (budget := budget)) marked : ℝ)
  have hbad : countingLaw (profiles items) bad ≤ 1 / 24 := by
    refine (membership_exposure_bounds hnpos hqpos hbudget items hitems hne choose (eligible choose n) ?_).2
    intro step reference _ agent batch hquery heligible
    obtain ⟨hmiss, hqueried⟩ := eligible_unhit_light choose reference hbatch step.val agent heligible
    exact ⟨hmiss, hqueried, hbatch _ _ _ hquery⟩
  apply success_bound_of_good_fibers hne history _ bad hbad
  intro reference href hgood
  let light := Finset.univ.filter (eligible choose n (history reference))
  have hsize : n ≤ 2 * light.card := good_has_half_eligible hnpos hbudget choose reference hgood
  refine (membership_fiber_success_le hn hq items hitems choose output href light hsize ?_).trans
    (exp_bound_le_half hn)
  intro agent hagent
  have heligible : eligible choose n (history reference) agent := by
    simpa only [light, Finset.mem_filter, Finset.mem_univ, true_and] using hagent
  exact eligible_unhit_light choose reference hbatch budget agent heligible

open HeterogeneousCoverage (ValueProgram thresholdOracle)

theorem hardFamilySuccess_of_balanced_ef11 {n q : ℕ} (hn : 0 < n)
    (marked : Fin n → Finset (Fin (n * q))) (allocation : Allocation n (n * q))
    (hbalanced : IsBalanced allocation) (hfair : IsEF11 (thresholdOracle q marked) allocation) :
    hardFamilySuccess Finset.univ q (bundle allocation) marked := by
  classical
  have hsize (agent : Fin n) : (bundle allocation agent).card = q := by
    simpa [upperSize, Nat.mul_div_cancel_left q hn] using hbalanced agent
  refine ⟨⟨?_, ?_, hsize⟩, ?_⟩
  · ext item
    constructor
    · exact fun _ => Finset.mem_univ _
    · intro _
      exact Finset.mem_biUnion.mpr ⟨allocation item, Finset.mem_univ _, by simp [bundle]⟩
  · intro first second hne
    apply Finset.disjoint_left.mpr
    intro item hfirst hsecond
    exact hne ((Finset.mem_filter.mp hfirst).2.symm.trans (Finset.mem_filter.mp hsecond).2)
  · intro agent hfailed
    obtain ⟨other, _, hpositive⟩ : ∃ other ∈ Finset.univ.erase agent,
        0 < collision (marked agent) (bundle allocation other) := by
      by_contra hnone
      have hnonpos : (∑ other ∈ Finset.univ.erase agent,
          collision (marked agent) (bundle allocation other)) ≤ 0 :=
        Finset.sum_nonpos (fun other hother => le_of_not_gt (fun hp => hnone ⟨other, hother, hp⟩))
      exact (not_lt_of_ge hnonpos) hfailed.2
    have htwo : 2 ≤ (marked agent ∩ bundle allocation other).card := by
      by_contra hnot
      simp [collision, hnot] at hpositive
    obtain ⟨ownDrop, otherDrop, _, hDrop, hcompare⟩ := hfair agent other
    have hnotSub : ¬ marked agent ∩ bundle allocation other ⊆ otherDrop := by
      intro hsub
      have hcard := (Finset.card_le_card hsub).trans hDrop.2
      omega
    obtain ⟨item, hitem, hremain⟩ := Finset.not_subset.mp hnotSub
    obtain ⟨hmarked, hother⟩ := Finset.mem_inter.mp hitem
    have hotherHit : ¬ Disjoint (bundle allocation other \ otherDrop) (marked agent) :=
      Finset.not_disjoint_iff.mpr ⟨item, Finset.mem_sdiff.mpr ⟨hother, hremain⟩, hmarked⟩
    have hownDisjoint : Disjoint (bundle allocation agent \ ownDrop) (marked agent) := by
      apply Finset.disjoint_left.mpr
      intro ownItem hown hmark
      exact hfailed.1 ⟨ownItem, (Finset.mem_sdiff.mp hown).1, hmark⟩
    have hsmall : ¬ q < (bundle allocation agent \ ownDrop).card :=
      not_lt_of_ge ((Finset.card_le_card Finset.sdiff_subset).trans (hsize agent).le)
    norm_num [thresholdOracle, hotherHit, hownDisjoint, hsmall] at hcompare

section ValueReplay

variable {n m : ℕ} {Output : Type}

private def request (q : ℕ) : ValueProgram n m Output → Option (Fin n × Finset (Fin m))
  | .done _ => none
  | .ask agent batch _ => if batch.card ≤ q then some (agent, batch) else none

private noncomputable def answerStep (q : ℕ) (answer : Finset (Fin m)) :
    ValueProgram n m Output → ValueProgram n m Output
  | .done output => .done output
  | .ask _ batch next => next (if q < batch.card ∨ answer.Nonempty then 1 else 0)

private noncomputable def membershipState (q : ℕ) (program : ValueProgram n m Output) :
    List (Finset (Fin m)) → ValueProgram n m Output
  | [] => program
  | answer :: previous => answerStep q answer (membershipState q program previous)

noncomputable def membershipChoose (q : ℕ) (program : ValueProgram n m Output)
    (history : List (Finset (Fin m))) : Option (Fin n × Finset (Fin m)) :=
  request q (membershipState q program history)

noncomputable def membershipOutput (q : ℕ) (program : ValueProgram n m Output) (fallback : Output)
    (history : List (Finset (Fin m))) : Output :=
  match membershipState q program history with
  | .done output => output
  | .ask _ _ _ => fallback

theorem membershipChoose_batch_le (q : ℕ) (program : ValueProgram n m Output)
    (history : List (Finset (Fin m))) (agent : Fin n) (batch : Finset (Fin m))
    (hquery : membershipChoose q program history = some (agent, batch)) : batch.card ≤ q := by
  cases hstate : membershipState q program history with
  | done output => simp [membershipChoose, request, hstate] at hquery
  | ask target asked next =>
      by_cases hsize : asked.card ≤ q
      · have heq : target = agent ∧ asked = batch := by
          simpa [membershipChoose, request, hstate, hsize] using hquery
        simpa only [heq.2] using hsize
      · simp [membershipChoose, request, hstate, hsize] at hquery

private theorem run_answerStep (q : ℕ) (marked : Fin n → Finset (Fin m))
    (program : ValueProgram n m Output) :
    let oracle := thresholdOracle q marked
    let next := answerStep q (membershipAnswer marked (request q program)) program
    (next.run oracle).1 = (program.run oracle).1 ∧
      (next.run oracle).2.length = (program.run oracle).2.length - 1 := by
  classical
  cases program with
  | done output => simp [answerStep, ValueProgram.run]
  | ask agent batch next =>
      have hvalue : (if q < batch.card ∨
          (membershipAnswer marked (request q (.ask agent batch next))).Nonempty then (1 : ℝ) else 0) =
          thresholdOracle q marked agent batch := by
        by_cases hlarge : q < batch.card
        · simp [thresholdOracle, hlarge]
        · have hsmall := le_of_not_gt hlarge
          simp [thresholdOracle, request, membershipAnswer, hlarge, hsmall,
            Finset.not_disjoint_iff_nonempty_inter, Finset.inter_comm]
      simp [answerStep, ValueProgram.run, hvalue]

private theorem run_membershipState (q : ℕ) (marked : Fin n → Finset (Fin m))
    (program : ValueProgram n m Output) (budget : ℕ) :
    let oracle := thresholdOracle q marked
    let state := membershipState q program
      (answerHistory (membershipChoose q program) membershipAnswer marked budget)
    (state.run oracle).1 = (program.run oracle).1 ∧
      (state.run oracle).2.length = (program.run oracle).2.length - budget := by
  induction budget with
  | zero => simp [answerHistory, membershipState]
  | succ budget ih =>
      let prior := membershipState q program
        (answerHistory (membershipChoose q program) membershipAnswer marked budget)
      have hstep := run_answerStep q marked prior
      change ((answerStep q (membershipAnswer marked (request q prior)) prior).run _).1 = _ ∧
        ((answerStep q (membershipAnswer marked (request q prior)) prior).run _).2.length = _
      refine ⟨hstep.1.trans ih.1, hstep.2.trans ?_⟩
      rw [ih.2]
      omega

theorem membershipOutput_eq_if (q : ℕ) (marked : Fin n → Finset (Fin m))
    (program : ValueProgram n m Output) (fallback : Output) (budget : ℕ) :
    let result := program.run (thresholdOracle q marked)
    membershipOutput q program fallback
        (answerHistory (membershipChoose q program) membershipAnswer marked budget) =
      if result.2.length ≤ budget then result.1 else fallback := by
  let history := answerHistory (membershipChoose q program) membershipAnswer marked budget
  let state := membershipState q program history
  have hrun := run_membershipState q marked program budget
  change (state.run _).1 = _ ∧ (state.run _).2.length = _ at hrun
  change (match state with | .done output => output | .ask _ _ _ => fallback) = _
  cases hstate : state with
  | done output =>
      rw [hstate] at hrun
      simp only [ValueProgram.run, List.length_nil] at hrun
      have hwithin : (program.run (thresholdOracle q marked)).2.length ≤ budget := by omega
      simpa only [ite_eq_left hwithin] using hrun.1
  | ask agent batch next =>
      rw [hstate] at hrun
      simp only [ValueProgram.run, List.length_cons] at hrun
      have houtside : ¬ (program.run (thresholdOracle q marked)).2.length ≤ budget := by omega
      simp only [ite_eq_right houtside]

end ValueReplay

section Randomized

open MeasureTheory
open scoped ENNReal NNReal

def valueRunSuccess {n q : ℕ} (program : ValueProgram n (n * q) (Allocation n (n * q)))
    (marked : Fin n → Finset (Fin (n * q))) : Prop :=
  let oracle := thresholdOracle q marked
  let result := (program.run oracle).1
  IsBalanced result ∧ IsEF11 oracle result

def cappedValueSuccess {n q : ℕ} (budget : ℕ)
    (program : ValueProgram n (n * q) (Allocation n (n * q))) (fallback : Allocation n (n * q))
    (marked : Fin n → Finset (Fin (n * q))) : Prop :=
  let oracle := thresholdOracle q marked
  let result := program.run oracle
  let output := if result.2.length ≤ budget then result.1 else fallback
  IsBalanced output ∧ IsEF11 oracle output

private theorem cappedValueSuccess_measurable {Seed : Type*} [MeasurableSpace Seed] {n q : ℕ}
    (program : Seed → ValueProgram n (n * q) (Allocation n (n * q)))
    (fallback : Allocation n (n * q)) (budget : ℕ) (marked : Fin n → Finset (Fin (n * q)))
    (hqueries : Measurable (fun seed => ((program seed).run (thresholdOracle q marked)).2.length))
    (hsuccess : MeasurableSet {seed | valueRunSuccess (program seed) marked}) :
    MeasurableSet {seed | cappedValueSuccess budget (program seed) fallback marked} := by
  let within : Set Seed := {seed | ((program seed).run (thresholdOracle q marked)).2.length ≤ budget}
  let success : Set Seed := {seed | valueRunSuccess (program seed) marked}
  have hmeasWithin : MeasurableSet within := measurableSet_le hqueries measurable_const
  by_cases hfallback : IsBalanced fallback ∧ IsEF11 (thresholdOracle q marked) fallback
  · have hset : {seed | cappedValueSuccess budget (program seed) fallback marked} =
        (within ∩ success) ∪ withinᶜ := by
      ext seed
      by_cases h : ((program seed).run (thresholdOracle q marked)).2.length ≤ budget <;>
        simp [cappedValueSuccess, valueRunSuccess, within, success, h, hfallback]
    rw [hset]
    exact (hmeasWithin.inter hsuccess).union hmeasWithin.compl
  · have hset : {seed | cappedValueSuccess budget (program seed) fallback marked} = within ∩ success := by
      ext seed
      by_cases h : ((program seed).run (thresholdOracle q marked)).2.length ≤ budget <;>
        simp [cappedValueSuccess, valueRunSuccess, within, success, h, hfallback]
    rw [hset]
    exact hmeasWithin.inter hsuccess

private theorem bad_input_of_cap {Input Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] (inputs : Finset Input) (hne : inputs.Nonempty)
    (cappedSuccess : Input → Set Seed)
    (hmeas : ∀ input ∈ inputs, MeasurableSet (cappedSuccess input))
    (hcap : CommonLowerAssembly.DeterministicCapContract inputs cappedSuccess (13 / 24)) :
    ∃ input ∈ inputs, μ (cappedSuccess input) < 7 / 12 := by
  by_contra hnone
  have hpointwise (input : Input) (hinput : input ∈ inputs) : 7 / 12 ≤ μ (cappedSuccess input) :=
    le_of_not_gt (fun hsuccess => hnone ⟨input, hinput, hsuccess⟩)
  have hbad := CommonLowerAssembly.cap_bound_of_pointwise_success μ inputs hne cappedSuccess
    hmeas hpointwise hcap
  norm_num at hbad

private theorem expected_queries_lower_of_cap {Input Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] (inputs : Finset Input) (hne : inputs.Nonempty)
    (n : ℕ) (Q : ℝ≥0) (queries : Input → Seed → ℕ) (success cappedSuccess : Input → Set Seed)
    (hqueries : ∀ input ∈ inputs, AEMeasurable (fun seed => (queries input seed : ℝ≥0∞)) μ)
    (hexpected : ∀ input ∈ inputs, (∫⁻ seed, (queries input seed : ℝ≥0∞) ∂μ) ≤ Q)
    (hsuccess : ∀ input ∈ inputs, 2 / 3 ≤ μ (success input))
    (hmeas : ∀ input ∈ inputs, MeasurableSet (cappedSuccess input))
    (hpreserve : ∀ input ∈ inputs, ∀ seed ∈ success input,
      queries input seed ≤ QueryTruncation.queryCap Q → seed ∈ cappedSuccess input)
    (hcap : 1024 * QueryTruncation.queryCap Q ≤ n * n →
      CommonLowerAssembly.DeterministicCapContract inputs cappedSuccess (13 / 24)) :
    ((n : ℝ) ^ 2 / 1024 - 1) / 12 < (Q : ℝ) := by
  by_contra hnot
  have hQ := le_of_not_gt hnot
  have hceil : (QueryTruncation.queryCap Q : ℝ) < 12 * (Q : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hbudget : (1024 : ℝ) * (QueryTruncation.queryCap Q : ℝ) ≤ (n : ℝ) * n := by
    nlinarith only [hQ, hceil]
  have hcap' := hcap (by exact_mod_cast hbudget)
  obtain ⟨input, hinput, hbelow⟩ := bad_input_of_cap μ inputs hne cappedSuccess hmeas hcap'
  have habove := QueryTruncation.success_after_truncation μ (queries input) Q (success input)
    (cappedSuccess input) (hqueries input hinput) (hexpected input hinput) (hsuccess input hinput)
    (hpreserve input hinput)
  exact (not_lt_of_ge habove) hbelow

theorem capped_value_success_le {n q budget : ℕ} (hn : 32 ≤ n) (hq : 2 ≤ q)
    (hbudget : 1024 * budget ≤ n * n)
    (program : ValueProgram n (n * q) (Allocation n (n * q))) (fallback : Allocation n (n * q)) :
    countingLaw (profiles (Finset.univ : Finset (Fin (n * q))))
      (cappedValueSuccess (q := q) budget program fallback) ≤ 13 / 24 := by
  refine (law_mono _ ?_).trans (capped_membership_success_le hn hq hbudget Finset.univ
    (by simp) (membershipChoose q program) (membershipChoose_batch_le q program)
    (fun state => bundle (membershipOutput q program fallback state)))
  intro marked _ hcorrect
  rw [membershipOutput_eq_if q marked program fallback budget]
  exact hardFamilySuccess_of_balanced_ef11 (by omega) marked _ hcorrect.1 hcorrect.2

theorem randomized_capped_value_bad_input {Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] {n q budget : ℕ} (hn : 32 ≤ n) (hq : 2 ≤ q)
    (hbudget : 1024 * budget ≤ n * n)
    (program : Seed → ValueProgram n (n * q) (Allocation n (n * q))) (fallback : Allocation n (n * q))
    (hmeas : ∀ marked ∈ profiles (Finset.univ : Finset (Fin (n * q))),
      MeasurableSet {seed | cappedValueSuccess (q := q) budget (program seed) fallback marked}) :
    ∃ marked ∈ profiles (Finset.univ : Finset (Fin (n * q))),
      μ {seed | cappedValueSuccess (q := q) budget (program seed) fallback marked} < 7 / 12 := by
  refine bad_input_of_cap μ _ (hard_profiles_nonempty hn hq (by simp)) _ hmeas ?_
  intro seed
  exact capped_value_success_le hn hq hbudget (program seed) fallback

theorem expected_value_queries_lower {Seed : Type*} [MeasurableSpace Seed]
    (μ : Measure Seed) [IsProbabilityMeasure μ] {n q : ℕ} (hn : 32 ≤ n) (hq : 2 ≤ q)
    (program : Seed → ValueProgram n (n * q) (Allocation n (n * q))) (fallback : Allocation n (n * q))
    (Q : ℝ≥0)
    (hqueries : ∀ marked ∈ profiles (Finset.univ : Finset (Fin (n * q))),
      Measurable (fun seed => ((program seed).run (thresholdOracle q marked)).2.length))
    (hexpected : ∀ marked ∈ profiles (Finset.univ : Finset (Fin (n * q))),
      (∫⁻ seed, (((program seed).run (thresholdOracle q marked)).2.length : ℝ≥0∞) ∂μ) ≤ Q)
    (hmeas : ∀ marked ∈ profiles (Finset.univ : Finset (Fin (n * q))),
      MeasurableSet {seed | valueRunSuccess (q := q) (program seed) marked})
    (hsuccess : ∀ marked ∈ profiles (Finset.univ : Finset (Fin (n * q))),
      2 / 3 ≤ μ {seed | valueRunSuccess (q := q) (program seed) marked}) :
    ((n : ℝ) ^ 2 / 1024 - 1) / 12 < (Q : ℝ) := by
  let inputs := profiles (Agent := Fin n) (Finset.univ : Finset (Fin (n * q)))
  let queries := fun marked seed => ((program seed).run (thresholdOracle q marked)).2.length
  let success := fun marked => {seed | valueRunSuccess (q := q) (program seed) marked}
  let capped := fun marked =>
    {seed | cappedValueSuccess (q := q) (QueryTruncation.queryCap Q) (program seed) fallback marked}
  have hne : inputs.Nonempty := hard_profiles_nonempty hn hq (by simp)
  refine expected_queries_lower_of_cap μ inputs hne n Q queries success capped ?_ hexpected hsuccess ?_ ?_ ?_
  · intro marked hmarked
    exact ((MeasurableEmbedding.natCast (α := ℝ≥0∞)).measurable.comp (hqueries marked hmarked)).aemeasurable
  · intro marked hmarked
    exact cappedValueSuccess_measurable program fallback _ marked (hqueries marked hmarked) (hmeas marked hmarked)
  · intro marked _ seed hseed hwithin
    change valueRunSuccess (q := q) (program seed) marked at hseed
    change cappedValueSuccess (q := q) (QueryTruncation.queryCap Q) (program seed) fallback marked
    change ((program seed).run (thresholdOracle q marked)).2.length ≤ QueryTruncation.queryCap Q at hwithin
    simpa only [cappedValueSuccess, valueRunSuccess, ite_eq_left hwithin] using hseed
  · intro hbudget seed
    exact capped_value_success_le hn hq hbudget (program seed) fallback

end Randomized


end FairDivision.BF.Addendum.HeterogeneousRandomLowerAssembly
