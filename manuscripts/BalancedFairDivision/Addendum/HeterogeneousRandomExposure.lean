import BalancedFairDivision.Addendum.HeterogeneousRandomTranscript
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FairDivision.BF.Addendum.HeterogeneousRandomExposure

open scoped BigOperators
open HeterogeneousRandomTranscript (countingLaw)

def prefixFiber {Sample Prefix : Type*} [DecidableEq Prefix] (samples : Finset Sample)
    (history : Sample → Prefix) (state : Prefix) : Finset Sample :=
  samples.filter (fun sample => history sample = state)

theorem sum_prefixFiber {Sample Prefix : Type*} [DecidableEq Prefix] (samples : Finset Sample)
    (history : Sample → Prefix) (weight : Sample → ℝ) :
    (∑ state ∈ samples.image history, ∑ sample ∈ prefixFiber samples history state, weight sample) =
      ∑ sample ∈ samples, weight sample := by
  exact Finset.sum_fiberwise_of_maps_to (fun _ hsample => Finset.mem_image_of_mem history hsample) _

noncomputable def mean {Sample : Type*} (samples : Finset Sample) (weight : Sample → ℝ) : ℝ :=
  (∑ sample ∈ samples, weight sample) / samples.card

open Classical in
theorem mean_indicator {Sample : Type*} (samples : Finset Sample) (event : Sample → Prop) :
    mean samples (fun sample => if event sample then 1 else 0) = countingLaw samples event := by
  rw [mean, countingLaw, ← Finset.sum_filter]
  simp

private theorem countingLaw_congr {Sample : Type*} (samples : Finset Sample) (event other : Sample → Prop)
    (hagree : ∀ sample ∈ samples, event sample ↔ other sample) :
    countingLaw samples event = countingLaw samples other := by
  classical
  have hfilter : samples.filter event = samples.filter other := by
    ext sample
    simp only [Finset.mem_filter]
    exact and_congr_right (hagree sample)
  simp only [countingLaw, hfilter]

theorem mean_le_of_prefix {Sample Prefix : Type*} [DecidableEq Prefix]
    {samples : Finset Sample} (hsamples : samples.Nonempty) (history : Sample → Prefix)
    (weight : Sample → ℝ) (bound : ℝ)
    (hbound : ∀ state ∈ samples.image history, mean (prefixFiber samples history state) weight ≤ bound) :
    mean samples weight ≤ bound := by
  have hcard : 0 < (samples.card : ℝ) := by exact_mod_cast hsamples.card_pos
  have hmass := sum_prefixFiber samples history (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hmass
  apply (div_le_iff₀ hcard).mpr
  calc
    _ = ∑ state ∈ samples.image history, ∑ sample ∈ prefixFiber samples history state, weight sample :=
      (sum_prefixFiber samples history weight).symm
    _ ≤ ∑ state ∈ samples.image history, bound * (prefixFiber samples history state).card := by
      apply Finset.sum_le_sum
      intro state hstate
      obtain ⟨sample, hsample, rfl⟩ := Finset.mem_image.mp hstate
      have hfiber : (prefixFiber samples history (history sample)).Nonempty :=
        ⟨sample, Finset.mem_filter.mpr ⟨hsample, rfl⟩⟩
      exact (div_le_iff₀ (by exact_mod_cast hfiber.card_pos)).mp (hbound _ hstate)
    _ = _ := by rw [← Finset.mul_sum, hmass]

open Classical in
noncomputable def hitCount {Sample : Type*} {budget : ℕ}
    (hit : Fin budget → Sample → Prop) (sample : Sample) : ℕ :=
  (Finset.univ.filter (fun step => hit step sample)).card

open Classical in
theorem expected_hits_le {Sample Prefix : Type*} [DecidableEq Prefix] {budget : ℕ}
    {samples : Finset Sample} (hsamples : samples.Nonempty) (history : Fin budget → Sample → Prefix)
    (hit : Fin budget → Sample → Prop) (bound : ℝ)
    (hbound : ∀ step, ∀ state ∈ samples.image (history step),
      countingLaw (prefixFiber samples (history step) state) (hit step) ≤ bound) :
    mean samples (fun sample => (hitCount hit sample : ℝ)) ≤ (budget : ℝ) * bound := by
  have heq (sample : Sample) : (hitCount hit sample : ℝ) =
      ∑ step : Fin budget, if hit step sample then (1 : ℝ) else 0 := by
    rw [hitCount, ← Finset.sum_filter]
    simp
  simp only [mean, heq]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  calc
    _ ≤ ∑ _step : Fin budget, bound := by
      apply Finset.sum_le_sum
      intro step _
      have hstep := mean_le_of_prefix hsamples (history step)
        (fun sample => if hit step sample then 1 else 0) bound (fun state hstate => by
        rw [mean_indicator]
        exact hbound step state hstate)
      simpa only [mean, div_eq_mul_inv] using hstep
    _ = _ := by simp

open Classical in
theorem markov_hitCount {Sample : Type*} {budget : ℕ} (samples : Finset Sample)
    (hit : Fin budget → Sample → Prop) (threshold : ℝ) :
    threshold * countingLaw samples (fun sample => threshold ≤ (hitCount hit sample : ℝ)) ≤
      mean samples (fun sample => (hitCount hit sample : ℝ)) := by
  rw [← mean_indicator, mean, mean, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro sample _
  split_ifs with hthreshold
  · simpa using hthreshold
  · simp

theorem exposure_markov_bound {Sample : Type*} {budget n : ℕ} (samples : Finset Sample)
    (hit : Fin budget → Sample → Prop) (hn : 0 < n) (hbudget : 1024 * budget ≤ n * n)
    (hmean : mean samples (fun sample => (hitCount hit sample : ℝ)) ≤
      (32 : ℝ) * budget / (3 * n)) :
    countingLaw samples (fun sample => (n : ℝ) / 4 ≤ (hitCount hit sample : ℝ)) ≤ 1 / 24 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbudgetreal : 1024 * (budget : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast hbudget
  have hrate : (32 : ℝ) * budget / (3 * n) ≤ (n : ℝ) / 96 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hbudgetreal]
  apply (mul_le_mul_iff_right₀ (show 0 < (n : ℝ) / 4 by positivity)).mp
  calc
    _ ≤ mean samples (fun sample => (hitCount hit sample : ℝ)) := markov_hitCount samples hit _
    _ ≤ (n : ℝ) / 96 := hmean.trans hrate
    _ = _ := by ring

theorem heavy_agents_le {Agent : Type*} [Fintype Agent] {budget n : ℕ} (hn : 0 < n)
    (queries : Agent → ℕ) (htotal : (∑ agent, queries agent) ≤ budget) :
    ((Finset.univ.filter (fun agent => n / 4 < queries agent)).card : ℝ) ≤
      (4 : ℝ) * budget / n := by
  have hcard : n * (Finset.univ.filter (fun agent => n / 4 < queries agent)).card ≤ 4 * budget := by
    calc
      _ = ∑ agent, if n / 4 < queries agent then n else 0 := by
        rw [← Finset.sum_filter]
        simp [Nat.mul_comm]
      _ ≤ ∑ agent, 4 * queries agent := by
        apply Finset.sum_le_sum
        intro agent _
        split <;> omega
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ htotal
  apply (le_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn)).mpr
  rw [mul_comm]
  exact_mod_cast hcard

open Classical in
theorem hitCount_eq_card_hitAgents {Sample Agent : Type*} [DecidableEq Agent] {budget : ℕ}
    (hit : Fin budget → Sample → Prop) (target : Fin budget → Sample → Agent) (sample : Sample)
    (hunique : Set.InjOn (fun step => target step sample) {step | hit step sample}) :
    hitCount hit sample =
      ((Finset.univ.filter (fun step => hit step sample)).image (fun step => target step sample)).card := by
  symm
  apply Finset.card_image_of_injOn
  intro step hstep other hother heq
  exact hunique (Finset.mem_filter.mp hstep).2 (Finset.mem_filter.mp hother).2 heq

theorem exposure_bounds_of_prefix {Sample Prefix : Type*} [DecidableEq Prefix] {budget n : ℕ}
    {samples : Finset Sample} (hsamples : samples.Nonempty) (history : Fin budget → Sample → Prefix)
    (hit : Fin budget → Sample → Prop) (hn : 0 < n) (hbudget : 1024 * budget ≤ n * n)
    (hprefix : ∀ step, ∀ state ∈ samples.image (history step),
      countingLaw (prefixFiber samples (history step) state) (hit step) ≤ (32 : ℝ) / (3 * n)) :
    mean samples (fun sample => (hitCount hit sample : ℝ)) ≤ (32 : ℝ) * budget / (3 * n) ∧
      countingLaw samples (fun sample => (n : ℝ) / 4 ≤ (hitCount hit sample : ℝ)) ≤ 1 / 24 := by
  have hmean : mean samples (fun sample => (hitCount hit sample : ℝ)) ≤
      (32 : ℝ) * budget / (3 * n) := by
    calc
      _ ≤ (budget : ℝ) * (32 / (3 * n)) := expected_hits_le hsamples history hit _ hprefix
      _ = _ := by ring
  exact ⟨hmean, exposure_markov_bound samples hit hn hbudget hmean⟩

def answerHistory {Sample Query Answer : Type*} (choose : List Answer → Query)
    (answer : Sample → Query → Answer) (sample : Sample) : ℕ → List Answer
  | 0 => []
  | steps + 1 =>
      let previous := answerHistory choose answer sample steps
      answer sample (choose previous) :: previous

theorem answerHistory_eq_iff {Sample Query Answer : Type*} (choose : List Answer → Query)
    (answer : Sample → Query → Answer) (sample reference : Sample) (steps : ℕ) :
    answerHistory choose answer sample steps = answerHistory choose answer reference steps ↔
      ∀ step < steps, answer sample (choose (answerHistory choose answer reference step)) =
        answer reference (choose (answerHistory choose answer reference step)) := by
  induction steps with
  | zero => simp [answerHistory]
  | succ steps ih =>
      simp only [answerHistory, List.cons.injEq]
      constructor
      · rintro ⟨hanswer, hhistory⟩ step hstep
        by_cases hprior : step < steps
        · exact ih.mp hhistory step hprior
        · have heq : step = steps := by omega
          subst step
          rw [hhistory] at hanswer
          exact hanswer
      · intro hagree
        have hhistory := ih.mpr (fun step hstep => hagree step (by omega))
        refine ⟨?_, hhistory⟩
        rw [hhistory]
        exact hagree steps (by omega)

section MembershipReplay

variable {Agent Item : Type*} [DecidableEq Agent] [DecidableEq Item]

def membershipAnswer (marked : Agent → Finset Item) : Option (Agent × Finset Item) → Finset Item
  | none => ∅
  | some (agent, batch) => marked agent ∩ batch

def membershipBatches (choose : List (Finset Item) → Option (Agent × Finset Item))
    (reference : Agent → Finset Item) (steps : ℕ) (agent : Agent) : Finset (Finset Item) :=
  (Finset.range steps).biUnion fun step =>
    match choose (answerHistory choose membershipAnswer reference step) with
    | none => ∅
    | some (target, batch) => if target = agent then {batch} else ∅

private theorem mem_membershipBatches
    (choose : List (Finset Item) → Option (Agent × Finset Item))
    (reference : Agent → Finset Item) (steps : ℕ) (agent : Agent) (batch : Finset Item) :
    batch ∈ membershipBatches choose reference steps agent ↔
      ∃ step < steps, choose (answerHistory choose membershipAnswer reference step) = some (agent, batch) := by
  simp only [membershipBatches, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨step, hstep, hmem⟩
    cases hquery : choose (answerHistory choose membershipAnswer reference step) with
    | none => simp [hquery] at hmem
    | some query =>
        rcases query with ⟨target, asked⟩
        by_cases htarget : target = agent
        · subst target
          have hbatch : batch = asked := by simpa [hquery] using hmem
          subst batch
          exact ⟨step, hstep, hquery⟩
        · simp [hquery, htarget] at hmem
  · rintro ⟨step, hstep, hquery⟩
    exact ⟨step, hstep, by simp [hquery]⟩

theorem membership_replay (choose : List (Finset Item) → Option (Agent × Finset Item))
    (marked reference : Agent → Finset Item) (steps : ℕ) :
    answerHistory choose membershipAnswer marked steps =
        answerHistory choose membershipAnswer reference steps ↔
      ∀ agent, ∀ batch ∈ membershipBatches choose reference steps agent,
        marked agent ∩ batch = reference agent ∩ batch := by
  rw [answerHistory_eq_iff]
  constructor
  · intro hagree agent batch hbatch
    obtain ⟨step, hstep, hquery⟩ := (mem_membershipBatches choose reference steps agent batch).mp hbatch
    simpa [hquery, membershipAnswer] using hagree step hstep
  · intro hagree step hstep
    cases hquery : choose (answerHistory choose membershipAnswer reference step) with
    | none => simp [membershipAnswer]
    | some query =>
        rcases query with ⟨agent, batch⟩
        exact hagree agent batch
          ((mem_membershipBatches choose reference steps agent batch).mpr ⟨step, hstep, hquery⟩)

end MembershipReplay

section MembershipPrefixes

open HeterogeneousRandomTranscript

variable {Agent Item Prefix : Type*} [Fintype Agent] [DecidableEq Agent]
  [DecidableEq Item] [DecidableEq Prefix]

theorem prefixFiber_eq_transcriptFiber (items : Finset Item)
    (history : (Agent → Finset Item) → Prefix) (batches : Agent → Finset (Finset Item))
    (reference : Agent → Finset Item)
    (hreplay : ∀ marked ∈ profiles items, history marked = history reference ↔
      ∀ agent, ∀ batch ∈ batches agent, marked agent ∩ batch = reference agent ∩ batch) :
    prefixFiber (profiles items) history (history reference) =
      transcriptFiber items (fun agent => (batches agent).biUnion id)
        (fun agent => reference agent ∩ (batches agent).biUnion id) := by
  ext marked
  rw [prefixFiber, Finset.mem_filter, mem_transcriptFiber_iff_agreesOnBatches]
  exact and_congr_right (hreplay marked)

theorem countingLaw_prefix_unhitRow (items : Finset Item)
    (history : (Agent → Finset Item) → Prefix) (batches : Agent → Finset (Finset Item))
    {reference : Agent → Finset Item} (href : reference ∈ profiles items)
    (hreplay : ∀ marked ∈ profiles items, history marked = history reference ↔
      ∀ agent, ∀ batch ∈ batches agent, marked agent ∩ batch = reference agent ∩ batch)
    (agent : Agent) (hmiss : reference agent ∩ (batches agent).biUnion id = ∅)
    (event : Finset Item → Prop) :
    countingLaw (prefixFiber (profiles items) history (history reference))
        (fun marked => event (marked agent)) =
      countingLaw ((items \ (batches agent).biUnion id).powersetCard 8) event := by
  have hfeasible : (prefixFiber (profiles items) history (history reference)).Nonempty :=
    ⟨reference, Finset.mem_filter.mpr ⟨href, rfl⟩⟩
  rw [prefixFiber_eq_transcriptFiber items history batches reference hreplay] at hfeasible ⊢
  exact countingLaw_unhitRow hfeasible agent hmiss event

omit [DecidableEq Prefix] in
theorem card_remaining_bound {n q : ℕ} (items queried : Finset Item)
    (hitems : items.card = n * q) (hqueried : queried.card ≤ n / 4 * q) :
    3 * (n * q) ≤ 4 * (items \ queried).card := by
  have hused : 4 * queried.card ≤ n * q := by
    calc
      _ ≤ 4 * (n / 4 * q) := Nat.mul_le_mul_left _ hqueried
      _ = (4 * (n / 4)) * q := by rw [Nat.mul_assoc]
      _ ≤ n * q := Nat.mul_le_mul_right _ (by omega)
  have hcard := Finset.card_le_card_sdiff_add_card (s := items) (t := queried)
  omega

theorem countingLaw_prefix_firstHit_le {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (items : Finset Item) (hitems : items.card = n * q)
    (history : (Agent → Finset Item) → Prefix) (batches : Agent → Finset (Finset Item))
    {reference : Agent → Finset Item} (href : reference ∈ profiles items)
    (hreplay : ∀ marked ∈ profiles items, history marked = history reference ↔
      ∀ agent, ∀ batch ∈ batches agent, marked agent ∩ batch = reference agent ∩ batch)
    (agent : Agent) (hmiss : reference agent ∩ (batches agent).biUnion id = ∅)
    (hqueried : ((batches agent).biUnion id).card ≤ n / 4 * q)
    (batch : Finset Item) (hbatch : batch.card ≤ q) :
    countingLaw (prefixFiber (profiles items) history (history reference))
        (fun marked => batchHit batch (marked agent)) ≤ (32 : ℝ) / (3 * n) := by
  let remaining := items \ (batches agent).biUnion id
  have hfeasible : (prefixFiber (profiles items) history (history reference)).Nonempty :=
    ⟨reference, Finset.mem_filter.mpr ⟨href, rfl⟩⟩
  rw [prefixFiber_eq_transcriptFiber items history batches reference hreplay] at hfeasible ⊢
  apply (countingLaw_firstHit_le hfeasible agent hmiss batch).trans
  change (8 : ℝ) * (batch ∩ remaining).card / remaining.card ≤ (32 : ℝ) / (3 * n)
  have hremaining : 3 * ((n : ℝ) * q) ≤ 4 * (remaining.card : ℝ) := by
    exact_mod_cast card_remaining_bound items ((batches agent).biUnion id) hitems hqueried
  have hpositive : 0 < (remaining.card : ℝ) := by
    have hproduct : 0 < (3 : ℝ) * ((n : ℝ) * q) := by positivity
    linarith only [hremaining, hproduct]
  have hfresh : ((batch ∩ remaining).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans hbatch
  have hscaled := mul_le_mul_of_nonneg_right hfresh (Nat.cast_nonneg (α := ℝ) n)
  apply (div_le_div_iff₀ hpositive (by positivity)).mpr
  nlinarith only [hremaining, hscaled]

end MembershipPrefixes

section MembershipExposure

open HeterogeneousRandomTranscript

variable {Agent Item : Type*} [DecidableEq Agent] [DecidableEq Item]

def eligibleHit (choose : List (Finset Item) → Option (Agent × Finset Item))
    (eligible : List (Finset Item) → Agent → Prop) {budget : ℕ}
    (step : Fin budget) (marked : Agent → Finset Item) : Prop :=
  let history := answerHistory choose membershipAnswer marked step.val
  ∃ agent batch, choose history = some (agent, batch) ∧ eligible history agent ∧
    batchHit batch (marked agent)

theorem eligibleHit_targets_injOn {budget : ℕ}
    (choose : List (Finset Item) → Option (Agent × Finset Item))
    (eligible : List (Finset Item) → Agent → Prop) (marked : Agent → Finset Item)
    (hmiss : ∀ (step : Fin budget) agent batch,
      choose (answerHistory choose membershipAnswer marked step.val) = some (agent, batch) →
      eligible (answerHistory choose membershipAnswer marked step.val) agent →
      marked agent ∩ (membershipBatches choose marked step.val agent).biUnion id = ∅) :
    Set.InjOn (fun (step : Fin budget) =>
      (choose (answerHistory choose membershipAnswer marked step.val)).map Prod.fst)
      {step | eligibleHit choose eligible step marked} := by
  let history := fun (step : Fin budget) => answerHistory choose membershipAnswer marked step.val
  have blocked {earlier later : Fin budget} {agent : Agent} {firstBatch nextBatch : Finset Item}
      (horder : earlier < later) (hfirst : choose (history earlier) = some (agent, firstBatch))
      (hnext : choose (history later) = some (agent, nextBatch))
      (heligible : eligible (history later) agent) (hhit : batchHit firstBatch (marked agent)) : False := by
    obtain ⟨item, hitemBatch, hitemMarked⟩ := hhit
    have hrecorded : firstBatch ∈ membershipBatches choose marked later.val agent :=
      (mem_membershipBatches choose marked later.val agent firstBatch).mpr ⟨earlier.val, horder, hfirst⟩
    have hinter : item ∈ marked agent ∩ (membershipBatches choose marked later.val agent).biUnion id :=
      Finset.mem_inter.mpr ⟨hitemMarked, Finset.mem_biUnion.mpr ⟨firstBatch, hrecorded, hitemBatch⟩⟩
    rw [hmiss later agent nextBatch hnext heligible] at hinter
    exact Finset.notMem_empty _ hinter
  intro step hstep other hother heq
  obtain ⟨agent, batch, hquery, heligible, hhit⟩ := hstep
  obtain ⟨otherAgent, otherBatch, hotherQuery, hotherEligible, hotherHit⟩ := hother
  change choose (history step) = some (agent, batch) at hquery
  change choose (history other) = some (otherAgent, otherBatch) at hotherQuery
  change (choose (history step)).map Prod.fst = (choose (history other)).map Prod.fst at heq
  rw [hquery, hotherQuery] at heq
  have hagents : agent = otherAgent := by simpa using heq
  subst otherAgent
  rcases lt_trichotomy step other with hlt | hequal | hgt
  · exact (blocked hlt hquery hotherQuery hotherEligible hhit).elim
  · exact hequal
  · exact (blocked hgt hotherQuery hquery heligible hotherHit).elim

theorem membership_exposure_bounds [Fintype Agent] {budget n q : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hbudget : 1024 * budget ≤ n * n)
    (items : Finset Item) (hitems : items.card = n * q)
    (hsamples : (profiles (Agent := Agent) items).Nonempty)
    (choose : List (Finset Item) → Option (Agent × Finset Item))
    (eligible : List (Finset Item) → Agent → Prop)
    (hactive : ∀ (step : Fin budget) reference, reference ∈ profiles items →
      ∀ agent batch, choose (answerHistory choose membershipAnswer reference step.val) = some (agent, batch) →
        eligible (answerHistory choose membershipAnswer reference step.val) agent →
        let queried := (membershipBatches choose reference step.val agent).biUnion id
        reference agent ∩ queried = ∅ ∧ queried.card ≤ n / 4 * q ∧ batch.card ≤ q) :
    mean (profiles items) (fun marked => (hitCount (eligibleHit choose eligible (budget := budget)) marked : ℝ)) ≤
        (32 : ℝ) * budget / (3 * n) ∧
      countingLaw (profiles items)
        (fun marked => (n : ℝ) / 4 ≤ (hitCount (eligibleHit choose eligible (budget := budget)) marked : ℝ)) ≤
        1 / 24 := by
  let history := fun (step : Fin budget) marked => answerHistory choose membershipAnswer marked step.val
  apply exposure_bounds_of_prefix hsamples history (eligibleHit choose eligible) hn hbudget
  intro step state hstate
  obtain ⟨reference, href, rfl⟩ := Finset.mem_image.mp hstate
  by_cases hexists : ∃ agent batch, choose (history step reference) = some (agent, batch) ∧
      eligible (history step reference) agent
  · obtain ⟨agent, batch, hquery, heligible⟩ := hexists
    obtain ⟨hmiss, hqueried, hbatch⟩ := hactive step reference href agent batch hquery heligible
    calc
      _ = countingLaw (prefixFiber (profiles items) (history step) (history step reference))
          (fun marked => batchHit batch (marked agent)) := by
        apply countingLaw_congr
        intro marked hmarked
        have heq := (Finset.mem_filter.mp hmarked).2
        change (∃ target asked, choose (history step marked) = some (target, asked) ∧
          eligible (history step marked) target ∧ batchHit asked (marked target)) ↔ _
        rw [heq, hquery]
        simp [heligible]
      _ ≤ _ := countingLaw_prefix_firstHit_le hn hq items hitems (history step)
        (membershipBatches choose reference step.val) href
        (fun marked _ => membership_replay choose marked reference step.val)
        agent hmiss hqueried batch hbatch
  · have hzero : countingLaw (prefixFiber (profiles items) (history step) (history step reference))
        (eligibleHit choose eligible step) = countingLaw
          (prefixFiber (profiles items) (history step) (history step reference)) (fun _ => False) := by
      apply countingLaw_congr
      intro marked hmarked
      have heq := (Finset.mem_filter.mp hmarked).2
      refine ⟨?_, False.elim⟩
      rintro ⟨target, asked, hquery, heligible, _⟩
      exact hexists ⟨target, asked, heq ▸ hquery, heq ▸ heligible⟩
    rw [hzero]
    simp only [countingLaw, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

end MembershipExposure


end FairDivision.BF.Addendum.HeterogeneousRandomExposure
