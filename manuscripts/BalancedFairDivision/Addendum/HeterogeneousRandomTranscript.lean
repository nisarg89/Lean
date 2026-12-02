import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

namespace FairDivision.BF.Addendum.HeterogeneousRandomTranscript

open scoped BigOperators

variable {Agent Item : Type*} [Fintype Agent] [DecidableEq Agent] [DecidableEq Item]

def compatibleRows (items queried hits : Finset Item) : Finset (Finset Item) :=
  (items.powersetCard 8).filter fun row => row ∩ queried = hits

noncomputable def profiles (items : Finset Item) : Finset (Agent → Finset Item) :=
  Fintype.piFinset fun _ => items.powersetCard 8

noncomputable def transcriptFiber (items : Finset Item) (queried hits : Agent → Finset Item) :
    Finset (Agent → Finset Item) :=
  Fintype.piFinset fun agent => compatibleRows items (queried agent) (hits agent)

theorem mem_transcriptFiber {items : Finset Item} {queried hits marked : Agent → Finset Item} :
    marked ∈ transcriptFiber items queried hits ↔
      marked ∈ profiles items ∧ ∀ agent, marked agent ∩ queried agent = hits agent := by
  simp only [transcriptFiber, profiles, Fintype.mem_piFinset, compatibleRows, Finset.mem_filter]
  exact forall_and

theorem mem_transcriptFiber_iff_agreesOnBatches (items : Finset Item)
    (batches : Agent → Finset (Finset Item)) (reference marked : Agent → Finset Item) :
    marked ∈ transcriptFiber items (fun agent => (batches agent).biUnion id)
        (fun agent => reference agent ∩ (batches agent).biUnion id) ↔
      marked ∈ profiles items ∧
        ∀ agent, ∀ batch ∈ batches agent, marked agent ∩ batch = reference agent ∩ batch := by
  rw [mem_transcriptFiber]
  constructor
  · rintro ⟨hprofile, hagree⟩
    refine ⟨hprofile, fun agent batch hbatch => ?_⟩
    have hsub : batch ⊆ (batches agent).biUnion id :=
      fun item hitem => Finset.mem_biUnion.mpr ⟨batch, hbatch, hitem⟩
    have hinter := Finset.inter_eq_right.mpr hsub
    calc
      marked agent ∩ batch = (marked agent ∩ (batches agent).biUnion id) ∩ batch := by
        rw [Finset.inter_assoc, hinter]
      _ = (reference agent ∩ (batches agent).biUnion id) ∩ batch := by rw [hagree agent]
      _ = reference agent ∩ batch := by rw [Finset.inter_assoc, hinter]
  · rintro ⟨hprofile, hagree⟩
    refine ⟨hprofile, fun agent => ?_⟩
    simp only [Finset.inter_biUnion]
    exact Finset.biUnion_congr rfl (hagree agent)

theorem card_transcriptFiber (items : Finset Item) (queried hits : Agent → Finset Item) :
    (transcriptFiber items queried hits).card =
      ∏ agent, (compatibleRows items (queried agent) (hits agent)).card :=
  Fintype.card_piFinset _

theorem compatibleRows_noHits (items queried : Finset Item) :
    compatibleRows items queried ∅ = (items \ queried).powersetCard 8 := by
  ext row
  simp only [compatibleRows, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hmiss⟩
    refine ⟨fun item hitem => Finset.mem_sdiff.mpr ⟨hsub hitem, ?_⟩, hcard⟩
    intro hqueried
    have hin := Finset.mem_inter.mpr ⟨hitem, hqueried⟩
    rw [hmiss] at hin
    exact Finset.notMem_empty _ hin
  · rintro ⟨hsub, hcard⟩
    refine ⟨⟨fun item hitem => (Finset.mem_sdiff.mp (hsub hitem)).1, hcard⟩, ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro item hitem
    obtain ⟨hrow, hqueried⟩ := Finset.mem_inter.mp hitem
    exact (Finset.mem_sdiff.mp (hsub hrow)).2 hqueried

open Classical in
noncomputable def countingLaw {Sample : Type*} (samples : Finset Sample) (event : Sample → Prop) : ℝ :=
  ((samples.filter event).card : ℝ) / samples.card

omit [DecidableEq Item] in
theorem countingLaw_pi (rows : Agent → Finset (Finset Item))
    (event : Agent → Finset Item → Prop) :
    countingLaw (Fintype.piFinset rows) (fun marked => ∀ agent, event agent (marked agent)) =
      ∏ agent, countingLaw (rows agent) (event agent) := by
  classical
  have hfilter :
      @Finset.filter _ (fun marked => ∀ agent, event agent (marked agent))
          (fun marked => Classical.propDecidable (∀ agent, event agent (marked agent)))
          (Fintype.piFinset rows) =
        Fintype.piFinset (fun agent => (rows agent).filter (event agent)) := by
    ext marked
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact forall_and.symm
  rw [countingLaw, hfilter]
  simp only [countingLaw, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_div_distrib]

omit [DecidableEq Item] in
theorem countingLaw_profiles (items : Finset Item) (event : Agent → Finset Item → Prop) :
    countingLaw (profiles items) (fun marked => ∀ agent, event agent (marked agent)) =
      ∏ agent, countingLaw (items.powersetCard 8) (event agent) :=
  countingLaw_pi _ event

theorem countingLaw_transcript (items : Finset Item) (queried hits : Agent → Finset Item)
    (event : Agent → Finset Item → Prop) :
    countingLaw (transcriptFiber items queried hits) (fun marked => ∀ agent, event agent (marked agent)) =
      ∏ agent, countingLaw (compatibleRows items (queried agent) (hits agent)) (event agent) :=
  countingLaw_pi _ event

theorem countingLaw_unhitRow {items : Finset Item} {queried hits : Agent → Finset Item}
    (hfeasible : (transcriptFiber items queried hits).Nonempty)
    (agent : Agent) (hmiss : hits agent = ∅) (event : Finset Item → Prop) :
    countingLaw (transcriptFiber items queried hits) (fun marked => event (marked agent)) =
      countingLaw ((items \ queried agent).powersetCard 8) event := by
  have hevent : (fun marked : Agent → Finset Item => event (marked agent)) =
      (fun marked => ∀ other, other = agent → event (marked other)) := by
    funext marked
    exact propext ⟨fun hv other heq => heq.symm ▸ hv, fun hv => hv agent rfl⟩
  rw [hevent, countingLaw_transcript items queried hits (fun other row => other = agent → event row),
    Fintype.prod_eq_single agent]
  · simp [hmiss, compatibleRows_noHits]
  · intro other hne
    obtain ⟨marked, hmarked⟩ := hfeasible
    have hrow : (compatibleRows items (queried other) (hits other)).Nonempty :=
      ⟨marked other, Fintype.mem_piFinset.mp hmarked other⟩
    simp [countingLaw, hne, Finset.card_ne_zero.mpr hrow]

def batchHit (batch row : Finset Item) : Prop := ∃ item ∈ batch, item ∈ row

open Classical in
theorem card_batchHit (available batch : Finset Item) :
    ((available.powersetCard 8).filter (batchHit batch)).card ≤
      (batch ∩ available).card * (available.card - 1).choose 7 := by
  let contains := fun item : Item => (available.powersetCard 8).filter ({item} ⊆ ·)
  have hfilter : (available.powersetCard 8).filter (batchHit batch) =
      (batch ∩ available).biUnion contains := by
    ext row
    simp only [Finset.mem_filter, Finset.mem_biUnion, contains, Finset.mem_inter,
      Finset.singleton_subset_iff, batchHit]
    constructor
    · rintro ⟨hrow, item, hbatch, hitem⟩
      exact ⟨item, ⟨hbatch, (Finset.mem_powersetCard.mp hrow).1 hitem⟩, hrow, hitem⟩
    · rintro ⟨item, ⟨hbatch, _⟩, hrow, hitem⟩
      exact ⟨hrow, item, hbatch, hitem⟩
  rw [hfilter]
  calc
    _ ≤ ∑ item ∈ batch ∩ available, (contains item).card := Finset.card_biUnion_le
    _ = _ := by
      trans ∑ _item ∈ batch ∩ available, (available.card - 1).choose 7
      · apply Finset.sum_congr rfl
        intro item hitem
        simpa [contains] using Finset.card_filter_powersetCard_subset {item} available 8
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hitem).2) (by simp)
      · simp

open Classical in
theorem countingLaw_firstHit_le {items : Finset Item} {queried hits : Agent → Finset Item}
    (hfeasible : (transcriptFiber items queried hits).Nonempty) (agent : Agent)
    (hmiss : hits agent = ∅) (batch : Finset Item) :
    countingLaw (transcriptFiber items queried hits) (fun marked => batchHit batch (marked agent)) ≤
      (8 : ℝ) * (batch ∩ (items \ queried agent)).card / (items \ queried agent).card := by
  let available := items \ queried agent
  obtain ⟨marked, hmarked⟩ := hfeasible
  have hrow := Fintype.mem_piFinset.mp hmarked agent
  rw [hmiss, compatibleRows_noHits] at hrow
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hrow
  have hn : 8 ≤ available.card := hcard ▸ Finset.card_le_card hsub
  have hpos : 0 < available.card := by omega
  have hchoose : available.card * (available.card - 1).choose 7 = available.card.choose 8 * 8 := by
    simpa [Nat.sub_add_cancel (show 1 ≤ available.card by omega)] using
      Nat.add_one_mul_choose_eq (available.card - 1) 7
  rw [countingLaw_unhitRow ⟨marked, hmarked⟩ agent hmiss (batchHit batch), countingLaw,
    Finset.card_powersetCard]
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hn) (by exact_mod_cast hpos)).mpr
  have hcross : ((available.powersetCard 8).filter (batchHit batch)).card * available.card ≤
      (8 * (batch ∩ available).card) * available.card.choose 8 := by
    calc
      _ ≤ ((batch ∩ available).card * (available.card - 1).choose 7) * available.card :=
        Nat.mul_le_mul_right _ (card_batchHit available batch)
      _ = (batch ∩ available).card * (available.card * (available.card - 1).choose 7) := by ac_rfl
      _ = (8 * (batch ∩ available).card) * available.card.choose 8 := by
        rw [hchoose]
        ac_rfl
  exact_mod_cast hcross


end FairDivision.BF.Addendum.HeterogeneousRandomTranscript
