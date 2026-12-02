import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

namespace FairDivision.BF.Addendum.PoolCompletionArithmetic

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

private theorem sum_indicator (selected : Finset ι) [DecidableEq ι] :
    (∑ agent : ι, if agent ∈ selected then 1 else 0) = selected.card := by
  rw [← Finset.sum_filter]
  simp

theorem donor_card_eq_recipient_card_add {size : ι → ℕ} {q d : ℕ}
    (hq : 2 ≤ q) (hd : d < Fintype.card ι)
    (hsizes : ∀ agent, size agent = q - 2 ∨ size agent = q - 1 ∨ size agent = q)
    (hstock : ∑ agent, size agent = Fintype.card ι * q - d) :
    (Finset.univ.filter fun agent => size agent = q).card =
      (Finset.univ.filter fun agent => size agent = q - 2).card + (Fintype.card ι - d) := by
  classical
  let recipients : Finset ι := Finset.univ.filter fun agent => size agent = q - 2
  let donors : Finset ι := Finset.univ.filter fun agent => size agent = q
  have hpoint (agent : ι) :
      size agent + 1 + (if agent ∈ recipients then 1 else 0) =
        q + (if agent ∈ donors then 1 else 0) := by
    simp only [recipients, donors, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> split <;> rcases hsizes agent with h | h | h <;> omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun agent _ => hpoint agent)
  have hsmul (count value : ℕ) : count • value = count * value := by
    induction count with
    | zero => simp
    | succ count ih => rw [succ_nsmul, Nat.succ_mul, ih]
  simp only [Finset.sum_add_distrib, sum_indicator, Finset.sum_const, Finset.card_univ,
    hsmul, mul_one, hstock] at hsum
  have hstock_le : d ≤ Fintype.card ι * q := by
    calc
      d ≤ Fintype.card ι := Nat.le_of_lt hd
      _ = Fintype.card ι * 1 := (mul_one _).symm
      _ ≤ Fintype.card ι * q := Nat.mul_le_mul_left _ (by omega)
  change donors.card = recipients.card + (Fintype.card ι - d)
  omega

theorem exists_balanced_completion {size : ι → ℕ} {q d : ℕ}
    (hq : 2 ≤ q) (hd : d < Fintype.card ι)
    (hsizes : ∀ agent, size agent = q - 2 ∨ size agent = q - 1 ∨ size agent = q)
    (hstock : ∑ agent, size agent = Fintype.card ι * q - d) :
    ∃ (matching : {agent // size agent = q - 2} ↪ {agent // size agent = q})
      (completed : ι → ℕ),
      (∀ agent, completed agent = q - 1 ∨ completed agent = q) ∧
      (∑ agent, completed agent) = ∑ agent, size agent ∧
      (∀ recipient : {agent // size agent = q - 2},
        completed recipient = size recipient + 1) ∧
      (∀ recipient : {agent // size agent = q - 2},
        completed (matching recipient) + 1 = size (matching recipient)) ∧
      (∀ agent, size agent ≠ q - 2 →
        agent ∉ Set.range (fun recipient => (matching recipient).val) →
        completed agent = size agent) := by
  classical
  let recipients : Finset ι := Finset.univ.filter fun agent => size agent = q - 2
  let donors : Finset ι := Finset.univ.filter fun agent => size agent = q
  let toRecipients : {agent // size agent = q - 2} ≃ ↥recipients :=
    Equiv.subtypeEquivRight (by simp [recipients])
  let toDonors : {agent // size agent = q} ≃ ↥donors :=
    Equiv.subtypeEquivRight (by simp [donors])
  have hcount : Fintype.card ↥recipients ≤ Fintype.card ↥donors := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact Nat.le.intro (donor_card_eq_recipient_card_add hq hd hsizes hstock).symm
  obtain ⟨embedding⟩ := Function.Embedding.nonempty_of_card_le hcount
  let matching : {agent // size agent = q - 2} ↪ {agent // size agent = q} :=
    toRecipients.toEmbedding.trans (embedding.trans toDonors.symm.toEmbedding)
  let donorOf : {agent // size agent = q - 2} ↪ ι :=
    matching.trans ⟨Subtype.val, Subtype.val_injective⟩
  let used : Finset ι := Finset.univ.map donorOf
  have hused (agent : ι) : agent ∈ used ↔ agent ∈ Set.range donorOf := by
    simp [used, Finset.mem_map, Set.mem_range]
  have hfull (agent : ι) (h : agent ∈ used) : size agent = q := by
    obtain ⟨recipient, rfl⟩ := (hused agent).mp h
    exact (matching recipient).property
  have hcard : used.card = recipients.card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_congr toRecipients, Fintype.card_coe]
  let completed (agent : ι) : ℕ :=
    if agent ∈ recipients then size agent + 1
    else if agent ∈ used then size agent - 1 else size agent
  have hrecipient (agent : ι) : agent ∈ recipients ↔ size agent = q - 2 := by
    simp [recipients]
  have hpoint (agent : ι) :
      completed agent + (if agent ∈ used then 1 else 0) =
        size agent + (if agent ∈ recipients then 1 else 0) := by
    by_cases hr : agent ∈ recipients <;> by_cases hu : agent ∈ used
    · have := (hrecipient agent).mp hr
      have := hfull agent hu
      omega
    · simp [completed, hr, hu]
    · have := hfull agent hu
      simp [completed, hr, hu]
      omega
    · simp [completed, hr, hu]
  refine ⟨matching, completed, ?_, ?_, ?_, ?_, ?_⟩
  · intro agent
    by_cases hr : agent ∈ recipients
    · have := (hrecipient agent).mp hr
      simp only [completed, ite_eq_left hr]
      omega
    · by_cases hu : agent ∈ used
      · have := hfull agent hu
        simp only [completed, ite_eq_right hr, ite_eq_left hu]
        omega
      · have hn : size agent ≠ q - 2 := fun h => hr ((hrecipient agent).mpr h)
        simpa only [completed, ite_eq_right hr, ite_eq_right hu] using
          (hsizes agent).resolve_left hn
  · have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
      (fun agent _ => hpoint agent)
    simpa only [Finset.sum_add_distrib, sum_indicator, hcard, Nat.add_right_cancel_iff] using hsum
  · intro recipient
    exact ite_eq_left ((hrecipient recipient).mpr recipient.property)
  · intro recipient
    have hu : donorOf recipient ∈ used := (hused _).mpr ⟨recipient, rfl⟩
    have hq' : size (donorOf recipient) = q := (matching recipient).property
    have hr : donorOf recipient ∉ recipients := by
      intro h
      have := (hrecipient _).mp h
      omega
    change completed (donorOf recipient) + 1 = size (donorOf recipient)
    simp [completed, hr, hu]
    omega
  · intro agent hr hu
    have hn : agent ∉ used := fun h => hu ((hused agent).mp h)
    simp [completed, (hrecipient agent).not.mpr hr, hn]


end FairDivision.BF.Addendum.PoolCompletionArithmetic
