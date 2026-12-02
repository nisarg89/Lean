import BalancedFairDivision.Addendum.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Count the unassigned stock and choose rows to shorten or fill. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeFiniteCompletion

open scoped BigOperators

private theorem sum_indicator {n : ℕ} (rows : Finset (Fin n)) :
    (∑ i : Fin n, if i ∈ rows then 1 else 0) = rows.card := by
  rw [← Finset.sum_filter]
  simp

theorem completionCounts {n m q : ℕ} (hq : 2 ≤ q) (hcapacity : m ≤ n * q)
    (hslack : n * q ≤ m + n) (B : Fin n → Finset (Fin m)) (used : Fin n → Fin 2)
    (hsizes : ∀ i, (B i).card + (used i : ℕ) = q - 1 ∨
      (B i).card + (used i : ℕ) = q)
    (hcredits : (∑ i, (used i : ℕ)) ≤ n * q - m)
    (hstock : (∑ i, (B i).card) ≤ m) :
    let short := Finset.univ.filter (fun i => (B i).card + (used i : ℕ) = q - 1)
    let low := Finset.univ.filter (fun i => (B i).card = q - 2)
    let high := Finset.univ.filter (fun i => (B i).card = q)
    let unused := m - ∑ i, (B i).card
    low ⊆ short ∧ Disjoint short high ∧ unused ≤ short.card ∧
      low.card ≤ unused + high.card := by
  classical
  intro short low high unused
  have hshort (i : Fin n) : i ∈ short ↔ (B i).card + (used i : ℕ) = q - 1 := by
    simp [short]
  have hlow (i : Fin n) : i ∈ low ↔ (B i).card = q - 2 := by simp [low]
  have hhigh (i : Fin n) : i ∈ high ↔ (B i).card = q := by simp [high]
  have hcredit (i : Fin n) : (used i : ℕ) ≤ 1 := by have := (used i).isLt; omega
  have augPoint (i : Fin n) : (B i).card + (used i : ℕ) +
      (if i ∈ short then 1 else 0) = q := by
    by_cases hi : i ∈ short
    · have h := (hshort i).mp hi
      simp [hi]
      omega
    · have h := (hsizes i).resolve_left (fun h => hi ((hshort i).mpr h))
      simpa [hi] using h
  have augSum : (∑ i, (B i).card) + (∑ i, (used i : ℕ)) + short.card = n * q := by
    simpa [Finset.sum_add_distrib, sum_indicator, nsmul_eq_mul] using
      (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => augPoint i))
  have realPoint (i : Fin n) : (B i).card + 1 + (if i ∈ low then 1 else 0) =
      q + (if i ∈ high then 1 else 0) := by
    by_cases hlo : i ∈ low <;> by_cases hhi : i ∈ high <;> simp [hlo, hhi]
    all_goals
      have hu := hcredit i
      have hx := hsizes i
      simp only [hlow, hhigh] at hlo hhi
      omega
  have realSum : (∑ i, (B i).card) + n + low.card = n * q + high.card := by
    simpa [Finset.sum_add_distrib, sum_indicator, nsmul_eq_mul] using
      (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => realPoint i))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hlo := (hlow i).mp hi
    have hu := hcredit i
    have hx := hsizes i
    exact (hshort i).mpr (by omega)
  · rw [Finset.disjoint_left]
    intro i hi hj
    have hs := (hshort i).mp hi
    have hh := (hhigh i).mp hj
    omega
  · dsimp [unused]
    omega
  · dsimp [unused]
    omega

theorem chooseCompletionRows {n : ℕ} (short low high : Finset (Fin n)) (unused : ℕ)
    (hlow : low ⊆ short) (hslots : unused ≤ short.card)
    (havailable : low.card ≤ unused + high.card) :
    ∃ trim fill : Finset (Fin n), trim ⊆ high ∧ low ⊆ fill ∧ fill ⊆ short ∧
      trim.card = low.card - unused ∧ fill.card = unused + trim.card := by
  obtain ⟨trim, htrim, htrimCard⟩ := (Finset.le_card_iff_exists_subset_card).mp
    (show low.card - unused ≤ high.card by omega)
  have hextraCapacity : unused + trim.card - low.card ≤ (short \ low).card := by
    rw [Finset.card_sdiff_of_subset hlow]
    omega
  obtain ⟨extra, hextra, hextraCard⟩ := (Finset.le_card_iff_exists_subset_card).mp hextraCapacity
  have hdisjoint : Disjoint low extra := by
    rw [Finset.disjoint_left]
    intro i hli hei
    exact (Finset.mem_sdiff.mp (hextra hei)).2 hli
  refine ⟨trim, low ∪ extra, htrim, Finset.subset_union_left,
    Finset.union_subset hlow (hextra.trans Finset.sdiff_subset), htrimCard, ?_⟩
  rw [Finset.card_union_of_disjoint hdisjoint, hextraCard]
  omega

theorem trimmedTotal {n m : ℕ} (B : Fin n → Finset (Fin m)) (trim : Finset (Fin n))
    (cut : ↥trim → Fin m) (hcut : ∀ i : ↥trim, cut i ∈ B i.val) :
    let trimmed : Fin n → Finset (Fin m) :=
      fun i => if h : i ∈ trim then (B i).erase (cut ⟨i, h⟩) else B i
    (∑ i, (trimmed i).card) + trim.card = ∑ i, (B i).card := by
  intro trimmed
  have hpoint (i : Fin n) : (trimmed i).card + (if i ∈ trim then 1 else 0) = (B i).card := by
    by_cases hi : i ∈ trim
    · have hg := hcut ⟨i, hi⟩
      have hpos : 0 < (B i).card := Finset.card_pos.mpr ⟨_, hg⟩
      simp only [trimmed, dite_eq_left hi, ite_eq_left hi, Finset.card_erase_of_mem hg]
      omega
    · simp [trimmed, hi]
  simpa only [Finset.sum_add_distrib, sum_indicator] using
    (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpoint i))

end FairDivision.BF.Addendum.ItemsThreeFiniteCompletion
