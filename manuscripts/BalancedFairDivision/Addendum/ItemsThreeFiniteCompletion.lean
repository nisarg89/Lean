import BalancedFairDivision.Addendum.ItemsThreeCompletionCounts
import BalancedFairDivision.Addendum.ItemsThreeCompletionStock
import BalancedFairDivision.Addendum.PoolCompletionTransfers
import BalancedFairDivision.Addendum.RestrictedQueryUpperAssembly

/-! Finite completion of disjoint pools whose owners have favorite scores. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeFiniteCompletion

open ItemsThreeModel PoolCompletionTransfers
open scoped BigOperators

/-- Finish the chosen pools while preserving the two-interval witnesses needed by
the query table. The owners already index the positions. -/
theorem three_interval_completion {n m : ℕ} (hn : 0 < n) (hm : n < m)
    (v : Fin n → Finset (Fin m) → ℝ) (pools : Fin n → Pool m (upperSize n m - 1))
    (score : Fin n → Fin n → ℝ)
    (hdisjoint : ∀ s t, s ≠ t → Disjoint (pools s).val.1 (pools t).val.1)
    (hcredits : (∑ s, ((pools s).val.2 : ℕ)) ≤ n * upperSize n m - m)
    (hchoice : ∀ owner, PoolChoice v owner (score owner) (pools owner))
    (hfavorite : ∀ i j, score j i ≤ score i i) :
    RestrictedWitnessFeasible 3 1 v := by
  classical
  let q := upperSize n m
  let d := n * q - m
  have ceiling : m ≤ n * q ∧ n * q < m + n := by
    have remainder := Nat.mod_lt m hn
    have quotient := Nat.mod_add_div m n
    dsimp only [q, upperSize]
    split
    · simp only [Nat.add_zero]
      omega
    · simp only [Nat.mul_add, Nat.mul_one]
      omega
  have hq : 2 ≤ q := by
    by_contra h
    have hsmall := Nat.mul_le_mul_left n (show q ≤ 1 by omega)
    rw [Nat.mul_one] at hsmall
    omega
  have hd : d < n := by dsimp [d]; omega
  have stock : m = n * q - d := by dsimp [d]; omega
  change ∀ owner, PoolChoice (q := q) v owner (score owner) (pools owner) at hchoice
  simp only [PoolChoice] at hchoice
  choose B used hpool hused hinterval hcase using hchoice
  have used_le_one (i : Fin n) : (used i : ℕ) ≤ 1 := by have := (used i).isLt; omega
  have sizes (i : Fin n) : (B i).card + (used i : ℕ) = q - 1 ∨
      (B i).card + (used i : ℕ) = q :=
    (hcase i).elim (fun hs => Or.inl hs.1) (fun hf => Or.inr hf.1)
  have credits : (∑ i, (used i : ℕ)) ≤ d :=
    (Finset.sum_le_sum fun i _ => Fin.le_def.mp (hused i)).trans hcredits
  have pair (i j : Fin n) (hne : i ≠ j) : Disjoint (B i) (B j) :=
    (hdisjoint i j hne).mono (hpool i) (hpool j)
  have unionCard (rows : Fin n → Finset (Fin m))
      (disj : ∀ i j, i ≠ j → Disjoint (rows i) (rows j)) :
      (Finset.univ.biUnion rows).card = ∑ i, (rows i).card := by
    apply Finset.card_biUnion
    intro i _ j _ hne
    exact disj i j hne
  have realCount : (∑ i, (B i).card) ≤ m := by
    have hcard := Finset.card_le_card (Finset.subset_univ (Finset.univ.biUnion B))
    simpa only [unionCard B pair, Finset.card_univ, Fintype.card_fin] using hcard
  let short := Finset.univ.filter (fun i => (B i).card + (used i : ℕ) = q - 1)
  let low := Finset.univ.filter (fun i => (B i).card = q - 2)
  let high := Finset.univ.filter (fun i => (B i).card = q)
  let unused := m - ∑ i, (B i).card
  obtain ⟨lowShort, shortHigh, unusedLe, donorCount⟩ :
      low ⊆ short ∧ Disjoint short high ∧ unused ≤ short.card ∧
        low.card ≤ unused + high.card :=
    completionCounts hq ceiling.1 ceiling.2.le B used sizes credits realCount
  obtain ⟨trim, fill, trimHigh, lowFill, fillShort, _, fillCard⟩ :=
    chooseCompletionRows short low high unused lowShort unusedLe donorCount
  have cutExists (i : ↥trim) : ∃ g ∈ B i.val, HasAtMostIntervals 2 ((B i.val).erase g) ∧
      PoolComparisons (q := q) v i.val (score i.val) ((B i.val).erase g) := by
    have fullCard : (B i.val).card = q := by simpa [high] using trimHigh i.property
    rcases hcase i.val with hs | hf
    · have hsize := hs.1
      omega
    · have hsize := hf.1
      have husedZero : used i.val = 0 := by
        apply Fin.ext
        change (used i.val : ℕ) = 0
        omega
      exact hf.2.2 husedZero
  choose cut cutMem cutIntervals cutComparisons using cutExists
  let trimmed (i : Fin n) := if h : i ∈ trim then (B i).erase (cut ⟨i, h⟩) else B i
  have trimmedSubset (i : Fin n) : trimmed i ⊆ B i := by
    by_cases hi : i ∈ trim
    · simpa only [trimmed, dite_eq_left hi] using Finset.erase_subset (cut ⟨i, hi⟩) (B i)
    · simp [trimmed, hi]
  have trimmedPair (i j : Fin n) (hne : i ≠ j) : Disjoint (trimmed i) (trimmed j) :=
    (pair i j hne).mono (trimmedSubset i) (trimmedSubset j)
  have leftoverCount : (Finset.univ \ Finset.univ.biUnion trimmed).card = fill.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      unionCard trimmed trimmedPair, fillCard]
    have htotal : (∑ i, (trimmed i).card) + trim.card = ∑ i, (B i).card :=
      trimmedTotal B trim cut cutMem
    dsimp [unused]
    omega
  obtain ⟨A, filled, unchanged⟩ := fillRemainingStock trimmed fill trimmedPair leftoverCount
  have keepShort (i : Fin n) (hi : i ∈ short) : trimmed i = B i := by
    have hnot : i ∉ trim := fun hit => Finset.disjoint_left.mp shortHigh hi (trimHigh hit)
    exact dite_eq_right hnot
  have widen {S : Finset (Fin m)} (hS : HasAtMostIntervals 2 S) : HasAtMostIntervals 3 S := by
    obtain ⟨I, hI, hEq⟩ := hS
    exact ⟨I, hI.trans (by decide), hEq⟩
  have rows (i : Fin n) : ((bundle A i).card = q - 1 ∨ (bundle A i).card = q) ∧
      HasAtMostIntervals 3 (bundle A i) ∧ PoolComparisons (q := q) v i (score i) (bundle A i) := by
    have hui := used_le_one i
    by_cases hi : i ∈ fill
    · have hs := fillShort hi
      have hsize : (B i).card + (used i : ℕ) = q - 1 := by simpa [short] using hs
      have hShort := (hcase i).resolve_right (fun hf => by have := hf.1; omega)
      obtain ⟨g, hfresh, hbundle⟩ := filled i hi
      rw [keepShort i hs] at hfresh hbundle
      have hres : bundle A i \ {g} = B i := by
        rw [hbundle, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hfresh]
      refine ⟨?_, ?_, comparisonsOfShortResidual v i (score i) (B i) (bundle A i) {g}
        (by rw [hbundle]; simp [CanDelete]) hres (hinterval i) (by omega) hShort.2.1 hShort.2.2⟩
      · rw [hbundle, Finset.card_insert_of_notMem hfresh]
        omega
      · simpa only [hbundle] using insert_intervals g (hinterval i)
    · have hbundle := unchanged i hi
      rcases hcase i with hs | hf
      · have hsSize := hs.1
        have hsMem : i ∈ short := by simp [short, hsSize]
        rw [keepShort i hsMem] at hbundle
        have hnotLow : (B i).card ≠ q - 2 := fun heq => hi (lowFill (by simp [low, heq]))
        exact ⟨Or.inl (by rw [hbundle]; omega),
          hbundle.symm ▸ widen (hinterval i),
          comparisonsOfShortResidual v i (score i) (B i) (bundle A i) ∅
            (by simp [CanDelete]) (by simp [hbundle]) (hinterval i) (by omega) hs.2.1 hs.2.2⟩
      · by_cases ht : i ∈ trim
        · have hEq : (B i).card = q := by simpa [high] using trimHigh ht
          simp only [trimmed, dite_eq_left ht] at hbundle
          rw [hbundle]
          refine ⟨Or.inl ?_, widen (cutIntervals ⟨i, ht⟩), cutComparisons ⟨i, ht⟩⟩
          rw [Finset.card_erase_of_mem (cutMem ⟨i, ht⟩), hEq]
        · simp only [trimmed, dite_eq_right ht] at hbundle
          rw [hbundle]
          have hfSize := hf.1
          exact ⟨by omega, widen (hinterval i), hf.2.1⟩
  refine ⟨A, balanced_of_completed_sizes A hq hd stock (fun i => (rows i).1),
    fun i => (rows i).2.1, ?_⟩
  intro i j
  obtain ⟨own, hOwn, ownValue⟩ := (rows i).2.2.2
  obtain ⟨other, hOther, otherValue⟩ := (rows j).2.2.1 i
  exact ⟨own, other, hOwn.1, hOther.1,
    mem_nonadaptiveWitnessQueries.mpr ⟨hOwn.2.1, by have := hOwn.2.2; omega⟩,
    mem_nonadaptiveWitnessQueries.mpr ⟨hOther.2.1, by have := hOther.2.2; omega⟩,
    otherValue.trans ((hfavorite i j).trans ownValue)⟩

end FairDivision.BF.Addendum.ItemsThreeFiniteCompletion
