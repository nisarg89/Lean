import BalancedFairDivision.Addendum.CommonQueryLower
import FairDivision.Finite.ProjectedAllocation

/-! The common OR hard family for `n < m < 2 * n`. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

/-- The common valuation is one exactly when the bundle contains a marked item. -/
def densePairValue {m : ℕ} (hidden B : Finset (Fin m)) : ℝ :=
  hiddenThresholdValue hidden 1 B

theorem densePairValue_eq {m : ℕ} (hidden B : Finset (Fin m)) :
    densePairValue hidden B = if (B ∩ hidden).Nonempty then 1 else 0 := by
  classical
  simp only [densePairValue, hiddenThresholdValue, ← Finset.card_pos]
  rfl

/-- With `n` marks, EF11 is equivalent to exactly one mark per bundle. -/
theorem densePair_isEF11_iff {n m : ℕ} (A : Allocation n m)
    (hidden : Finset (Fin m)) (hcard : hidden.card = n) :
    IsEF11 (fun _ => densePairValue hidden) A ↔
      ∀ i, (bundle A i ∩ hidden).card = 1 := by
  exact hiddenThreshold_isEF11_iff A hidden (by simpa using hcard)

open scoped Classical in
/-- For a fixed balanced output on `n + b` items, exactly `2 ^ b` hidden sets are fair. -/
theorem card_densePair_fair {n b : ℕ} (A : Allocation n (n + b))
    (hb : 0 < b) (hbn : b < n) (hbal : IsBalanced A) :
    (((Finset.univ : Finset (Fin (n + b))).powersetCard n).filter fun hidden =>
      IsEF11 (fun _ => densePairValue hidden) A).card = 2 ^ b := by
  classical
  have hn : 0 < n := hb.trans hbn
  have floorSize : (n + b) / n = 1 := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le hn).mpr (by simp)
  have sizes (i : Fin n) : (bundle A i).card = 1 ∨ (bundle A i).card = 2 := by
    rcases hbal i with hlo | hhi
    · exact Or.inl (hlo.trans floorSize)
    · simp only [upperSize, floorSize] at hhi
      split at hhi
      · exact Or.inl hhi
      · exact Or.inr hhi
  let pairs := (Finset.univ : Finset (Fin n)).filter fun i => (bundle A i).card = 2
  have size_eq (i : Fin n) : (bundle A i).card = 1 + (if i ∈ pairs then 1 else 0) := by
    rcases sizes i with h | h <;> simp [pairs, h]
  have pairCount : pairs.card = b := by
    have total := sum_bundle_card A
    simp only [size_eq, Finset.sum_add_distrib] at total
    have indicators : (∑ i : Fin n, if i ∈ pairs then 1 else 0) = pairs.card := by
      rw [← Finset.sum_filter]
      simp
    simpa [indicators] using total
  calc
    _ = ∏ i : Fin n, (bundle A i).card := by
      have count := card_hiddenThreshold_fair A (Finset.univ : Finset (Fin (n + b))) 1
      simp only [Nat.mul_one, Finset.univ_inter, Nat.choose_one_right] at count
      exact (congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)).trans count
    _ = ∏ i : Fin n, (if i ∈ pairs then 2 else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases sizes i with h | h <;> simp [pairs, h]
    _ = 2 ^ b := by
      rw [← Finset.prod_filter]
      simp [pairCount]

open scoped Classical in
/-- A padded one-bit transcript of length `queries` permits at most `2 ^ queries * 2 ^ b`
balanced and EF11 successes on the dense OR family. -/
theorem card_densePair_successes_le {n b queries : ℕ} (hb : 0 < b) (hbn : b < n)
    (transcript : Finset (Fin (n + b)) → Fin queries → Bool)
    (output : (Fin queries → Bool) → {A : Allocation n (n + b) // IsBalanced A}) :
    (((Finset.univ : Finset (Fin (n + b))).powersetCard n).filter fun hidden =>
      IsEF11 (fun _ => densePairValue hidden) (output (transcript hidden)).val).card ≤
      2 ^ queries * 2 ^ b := by
  exact card_successes_le_two_pow_mul
    ((Finset.univ : Finset (Fin (n + b))).powersetCard n) (bound := 2 ^ b) transcript output
    (fun hidden A => IsEF11 (fun _ => densePairValue hidden) A.val)
    (fun A => (card_densePair_fair A.val hb hbn A.property).le)


end FairDivision.BF.Addendum
