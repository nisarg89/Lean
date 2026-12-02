import BalancedFairDivision.Addendum.IdenticalHeadlineOverlapDomain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-! Sum-q property of the identical-data overlap domain `X₀` (TeX proof, "Every `x ∈ X₀` has
coordinate sum `q`"). For a two-interval piece of total length `m/n`, the real overlaps with the
unit cells add up to the piece length, and the dummy coordinate `d/n` with `d = nq − m` makes the
total `q = ⌈m/n⌉`. The lemma assumes `0 < n`, as in the TeX case `n ≥ 2`. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalHeadlineOverlapSumQ

open FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints
open BalancedFairDivision.Addendum.IdenticalHeadlineOverlapDomain

/-- The clamped cell overlap of `[0, p]` with cells `0, …, k-1` sums to `min p k`. -/
theorem sum_clipCell_range (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
    ∑ g ∈ Finset.range k, clipCell (g : ℝ) p = min p k := by
  induction k with
  | zero => rw [Finset.sum_range_zero, Nat.cast_zero, min_eq_right hp]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk : clipCell (k : ℝ) p = max 0 (min 1 (p - k)) := rfl
    rcases le_total p k with h | h
    · have hc : clipCell (k : ℝ) p = 0 := by
        rw [hk]
        exact max_eq_left (min_le_of_right_le (by linarith))
      rw [hc, add_zero, min_eq_left h, min_eq_left (by push_cast; linarith)]
    · rcases le_total ((k : ℝ) + 1) p with h' | h'
      · have hc : clipCell (k : ℝ) p = 1 := by
          rw [hk, min_eq_left (by linarith : p - k ≥ 1)]
          exact max_eq_right zero_le_one
        rw [hc, min_eq_right h, min_eq_right (by push_cast; linarith)]
        push_cast
        ring
      · have hc : clipCell (k : ℝ) p = p - k := by
          rw [hk, min_eq_right (by linarith : p - k ≤ 1)]
          exact max_eq_right (by linarith)
        rw [hc, min_eq_right h, min_eq_left (by push_cast; linarith)]
        ring

/-- The overlaps of a segment `[l, r] ⊆ [0, m]` with the `m` unit cells sum to its length. -/
theorem sum_cellOverlap_fin (m : ℕ) (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ m) :
    ∑ g : Fin m, cellOverlap (g.val : ℝ) l r = r - l := by
  unfold cellOverlap
  rw [Finset.sum_sub_distrib]
  have hr0 : 0 ≤ r := hl.trans hlr
  have hgr := Fin.sum_univ_eq_sum_range (fun g : ℕ => clipCell (g : ℝ) r) m
  have hgl := Fin.sum_univ_eq_sum_range (fun g : ℕ => clipCell (g : ℝ) l) m
  rw [hgr, hgl, sum_clipCell_range r hr0 m, sum_clipCell_range l hl m,
    min_eq_left hr, min_eq_left (hlr.trans hr)]

/-- The total of the piece overlaps: the real part of a two-interval piece sums to its length. -/
theorem sum_twoIntervalOverlap (m : ℕ) (l₁ r₁ l₂ r₂ : ℝ) (h₁ : 0 ≤ l₁) (h₁' : l₁ ≤ r₁)
    (h₂ : r₁ ≤ l₂) (h₃ : l₂ ≤ r₂) (h₄ : r₂ ≤ m) :
    ∑ g : Fin m, twoIntervalOverlap l₁ r₁ l₂ r₂ g = (r₁ - l₁) + (r₂ - l₂) := by
  unfold twoIntervalOverlap
  rw [Finset.sum_add_distrib, sum_cellOverlap_fin m l₁ r₁ h₁ h₁' (h₂.trans (h₃.trans h₄)),
    sum_cellOverlap_fin m l₂ r₂ (h₁.trans (h₁'.trans h₂)) h₃ h₄]

/-- The rounded quotient dominates: `m ≤ n · ⌈m/n⌉` for `0 < n`. -/
theorem le_mul_ceilQuot (m n : ℕ) (hn : 0 < n) : m ≤ n * ceilQuot m n := by
  unfold ceilQuot
  have h1 := Nat.div_add_mod (m + n - 1) n
  have h2 := Nat.mod_lt (m + n - 1) hn
  generalize (m + n - 1) / n = q at h1 ⊢
  generalize (m + n - 1) % n = r at h1 h2
  generalize n * q = P at h1 ⊢
  omega

/-- Every overlap vector in the identical-data domain `X₀` has coordinate sum `q = ⌈m/n⌉`. -/
theorem overlapDomain_sum_eq_ceilQuot (m n : ℕ) (hn : 0 < n) {x : Option (Fin m) → ℝ}
    (hx : x ∈ overlapDomain m n) : ∑ g, x g = (ceilQuot m n : ℝ) := by
  obtain ⟨l₁, r₁, l₂, r₂, ⟨h₁, h₁', h₂, h₃, h₄, hlen⟩, rfl⟩ := hx
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Fintype.sum_option]
  change dummyValue m n + ∑ g : Fin m, twoIntervalOverlap l₁ r₁ l₂ r₂ g = _
  rw [sum_twoIntervalOverlap m l₁ r₁ l₂ r₂ h₁ h₁' h₂ h₃ h₄, hlen]
  unfold dummyValue
  rw [Nat.cast_sub (le_mul_ceilQuot m n hn), Nat.cast_mul, ← add_div, sub_add_cancel,
    mul_div_cancel_left₀ _ hn']


end BalancedFairDivision.Addendum.IdenticalHeadlineOverlapSumQ
