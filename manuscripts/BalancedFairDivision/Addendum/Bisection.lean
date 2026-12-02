import Mathlib.Data.Nat.Size

/-! The sign search used in the two-agent protocol. It does not assume monotonicity. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

/-- The maintained endpoints have different Boolean labels. Each nonterminal
step reads the midpoint label once. The second output counts these reads. -/
def bisectLabels (label : ℕ → Bool) : ℕ → ℕ → ℕ → (ℕ × ℕ) × ℕ
  | 0, l, u => ((l, u), 0)
  | k + 1, l, u =>
    if u ≤ l + 1 then ((l, u), 0) else
      let m := (l + u) / 2
      let result := if label m then bisectLabels label k l m
        else bisectLabels label k m u
      (result.1, result.2 + 1)

theorem bisectLabels_spec (label : ℕ → Bool) (k l u : ℕ)
    (hl : label l = false) (hu : label u = true) (hlu : l < u)
    (hwidth : u - l ≤ 2 ^ k) :
    let result := bisectLabels label k l u
    l ≤ result.1.1 ∧ result.1.2 ≤ u ∧ result.1.2 = result.1.1 + 1 ∧
      label result.1.1 = false ∧ label result.1.2 = true ∧ result.2 ≤ k := by
  induction k generalizing l u with
  | zero =>
    simp only [Nat.pow_zero] at hwidth
    simp only [bisectLabels]
    exact ⟨Nat.le_refl _, Nat.le_refl _, by omega, hl, hu, Nat.le_refl _⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hwidth
    by_cases hadj : u ≤ l + 1
    · simp only [bisectLabels, ite_eq_left hadj]
      exact ⟨Nat.le_refl _, Nat.le_refl _, by omega, hl, hu, Nat.zero_le _⟩
    · let m := (l + u) / 2
      have hlm : l < m := by dsimp [m]; omega
      have hmu : m < u := by dsimp [m]; omega
      have hleft : m - l ≤ 2 ^ k := by dsimp [m]; omega
      have hright : u - m ≤ 2 ^ k := by dsimp [m]; omega
      simp only [bisectLabels, ite_eq_right hadj]
      change let result := if label m then bisectLabels label k l m
        else bisectLabels label k m u
      l ≤ result.1.1 ∧ result.1.2 ≤ u ∧ result.1.2 = result.1.1 + 1 ∧
        label result.1.1 = false ∧ label result.1.2 = true ∧ result.2 + 1 ≤ k + 1
      cases hm : label m
      · obtain ⟨ha, hb, hc, hd, he, hf⟩ := ih m u hm hu hmu hright
        simpa only [hm, Bool.false_eq_true, ite_false] using
          And.intro (Nat.le_trans (Nat.le_of_lt hlm) ha) (And.intro hb (And.intro hc
            (And.intro hd (And.intro he (Nat.succ_le_succ hf)))))
      · obtain ⟨ha, hb, hc, hd, he, hf⟩ := ih l m hl hm hlm hleft
        simpa only [hm, ite_true] using
          And.intro ha (And.intro (Nat.le_trans hb (Nat.le_of_lt hmu))
            (And.intro hc (And.intro hd (And.intro he (Nat.succ_le_succ hf)))))

/-- With one initially known label at each endpoint, `u.size` midpoint
queries suffice. This is the bit length of the upper index. -/
theorem bisectLabels_from_zero (label : ℕ → Bool) (u : ℕ)
    (hl : label 0 = false) (hu : label u = true) (hp : 0 < u) :
    let result := bisectLabels label u.size 0 u
    result.1.2 ≤ u ∧ result.1.2 = result.1.1 + 1 ∧
      label result.1.1 = false ∧ label result.1.2 = true ∧ result.2 ≤ u.size := by
  obtain ⟨_, h⟩ := bisectLabels_spec label u.size 0 u hl hu hp
    (by simpa using Nat.le_of_lt (Nat.lt_size_self u))
  exact h

end FairDivision.BF.Addendum
