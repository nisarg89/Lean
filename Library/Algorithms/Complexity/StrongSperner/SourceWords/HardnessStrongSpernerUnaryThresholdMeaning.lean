import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdCircuit

/-!
# Meaning of the polynomial unary threshold table

For every input prefix `k`, threshold `r` is true exactly when at least
`r` of its first `k` bits are one. The count is defined recursively to
match the table's row recurrence. In particular, the last row computes
all threshold bits of the complete unary word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Number of one bits in the first `k` input positions, with a proof
that the prefix lies inside the word. -/
def unaryPrefixCount {M : ℕ}
    (x : Fin M → Bool) : (k : ℕ) → k ≤ M → ℕ
  | 0, _ => 0
  | k + 1, hk =>
      unaryPrefixCount x k (by omega) +
        if x (⟨k, by omega⟩ : Fin M) then 1 else 0

/-- A prefix contains no more one bits than its length. -/
theorem unaryPrefixCount_le {M : ℕ}
    (x : Fin M → Bool) (k : ℕ) (hk : k ≤ M) :
    unaryPrefixCount x k hk ≤ k := by
  induction k with
  | zero => simp [unaryPrefixCount]
  | succ k ih =>
      have hprev : k ≤ M := by omega
      have hrec := ih hprev
      simp only [unaryPrefixCount]
      split_ifs <;> omega

/-- The Boolean recurrence implemented by an interior table cell. -/
theorem unaryThreshold_bool_recurrence
    (count threshold : ℕ) (hpositive : 0 < threshold)
    (bit : Bool) :
    decide (threshold ≤ count + if bit then 1 else 0) =
      (decide (threshold ≤ count) ||
        (decide (threshold - 1 ≤ count) && bit)) := by
  cases bit <;>
    by_cases h1 : threshold ≤ count <;>
    by_cases h2 : threshold - 1 ≤ count <;>
    by_cases h3 : threshold ≤ count + 1 <;>
    simp [h1, h2, h3] <;> omega

/-- The input gate at address `j` returns exactly input bit `j`. -/
theorem unaryThresholdCircuit_input_eval
    {M : ℕ} (x : Fin M → Bool) (j : Fin M) :
    (unaryThresholdCircuit M).evalGate x
      (unaryThresholdInputGate j) = x j := by
  simp [FairDivision.FE.BoolCircuit.evalGate,
    unaryThresholdCircuit, unaryThresholdInputGate,
    unaryThresholdGateCode]

/-- The first row of the table contains the true zero threshold and
false positive thresholds, independent of the input word. -/
theorem unaryThresholdCircuit_zero_row
    {M : ℕ} (x : Fin M → Bool) (r : Fin (M + 1)) :
    (unaryThresholdCircuit M).evalGate x
      (unaryThresholdBitGate (⟨0, by omega⟩ : Fin (M + 1)) r) =
      decide (r.val = 0) := by
  simp [FairDivision.FE.BoolCircuit.evalGate,
    unaryThresholdCircuit, unaryThresholdBitGate,
    unaryThresholdCellGate, unaryThresholdGateCode,
    unaryThresholdCellCode]

/-- The zero-threshold cell is true in every nonempty prefix. -/
theorem unaryThresholdCircuit_zero_threshold
    {M : ℕ} (x : Fin M → Bool)
    (k : Fin (M + 1)) (hk : 0 < k.val) :
    (unaryThresholdCircuit M).evalGate x
      (unaryThresholdBitGate k (⟨0, by omega⟩ : Fin (M + 1))) =
      true := by
  simp [FairDivision.FE.BoolCircuit.evalGate,
    unaryThresholdCircuit, unaryThresholdBitGate,
    unaryThresholdCellGate, unaryThresholdGateCode,
    unaryThresholdCellCode, Nat.ne_of_gt hk]

/-- A threshold exceeding its input prefix is false. -/
theorem unaryThresholdCircuit_outside_prefix
    {M : ℕ} (x : Fin M → Bool)
    (k r : Fin (M + 1)) (hlarge : k.val < r.val) :
    (unaryThresholdCircuit M).evalGate x
      (unaryThresholdBitGate k r) = false := by
  rw [FairDivision.FE.BoolCircuit.evalGate]
  by_cases hk : k.val = 0
  · have hr : r.val ≠ 0 := by omega
    have hkFin : k = 0 := Fin.ext hk
    have hrFin : r ≠ 0 := by intro h; exact hr (congrArg Fin.val h)
    simp [unaryThresholdCircuit, unaryThresholdBitGate,
      unaryThresholdCellGate, unaryThresholdGateCode,
      unaryThresholdCellCode, hkFin, hrFin]
  · have hr : r.val ≠ 0 := by omega
    have hkFin : k ≠ 0 := by intro h; exact hk (congrArg Fin.val h)
    have hrFin : r ≠ 0 := by intro h; exact hr (congrArg Fin.val h)
    have hlargeFin : k < r := hlarge
    simp [unaryThresholdCircuit, unaryThresholdBitGate,
      unaryThresholdCellGate, unaryThresholdGateCode,
      unaryThresholdCellCode, hkFin, hrFin, hlargeFin]

/-- The interior cell's actual AND/OR gates implement the one-bit
threshold recurrence from the preceding row. -/
theorem unaryThresholdCircuit_interior_step
    {M : ℕ} (x : Fin M → Bool)
    (k r : Fin (M + 1))
    (hk : 0 < k.val) (hr : 0 < r.val)
    (hrk : r.val ≤ k.val) :
    (unaryThresholdCircuit M).evalGate x
      (unaryThresholdBitGate k r) =
    ((unaryThresholdCircuit M).evalGate x
      (unaryThresholdBitGate
        (⟨k.val - 1, by omega⟩ : Fin (M + 1)) r) ||
      ((unaryThresholdCircuit M).evalGate x
        (unaryThresholdBitGate
          (⟨k.val - 1, by omega⟩ : Fin (M + 1))
          (⟨r.val - 1, by omega⟩ : Fin (M + 1))) &&
        x (⟨k.val - 1, by omega⟩ : Fin M))) := by
  have hneK : k.val ≠ 0 := Nat.ne_of_gt hk
  have hneR : r.val ≠ 0 := Nat.ne_of_gt hr
  have hnotLarge : ¬ k.val < r.val := by omega
  have hneKFin : k ≠ 0 := by intro h; exact hneK (congrArg Fin.val h)
  have hneRFin : r ≠ 0 := by intro h; exact hneR (congrArg Fin.val h)
  have hnotLargeFin : ¬ k < r := not_lt.mpr hrk
  have hOrGate : (unaryThresholdCircuit M).gate (unaryThresholdBitGate k r) =
      .disj (unaryThresholdBitGate
        (⟨k.val - 1, by omega⟩ : Fin (M + 1)) r)
        (unaryThresholdCellGate k r 0) := by
    simp [unaryThresholdCircuit, unaryThresholdBitGate,
      unaryThresholdCellGate, unaryThresholdGateCode,
      unaryThresholdCellCode, hneK, hneR, hnotLarge, hneKFin, hneRFin, hnotLargeFin]
  have hAndGate : (unaryThresholdCircuit M).gate (unaryThresholdCellGate k r 0) =
      .conj (unaryThresholdBitGate
        (⟨k.val - 1, by omega⟩ : Fin (M + 1))
        (⟨r.val - 1, by omega⟩ : Fin (M + 1)))
        (unaryThresholdInputGate (⟨k.val - 1, by omega⟩ : Fin M)) := by
    simp [unaryThresholdCircuit, unaryThresholdCellGate,
      unaryThresholdGateCode, unaryThresholdCellCode, hneK, hneR, hnotLarge, hneKFin, hneRFin, hnotLargeFin]
  have htop := unaryThresholdCircuit_wellScoped M (unaryThresholdBitGate k r)
  have hand := unaryThresholdCircuit_wellScoped M (unaryThresholdCellGate k r 0)
  simp only [hOrGate, FairDivision.FE.BoolGate.WellScoped] at htop
  simp only [hAndGate, FairDivision.FE.BoolGate.WellScoped] at hand
  have hAnd : (unaryThresholdCircuit M).evalGate x (unaryThresholdCellGate k r 0) =
      ((unaryThresholdCircuit M).evalGate x
        (unaryThresholdBitGate
          (⟨k.val - 1, by omega⟩ : Fin (M + 1))
          (⟨r.val - 1, by omega⟩ : Fin (M + 1))) &&
        x (⟨k.val - 1, by omega⟩ : Fin M)) := by
    rw [FairDivision.FE.BoolCircuit.evalGate, hAndGate]
    simp only [hand.1, hand.2, ↓reduceDIte, ↓reduceIte]
    rw [unaryThresholdCircuit_input_eval]
  rw [FairDivision.FE.BoolCircuit.evalGate, hOrGate]
  simp only [htop.1, htop.2, ↓reduceDIte, ↓reduceIte]
  rw [hAnd]

/-- The materialized table bit agrees with the mathematical threshold
of the recursive prefix count. -/
theorem unaryThresholdCircuit_bit_meaning
    {M : ℕ} (x : Fin M → Bool) :
    ∀ k r : Fin (M + 1),
      (unaryThresholdCircuit M).evalGate x
        (unaryThresholdBitGate k r) =
      decide (r.val ≤ unaryPrefixCount x k.val (by omega)) := by
  have hstrong : ∀ t : ℕ, ∀ k : Fin (M + 1), k.val = t →
      ∀ r : Fin (M + 1),
        (unaryThresholdCircuit M).evalGate x
          (unaryThresholdBitGate k r) =
        decide (r.val ≤ unaryPrefixCount x k.val (by omega)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro k hkt r
        by_cases hk : t = 0
        · have hk0 : k.val = 0 := by omega
          have heq : k = (0 : Fin (M + 1)) :=
            Fin.ext hk0
          subst k
          simpa [unaryPrefixCount] using
            (unaryThresholdCircuit_zero_row (M := M) x r)
        by_cases hr0 : r.val = 0
        · have hr : r = (0 : Fin (M + 1)) :=
            Fin.ext hr0
          subst r
          simpa using
            (unaryThresholdCircuit_zero_threshold (M := M) x k (by omega))
        by_cases hrlarge : k.val < r.val
        · rw [unaryThresholdCircuit_outside_prefix x k r hrlarge]
          have hle := unaryPrefixCount_le x k.val (by omega)
          have hfalse : ¬ r.val ≤ unaryPrefixCount x k.val (by omega) := by
            omega
          simp [hfalse]
        · have hkpos : 0 < k.val := by omega
          have hrpos : 0 < r.val := by omega
          have hrk : r.val ≤ k.val := by omega
          let prev : Fin (M + 1) := ⟨k.val - 1, by omega⟩
          let prevR : Fin (M + 1) := ⟨r.val - 1, by omega⟩
          have hprev : prev.val < t := by simp [prev]; omega
          rw [unaryThresholdCircuit_interior_step x k r
            hkpos hrpos hrk]
          rw [ih prev.val hprev prev rfl r]
          rw [ih prev.val hprev prev rfl prevR]
          have hCount : unaryPrefixCount x k.val (by omega) =
              unaryPrefixCount x (k.val - 1) (by omega) +
                (if x (⟨k.val - 1, by omega⟩ : Fin M) then 1 else 0) := by
            cases k using Fin.cases with
            | zero => simp at hkpos
            | succ j => rfl
          rw [hCount]
          exact (unaryThreshold_bool_recurrence
            (unaryPrefixCount x (k.val - 1) (by omega))
            r.val hrpos
            (x (⟨k.val - 1, by omega⟩ : Fin M))).symm
  intro k r
  exact hstrong k.val k rfl r

end FairDivision.FE.Hardness
