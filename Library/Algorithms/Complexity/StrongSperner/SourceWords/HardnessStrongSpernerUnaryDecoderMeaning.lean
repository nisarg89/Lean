import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderScope

/-!
# Meaning of the finite unary-to-binary decoder

The threshold prefix preserves its original evaluation. The next
region is a one-hot exact count. Each output chain ORs the binary bit
of every exact count seen so far. At the final count it is precisely
the field of the grid coordinate `max 1 count - 1`.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

-- Extended rewriting below permits the definitionally equal Fin index
-- aliases on the two sides of the prefix embedding.

/-- Threshold-prefix gate values are unchanged in the larger decoder. -/
theorem unaryDecoder_threshold_eval
    {M : ℕ} (hM : 2 ≤ M)
    (x : Fin M → Bool)
    (g : Fin (unaryDecoderThresholdGates M)) :
    (unaryDecoderCircuit M hM).evalGate x
      (unaryDecoderThresholdGate g) =
    (unaryThresholdCircuit M).evalGate x g := by
  exact FairDivision.FE.BoolCircuit.evalGate_prefixExtension
    (unaryThresholdCircuit M) (unaryDecoderCircuit M hM)
    unaryDecoderThresholdGate
    (by
      intro a b hab
      change a.val < b.val
      exact hab)
    (unaryThresholdCircuit_wellScoped M)
    (unaryDecoder_threshold_gate hM) x g

/-- The first exact-count gate negates the next threshold, except at
the last count where the out-of-range threshold is false. -/
theorem unaryDecoder_exact_complement_eval
    {M : ℕ} (hM : 2 ≤ M)
    (x : Fin M → Bool) (count : Fin (M + 1)) :
    (unaryDecoderCircuit M hM).evalGate x
      (unaryDecoderExactGate count 0) =
    !(unaryThresholdAt ((unaryThresholdCircuit M).eval x)
      (count.val + 1)) := by
  by_cases hlast : count.val = M
  · have hGate : (unaryDecoderCircuit M hM).gate
        (unaryDecoderExactGate count 0) = .constant true := by
      simp only [unaryDecoderCircuit, unaryDecoderExactGate,
        Equiv.symm_apply_apply, Fin.val_zero, hlast, ↓reduceDIte]
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    have hout : ¬ count.val + 1 < M + 1 := by omega
    simp [unaryThresholdAt, hout]
  · have hnext : count.val + 1 < M + 1 := by omega
    let next : Fin (M + 1) := ⟨count.val + 1, hnext⟩
    have hGate : (unaryDecoderCircuit M hM).gate
        (unaryDecoderExactGate count 0) =
        .negate (unaryDecoderThresholdGate
          (unaryThresholdBitGate (⟨M, by omega⟩ : Fin (M + 1)) next)) := by
      simp only [unaryDecoderCircuit, unaryDecoderExactGate,
        Equiv.symm_apply_apply, Fin.val_zero, hlast, ↓reduceDIte, next]
    have hback := unaryDecoder_threshold_before_exact
      (unaryThresholdBitGate (⟨M, by omega⟩ : Fin (M + 1)) next) count (0 : Fin 2)
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hback, ↓reduceDIte]
    erw [unaryDecoder_threshold_eval hM x]
    change (!((unaryThresholdCircuit M).eval x next)) = _
    simp only [unaryThresholdAt, hnext, ↓reduceDIte, next]

/-- The second exact-count gate has the intended one-hot meaning. -/
theorem unaryDecoder_exact_eval
    {M : ℕ} (hM : 2 ≤ M)
    (x : Fin M → Bool) (count : Fin (M + 1)) :
    (unaryDecoderCircuit M hM).evalGate x
      (unaryDecoderExactGate count 1) =
    unaryThresholdExact ((unaryThresholdCircuit M).eval x) count := by
  have hleft := unaryDecoder_threshold_before_exact
    (unaryThresholdBitGate (⟨M, by omega⟩ : Fin (M + 1)) count) count (1 : Fin 2)
  have hright := unaryDecoder_exact_zero_before_one count
  have hGate : (unaryDecoderCircuit M hM).gate (unaryDecoderExactGate count 1) =
      .conj (unaryDecoderThresholdGate
        (unaryThresholdBitGate (⟨M, by omega⟩ : Fin (M + 1)) count))
        (unaryDecoderExactGate count 0) := by
    simp only [unaryDecoderCircuit, unaryDecoderExactGate,
      Equiv.symm_apply_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceDIte]
  rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
  simp only [hleft, hright, ↓reduceDIte]
  erw [unaryDecoder_threshold_eval hM x, unaryDecoder_exact_complement_eval hM x]
  change ((unaryThresholdCircuit M).eval x count &&
    !(unaryThresholdAt ((unaryThresholdCircuit M).eval x) (count.val + 1))) = _
  simp only [unaryThresholdExact, unaryThresholdAt, count.isLt, ↓reduceDIte]

/-- In the actual decoder, exactly the attained unary count's
one-hot gate is true. -/
theorem unaryDecoder_exact_count_eval
    {M : ℕ} (hM : 2 ≤ M)
    (x : Fin M → Bool) (count : Fin (M + 1)) :
    (unaryDecoderCircuit M hM).evalGate x
      (unaryDecoderExactGate count 1) =
    decide
      (count.val = unaryOneCount (fun j => pureBit (x j))) := by
  rw [unaryDecoder_exact_eval]
  exact unaryThresholdCircuit_exact_meaning x count

/-- The output chain at count zero consists of that count's binary
bit when the exact-zero indicator is true. -/
theorem unaryDecoder_output_zero_eval
    {M : ℕ} (hM : 2 ≤ M)
    (x : Fin M → Bool)
    (bit : Fin (Nat.size M)) :
    (unaryDecoderCircuit M hM).evalGate x
      (unaryDecoderOutputGate bit
        (⟨0, by omega⟩ : Fin (M + 1))) =
    (decide
      (0 = unaryOneCount (fun j => pureBit (x j))) &&
      unaryDecoderCountBit hM
        (⟨0, by omega⟩ : Fin (M + 1)) bit) := by
  let zero : Fin (M + 1) := 0
  change (unaryDecoderCircuit M hM).evalGate x (unaryDecoderOutputGate bit zero) =
    (decide (0 = unaryOneCount (fun j => pureBit (x j))) &&
      unaryDecoderCountBit hM zero bit)
  have hz : zero.val = 0 := rfl
  by_cases hbit : unaryDecoderCountBit hM zero bit = true
  · have hGate : (unaryDecoderCircuit M hM).gate (unaryDecoderOutputGate bit zero) =
        .disj (unaryDecoderExactGate zero 1) (unaryDecoderExactGate zero 1) := by
      simp only [unaryDecoderCircuit, unaryDecoderOutputGate,
        Equiv.symm_apply_apply, hz, hbit, ↓reduceDIte, ↓reduceIte]
    have hback := unaryDecoder_exact_before_output zero (1 : Fin 2) bit zero
    change (unaryDecoderCircuit M hM).evalGate x (unaryDecoderOutputGate bit zero) = _
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hback, ↓reduceDIte, Bool.or_self]
    rw [unaryDecoder_exact_count_eval hM x]
    simp only [hbit, Bool.and_true, hz]
  · have hfalse : unaryDecoderCountBit hM zero bit = false := Bool.eq_false_iff.mpr hbit
    have hGate : (unaryDecoderCircuit M hM).gate (unaryDecoderOutputGate bit zero) =
        .constant false := by
      simp [unaryDecoderCircuit, unaryDecoderOutputGate, hz, hfalse, zero]
    change (unaryDecoderCircuit M hM).evalGate x (unaryDecoderOutputGate bit zero) = _
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hfalse, Bool.and_false]

/-- A positive-count output gate appends exactly one one-hot bit to
its predecessor's OR chain. -/
theorem unaryDecoder_output_step
    {M : ℕ} (hM : 2 ≤ M)
    (x : Fin M → Bool)
    (bit : Fin (Nat.size M))
    (count : Fin (M + 1)) (hpositive : 0 < count.val) :
    (unaryDecoderCircuit M hM).evalGate x
      (unaryDecoderOutputGate bit count) =
    ((unaryDecoderCircuit M hM).evalGate x
      (unaryDecoderOutputGate bit
        (⟨count.val - 1, by omega⟩ : Fin (M + 1))) ||
      (decide
        (count.val = unaryOneCount (fun j => pureBit (x j))) &&
        unaryDecoderCountBit hM count bit)) := by
  let previous : Fin (M + 1) := ⟨count.val - 1, by omega⟩
  change (unaryDecoderCircuit M hM).evalGate x (unaryDecoderOutputGate bit count) =
    ((unaryDecoderCircuit M hM).evalGate x (unaryDecoderOutputGate bit previous) ||
      (decide (count.val = unaryOneCount (fun j => pureBit (x j))) &&
        unaryDecoderCountBit hM count bit))
  have hprev : previous.val < count.val := Nat.sub_lt hpositive (by decide)
  have hback := unaryDecoder_output_previous bit previous count hprev
  have hzero : count.val ≠ 0 := Nat.ne_of_gt hpositive
  by_cases hbit : unaryDecoderCountBit hM count bit = true
  · have hGate : (unaryDecoderCircuit M hM).gate (unaryDecoderOutputGate bit count) =
        .disj (unaryDecoderOutputGate bit previous) (unaryDecoderExactGate count 1) := by
      simp only [unaryDecoderCircuit, unaryDecoderOutputGate,
        Equiv.symm_apply_apply, hzero, hbit, ↓reduceDIte, ↓reduceIte, previous]
    have hexact := unaryDecoder_exact_before_output count (1 : Fin 2) bit count
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hback, hexact, ↓reduceDIte]
    rw [unaryDecoder_exact_count_eval hM x]
    simp only [hbit, Bool.and_true]
  · have hfalse : unaryDecoderCountBit hM count bit = false := Bool.eq_false_iff.mpr hbit
    have hGate : (unaryDecoderCircuit M hM).gate (unaryDecoderOutputGate bit count) =
        .disj (unaryDecoderOutputGate bit previous) (unaryDecoderOutputGate bit previous) := by
      simp only [unaryDecoderCircuit, unaryDecoderOutputGate,
        Equiv.symm_apply_apply, hzero, hfalse, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, previous]
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hback, ↓reduceDIte, Bool.or_self, hfalse, Bool.and_false, Bool.or_false]

/-- The OR chain has selected the attained count's coordinate bit
exactly when that count lies in the processed prefix. -/
theorem unaryDecoder_output_prefix_meaning
    {M : ℕ} (hM : 2 ≤ M)
    (x : Fin M → Bool)
    (bit : Fin (Nat.size M)) :
    ∀ r : Fin (M + 1),
      (unaryDecoderCircuit M hM).evalGate x
        (unaryDecoderOutputGate bit r) =
      if unaryOneCount (fun j => pureBit (x j)) ≤ r.val then
        unaryDecoderCountBit hM
          (⟨unaryOneCount (fun j => pureBit (x j)), by
            have hc : unaryOneCount
                (fun j => pureBit (x j)) ≤ M := by
              unfold unaryOneCount
              simpa using Finset.card_filter_le
                (Finset.univ : Finset (Fin M))
                (fun j => pureBit (x j) = PureValue.one)
            omega⟩ : Fin (M + 1)) bit
      else false := by
  have hstrong : ∀ t : ℕ, ∀ r : Fin (M + 1), r.val = t →
      (unaryDecoderCircuit M hM).evalGate x
        (unaryDecoderOutputGate bit r) =
      if unaryOneCount (fun j => pureBit (x j)) ≤ r.val then
        unaryDecoderCountBit hM
          (⟨unaryOneCount (fun j => pureBit (x j)), by
            have hc : unaryOneCount
                (fun j => pureBit (x j)) ≤ M := by
              unfold unaryOneCount
              simpa using Finset.card_filter_le
                (Finset.univ : Finset (Fin M))
                (fun j => pureBit (x j) = PureValue.one)
            omega⟩ : Fin (M + 1)) bit
      else false := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro r hrt
        by_cases hzero : r.val = 0
        · have hr : r = (0 : Fin (M + 1)) := Fin.ext hzero
          subst r
          erw [unaryDecoder_output_zero_eval]
          by_cases hc : unaryOneCount (fun j => pureBit (x j)) = 0
          · simp [hc]
          · have hnotle : ¬ unaryOneCount (fun j => pureBit (x j)) ≤ 0 := by omega
            have hnotEq : ¬ 0 = unaryOneCount (fun j => pureBit (x j)) := Ne.symm hc
            simp [hnotle, hnotEq]
        · erw [unaryDecoder_output_step hM x bit r (by omega)]
          let prev : Fin (M + 1) := ⟨r.val - 1, by omega⟩
          have hprev : prev.val < t := by simp [prev]; omega
          rw [ih prev.val hprev prev rfl]
          by_cases hless : unaryOneCount
              (fun j => pureBit (x j)) < r.val
          · have hbefore : unaryOneCount
                (fun j => pureBit (x j)) ≤ r.val - 1 := by
              omega
            have hne : r.val ≠ unaryOneCount (fun j => pureBit (x j)) := by omega
            simp [prev, hless.le, hbefore, hne]
          · by_cases heq : unaryOneCount
              (fun j => pureBit (x j)) = r.val
            · have hnotPrev : ¬ r.val ≤ r.val - 1 := by omega
              simp [prev, heq, hnotPrev]
            · have hgreater : r.val < unaryOneCount
                  (fun j => pureBit (x j)) := by omega
              have hnotPrev : ¬ unaryOneCount (fun j => pureBit (x j)) ≤ r.val - 1 := by omega
              simp [prev, hnotPrev, show ¬ unaryOneCount
                (fun j => pureBit (x j)) ≤ r.val by omega,
                show ¬ r.val = unaryOneCount
                  (fun j => pureBit (x j)) by omega]
  intro r
  exact hstrong r.val r rfl

/-- The final output word is the binary encoding of the paper's
unary grid coordinate. -/
theorem unaryDecoderCircuit_eval
    {M : ℕ} (hM : 2 ≤ M)
    (x : Fin M → Bool)
    (bit : Fin (Nat.size M)) :
    (unaryDecoderCircuit M hM).eval x bit =
      (BitVec.ofNatLT
        (unaryBooleanGridCoord hM x).val
        (Nat.lt_trans (unaryBooleanGridCoord hM x).isLt
          (Nat.lt_size_self M))).getLsb bit := by
  have hcount : unaryOneCount
      (fun j => pureBit (x j)) ≤ M := by
    unfold unaryOneCount
    simpa using Finset.card_filter_le
      (Finset.univ : Finset (Fin M))
      (fun j => pureBit (x j) = PureValue.one)
  have hcoord :
      unaryDecoderCountCoord hM
        (⟨unaryOneCount (fun j => pureBit (x j)), by omega⟩ :
          Fin (M + 1)) = unaryBooleanGridCoord hM x := by
    apply Fin.ext
    rfl
  change (unaryDecoderCircuit M hM).evalGate x
    (unaryDecoderOutputGate bit (⟨M, by omega⟩ : Fin (M + 1))) = _
  have hfinal := unaryDecoder_output_prefix_meaning hM x bit
    (⟨M, by omega⟩ : Fin (M + 1))
  simpa [hcount, unaryDecoderCountBit, hcoord] using hfinal

end FairDivision.FE.Hardness
