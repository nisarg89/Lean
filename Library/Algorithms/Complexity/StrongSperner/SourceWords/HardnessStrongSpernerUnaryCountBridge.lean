import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdMeaning
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryPointBits

/-!
# The threshold table counts the manuscript's unary one bits

The recursive prefix count used in the gate-table proof is identified
with the finite-set count used by `unaryGridCoord`. This closes the
semantic gap between the actual Boolean threshold circuit and the
mathematical unary-coordinate definition.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Finite set of one bits among positions earlier than `k`. -/
def unaryPrefixOneSet {M : ℕ}
    (x : Fin M → Bool) (k : ℕ) : Finset (Fin M) :=
  Finset.univ.filter (fun j => j.val < k ∧ x j = true)

/-- A new prefix position adds one element exactly when its bit is one. -/
theorem unaryPrefixOneSet_succ
    {M : ℕ} (x : Fin M → Bool)
    (k : ℕ) (hk : k < M) :
    unaryPrefixOneSet x (k + 1) =
      if x (⟨k, hk⟩ : Fin M) then
        insert (⟨k, hk⟩ : Fin M) (unaryPrefixOneSet x k)
      else unaryPrefixOneSet x k := by
  ext j
  by_cases hsame : j = (⟨k, hk⟩ : Fin M)
  · subst j
    by_cases hbit : x (⟨k, hk⟩ : Fin M) = true <;>
      simp [unaryPrefixOneSet, hbit]
  · have hne : j.val ≠ k := by
      intro heq
      apply hsame
      exact Fin.ext heq
    have hequiv : j.val ≤ k ↔ j.val < k := by omega
    by_cases hbit : x (⟨k, hk⟩ : Fin M) = true <;>
      simp [unaryPrefixOneSet, hsame, hequiv, hbit]

/-- The new position cannot already occur in the old prefix set. -/
theorem unaryPrefixOneSet_new_not_mem
    {M : ℕ} (x : Fin M → Bool)
    (k : ℕ) (hk : k < M) :
    (⟨k, hk⟩ : Fin M) ∉ unaryPrefixOneSet x k := by
  simp [unaryPrefixOneSet]

/-- The recursive count used by the finite gate table equals the
cardinality of its concrete prefix set. -/
theorem unaryPrefixCount_eq_card
    {M : ℕ} (x : Fin M → Bool)
    (k : ℕ) (hk : k ≤ M) :
    unaryPrefixCount x k hk =
      (unaryPrefixOneSet x k).card := by
  induction k with
  | zero => simp [unaryPrefixCount, unaryPrefixOneSet]
  | succ k ih =>
      have hk' : k < M := by omega
      have hprev := ih (by omega : k ≤ M)
      rw [unaryPrefixOneSet_succ x k hk']
      simp only [unaryPrefixCount]
      by_cases hbit : x (⟨k, hk'⟩ : Fin M) = true
      · simp [hbit, Finset.card_insert_of_notMem
          (unaryPrefixOneSet_new_not_mem x k hk'), hprev]
      · have hfalse : x (⟨k, hk'⟩ : Fin M) = false := by
          cases h : x (⟨k, hk'⟩ : Fin M) <;> simp_all
        simp [hfalse, hprev]

/-- At full length the prefix set is exactly the manuscript's set of
one-valued unary digits. -/
theorem unaryPrefixCount_full_eq_unaryOneCount
    {M : ℕ} (x : Fin M → Bool) :
    unaryPrefixCount x M (by omega) =
      unaryOneCount (fun j => pureBit (x j)) := by
  rw [unaryPrefixCount_eq_card]
  unfold unaryOneCount
  congr 1
  ext j
  simp only [unaryPrefixOneSet, Finset.mem_filter, Finset.mem_univ, true_and,
    j.isLt]
  cases hbit : x j <;> simp [pureBit, hbit]

/-- Consequently, the table's last row determines every threshold of
the same unary one-count used by the grid-point decoder. -/
theorem unaryThresholdCircuit_output_meaning
    {M : ℕ} (x : Fin M → Bool) (r : Fin (M + 1)) :
    (unaryThresholdCircuit M).eval x r =
      decide (r.val ≤
        unaryOneCount (fun j => pureBit (x j))) := by
  change (unaryThresholdCircuit M).evalGate x
    (unaryThresholdBitGate (⟨M, by omega⟩ : Fin (M + 1)) r) = _
  have hbit := unaryThresholdCircuit_bit_meaning x
    (⟨M, by omega⟩ : Fin (M + 1)) r
  simpa only [unaryPrefixCount_full_eq_unaryOneCount x] using hbit

end FairDivision.FE.Hardness
