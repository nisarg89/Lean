import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryCountBridge

/-!
# Exact unary counts from adjacent threshold bits

The polynomial threshold table yields all predicates `count ≥ r`.
Taking each threshold and negating the next identifies exactly one
count. This one-hot representation is used by the later finite OR
network that emits the binary grid-coordinate fields.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Read a threshold by a natural index, returning false beyond the
last table column. -/
def unaryThresholdAt {M : ℕ}
    (threshold : Fin (M + 1) → Bool) (r : ℕ) : Bool :=
  if hr : r < M + 1 then threshold ⟨r, hr⟩ else false

/-- The indicator for an exact count `r` is threshold `r` and the
negation of threshold `r+1`. -/
def unaryThresholdExact {M : ℕ}
    (threshold : Fin (M + 1) → Bool)
    (r : Fin (M + 1)) : Bool :=
  unaryThresholdAt threshold r.val &&
    !(unaryThresholdAt threshold (r.val + 1))

/-- The ideal threshold word has exactly one true exact-count bit. -/
theorem unaryThresholdExact_ideal
    {M : ℕ} (count r : Fin (M + 1)) :
    unaryThresholdExact
      (fun j => decide (j.val ≤ count.val)) r =
      decide (r = count) := by
  have hfirst : unaryThresholdAt
      (fun j : Fin (M + 1) => decide (j.val ≤ count.val))
      r.val = decide (r.val ≤ count.val) := by
    simp [unaryThresholdAt, r.isLt]
  have hnext : unaryThresholdAt
      (fun j : Fin (M + 1) => decide (j.val ≤ count.val))
      (r.val + 1) = decide (r.val + 1 ≤ count.val) := by
    by_cases hbound : r.val + 1 < M + 1
    · simp [unaryThresholdAt, hbound]
    · have hfalse : ¬ r.val + 1 ≤ count.val := by
        have hc := count.isLt
        omega
      simp [unaryThresholdAt, hbound, hfalse]
  rw [unaryThresholdExact, hfirst, hnext]
  by_cases heq : r = count
  · subst r
    simp
  · have hval : r.val ≠ count.val := by
      intro h
      exact heq (Fin.ext h)
    by_cases hlt : r.val < count.val
    · have hnextle : r.val + 1 ≤ count.val := by omega
      simp [heq, hlt.le, hnextle]
    · have hnotle : ¬ r.val ≤ count.val := by omega
      simp [heq, hnotle]

/-- The exact-count bits computed from the table are the unique
one-hot count of the complete unary input word. -/
theorem unaryThresholdCircuit_exact_meaning
    {M : ℕ} (x : Fin M → Bool)
    (r : Fin (M + 1)) :
    unaryThresholdExact
      ((unaryThresholdCircuit M).eval x) r =
      decide
        (r.val = unaryOneCount (fun j => pureBit (x j))) := by
  have hcount : unaryOneCount (fun j => pureBit (x j)) ≤ M := by
    unfold unaryOneCount
    simpa using Finset.card_filter_le
      (Finset.univ : Finset (Fin M))
      (fun j => pureBit (x j) = PureValue.one)
  let count : Fin (M + 1) :=
    ⟨unaryOneCount (fun j => pureBit (x j)), by omega⟩
  have hthreshold :
      (unaryThresholdCircuit M).eval x =
        (fun j => decide (j.val ≤ count.val)) := by
    funext j
    exact unaryThresholdCircuit_output_meaning x j
  rw [hthreshold, unaryThresholdExact_ideal count r]
  simp [count, Fin.ext_iff]

end FairDivision.FE.Hardness
