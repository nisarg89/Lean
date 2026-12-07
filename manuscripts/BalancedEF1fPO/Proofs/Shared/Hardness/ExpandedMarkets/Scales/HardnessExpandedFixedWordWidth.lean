import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedWordBound
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Binary width of the fixed-gap source reducer

The scalar guards have fixed-gap polynomial dependence on the source
population. The apparently exponential parser guards store an entire
binary field in one natural word, so their *binary width* is linear in
that field's length. This module records the exact finite-list size
bound before replacing scalar sums by a polynomial in `n`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

private theorem size_self (t : ℕ) : Nat.size t ≤ t :=
  Nat.size_le.2 t.lt_two_pow_self

private theorem size_sum_list (xs : List ℕ) :
    Nat.size xs.sum ≤
      xs.length + (xs.map Nat.size).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have h :=
        Lax109476Proofs.RationalSizeBounds.size_add_le
          x xs.sum
      simp only [List.sum_cons, List.length_cons,
        List.map_cons, List.sum_cons]
      omega

private theorem map_size_sum_le (xs : List ℕ)
    (K : ℕ)
    (h : ∀ t ∈ xs, Nat.size t ≤ K) :
    (xs.map Nat.size).sum ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
      have ht : Nat.size t ≤ K := h t (by simp)
      have htail : ∀ q ∈ ts, Nat.size q ≤ K := by
        intro q hq
        exact h q (by simp [hq])
      have hrest := ih htail
      simp only [List.map_cons, List.sum_cons,
        List.length_cons, Nat.add_one_mul]
      omega

/-- The fixed guard list has the same 38 entries for every source. -/
theorem expandedFixedGuardWords_length
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    (expandedFixedGuardWords ζ u).length = 38 := by
  rfl

/-- One explicit cap for the binary width of each scalar, source
field, and parser accumulator guard. -/
def expandedFixedGuardWidthCap
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) : ℕ :=
  (expandedFixedScalarGuardWords ζ n).sum +
    (FairDivision.FE.rationalInstanceBits u).length +
    (FairDivision.FE.rationalTableBits u).length +
    n + 4

theorem expandedFixedGuardWord_size_le
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ)
    (t : ℕ) (ht : t ∈ expandedFixedGuardWords ζ u) :
    Nat.size t ≤ expandedFixedGuardWidthCap ζ u := by
  let S := (expandedFixedScalarGuardWords ζ n).sum
  let L := (FairDivision.FE.rationalInstanceBits u).length
  let H := (FairDivision.FE.rationalTableBits u).length
  have hcap : expandedFixedGuardWidthCap ζ u =
      S + L + H + n + 4 := rfl
  rw [hcap]
  rcases List.mem_append.mp ht with hscalar | hinput
  · have hle : t ≤ S :=
      expandedFixedMem_le_sum (expandedFixedScalarGuardWords ζ n)
        t hscalar
    exact (size_self t).trans
      (hle.trans (by omega))
  · simp only [expandedFixedInputGuardWords,
      List.mem_cons, List.not_mem_nil,
      or_false] at hinput
    rcases hinput with rfl | rfl | rfl | rfl | rfl
    · exact (size_self L).trans (by omega)
    · exact (size_self H).trans (by omega)
    · rw [Nat.size_pow]
      have hL := size_self (FairDivision.FE.rationalInstanceBits u).length
      omega
    · rw [Nat.size_pow]
      have hn := size_self n
      omega
    · rw [Nat.size_pow]
      omega

/-- The selected IMP+ bound needs only a linear number of bits in
the scalar polynomial and the literal source-word lengths. -/
theorem expandedFixedWordBound_size_le
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    Nat.size (expandedFixedWordBound ζ u) ≤
      40 + 38 * expandedFixedGuardWidthCap ζ u := by
  let xs := expandedFixedGuardWords ζ u
  let K := expandedFixedGuardWidthCap ζ u
  have hterms : ∀ t ∈ xs, Nat.size t ≤ K :=
    expandedFixedGuardWord_size_le ζ u
  have hsum := size_sum_list xs
  have hmap := map_size_sum_le xs K hterms
  have hlen : xs.length = 38 :=
    expandedFixedGuardWords_length ζ u
  rw [hlen] at hmap
  have hplus :=
    Lax109476Proofs.RationalSizeBounds.size_add_one_le
      xs.sum
  change Nat.size (1 + xs.sum) ≤ 40 + 38 * K
  rw [Nat.add_comm 1 xs.sum]
  omega

end FairDivision.FE.Hardness
