import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOrder
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Pure-value sorting specification

Mathlib already supplies the finite tuple sort and the initial-segment
count theorem. This module translates those facts into the paper's precise
zero-prefix and one-suffix guarantees. The finite comparator circuit and
its size bound are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

private theorem zero_le_any (x : PureValue) : PureValue.zero ≤ x := by
  cases x <;> decide

private theorem any_le_one (x : PureValue) : x ≤ PureValue.one := by
  cases x <;> decide

/-- In a nondecreasing sequence, the zero values form an initial segment. -/
theorem pureSort_zero_prefix {K : ℕ}
    (sorted : Fin K → PureValue) (hmono : Monotone sorted)
    (j : Fin K)
    (hj : j.val < (Finset.univ.filter (fun q : Fin K => sorted q = .zero)).card) :
    sorted j = .zero := by
  classical
  have hdown : ∀ i k : Fin K, k ≤ i → sorted i = .zero → sorted k = .zero := by
    intro i k hki hi
    exact le_antisymm (hi ▸ hmono hki) (zero_le_any (sorted k))
  exact (Fin.lt_card_filter_univ_iff_apply_of_imp
    (fun q : Fin K => sorted q = .zero) hdown).mp hj

/-- In a nondecreasing sequence, the one values form a final segment. -/
theorem pureSort_one_suffix {K : ℕ}
    (sorted : Fin K → PureValue) (hmono : Monotone sorted)
    (j : Fin K)
    (hj : K - (Finset.univ.filter
      (fun q : Fin K => sorted q = .one)).card ≤ j.val) :
    sorted j = .one := by
  classical
  let ones : Finset (Fin K) :=
    Finset.univ.filter (fun q => sorted q = .one)
  let nonones : Finset (Fin K) :=
    Finset.univ.filter (fun q => sorted q ≠ .one)
  have hsum : ones.card + nonones.card = K := by
    simpa [ones, nonones] using
      (Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun q : Fin K => sorted q = .one))
  have hnonones : nonones.card = K - ones.card := by omega
  have hdown : ∀ i k : Fin K, k ≤ i → sorted i ≠ .one → sorted k ≠ .one := by
    intro i k hki hi hk
    have hge : PureValue.one ≤ sorted i := by
      simpa only [hk] using hmono hki
    exact hi (le_antisymm (any_le_one (sorted i)) hge)
  by_contra hne
  have hlt : j.val < nonones.card :=
    (Fin.lt_card_filter_univ_iff_apply_of_imp
      (fun q : Fin K => sorted q ≠ .one) hdown).mpr hne
  have hj_ones : K - ones.card ≤ j.val := by
    simpa only [ones] using hj
  omega

/-- Sorting an indexed tuple preserves the number of occurrences of each value. -/
theorem tupleSort_count {K : ℕ} (values : Fin K → PureValue)
    (v : PureValue) :
    (Finset.univ.filter (fun q : Fin K =>
      (values ∘ Tuple.sort values) q = v)).card =
    (Finset.univ.filter (fun q : Fin K => values q = v)).card := by
  classical
  apply Finset.card_equiv (Tuple.sort values)
  intro q
  simp

/-- Mathlib's tuple sort has the exact zero-prefix/one-suffix specification
used in DFHM's Sorting Lemma. -/
theorem tupleSort_pure_prefix_suffix {K : ℕ}
    (values : Fin K → PureValue) :
    (∀ j : Fin K,
      j.val < (Finset.univ.filter
        (fun q : Fin K => values q = .zero)).card →
      (values ∘ Tuple.sort values) j = .zero) ∧
    (∀ j : Fin K,
      K - (Finset.univ.filter
        (fun q : Fin K => values q = .one)).card ≤ j.val →
      (values ∘ Tuple.sort values) j = .one) := by
  constructor
  · intro j hj
    apply pureSort_zero_prefix _ (Tuple.monotone_sort values) j
    rwa [tupleSort_count values .zero]
  · intro j hj
    apply pureSort_one_suffix _ (Tuple.monotone_sort values) j
    rwa [tupleSort_count values .one]

end FairDivision.FE.Hardness
