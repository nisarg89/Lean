import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNumericPrefixes
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prefix-sum arrays for FE market block offsets

The buyer and listed-good block positions are computed by the same
numeric prefix-sum scan.  The input list contains one local population
per source vertex; the output list contains all `n+1` prefix positions,
including the final total.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketBlockPrefixWords

/-- Sum of the first `i` local populations, with zero default after the
represented input list. -/
def prefixSum (populations : List ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, populations.getD j 0

/-- Every prefix position, including the total. -/
def prefixWords (populations : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (populations.length + 1) =>
    prefixSum populations i.val)

theorem prefixSum_zero (populations : List ℕ) :
    prefixSum populations 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_succ (populations : List ℕ) (i : ℕ) :
    prefixSum populations (i + 1) =
      prefixSum populations i + populations.getD i 0 := by
  simp [prefixSum, Finset.sum_range_succ]

theorem prefixWords_length (populations : List ℕ) :
    (prefixWords populations).length = populations.length + 1 := by
  simp only [prefixWords, List.length_ofFn]

theorem prefixWords_at (populations : List ℕ)
    (i : Fin (populations.length + 1)) :
    (prefixWords populations)[i.val]'(by
      simpa [prefixWords_length] using i.isLt) =
      prefixSum populations i.val := by
  simp only [prefixWords, List.getElem_ofFn]

theorem prefixSum_mono (populations : List ℕ)
    {i j : ℕ} (hij : i ≤ j) :
    prefixSum populations i ≤ prefixSum populations j := by
  unfold prefixSum
  exact Finset.sum_le_sum_of_subset
    (Finset.range_subset_range.mpr hij)

theorem prefixWords_bounded (populations : List ℕ)
    (B : ℕ) (hB : prefixSum populations populations.length < B) :
    ∀ w ∈ prefixWords populations, w < B := by
  intro w hw
  change w ∈ List.ofFn (fun i : Fin (populations.length + 1) => prefixSum populations i.val) at hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  have hi : i.val ≤ populations.length := by omega
  exact (prefixSum_mono populations hi).trans_lt hB

theorem prefixSum_full (populations : List ℕ) :
    prefixSum populations populations.length = populations.sum := by
  unfold prefixSum
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin populations.length, populations.getD i.val 0) =
        ∑ i : Fin populations.length, populations[i.val] := by
      apply Finset.sum_congr rfl
      intro i _
      rw [List.getD_eq_getElem _ _ i.isLt]
    _ = populations.sum := by
      simpa using Fin.sum_univ_fun_getElem populations (fun x : ℕ => x)

end MarketBlockPrefixWords
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.MarketBlockPrefixWords

/-- Every local block size is at most the sum of all local block sizes. -/
theorem localWords_bounded (populations : List ℕ)
    (B : ℕ) (hTotal : prefixSum populations populations.length < B) :
    ∀ w ∈ populations, w < B := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have hnext : prefixSum populations (i + 1) < B :=
    (prefixSum_mono populations (by omega)).trans_lt hTotal
  have hstep := prefixSum_succ populations i
  rw [List.getD_eq_getElem _ _ hi] at hstep
  omega

end FairDivision.FE.Hardness.MarketBlockPrefixWords
