import BalancedFairDivision.Addendum.CommonDensePairs
import BalancedFairDivision.Addendum.CommonCappedTranscript
import Mathlib.Data.Finset.Powerset

/-! Deterministic capped protocols on the common dense OR family. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

open HeterogeneousCoverage CommonCappedTranscript

def densePairOracle {n m : ℕ} (hidden : Finset (Fin m)) : BooleanOracle n m :=
  fun _ items => decide (1 ≤ (items ∩ hidden).card)

theorem densePairOracle_asReal {n m : ℕ} (hidden : Finset (Fin m)) :
    asReal (densePairOracle (n := n) hidden) = fun _ => densePairValue hidden := by
  funext agent items
  by_cases marked : 1 ≤ (items ∩ hidden).card <;>
    simp [asReal, densePairOracle, densePairValue, hiddenThresholdValue, marked]

def densePairInputs (n b : ℕ) : Finset (Finset (Fin (n + b))) :=
  (Finset.univ : Finset (Fin (n + b))).powersetCard n

theorem densePairInputs_card (n b : ℕ) :
    (densePairInputs n b).card = (n + b).choose b := by
  rw [densePairInputs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simpa using (Nat.choose_symm (n := n + b) (k := b) (by omega))

open scoped Classical in
noncomputable def densePairProgramSuccesses {n b : ℕ}
  (program : ValueProgram n (n + b) (Allocation n (n + b))) :
    Finset (Finset (Fin (n + b))) :=
  (densePairInputs n b).filter fun hidden =>
    let output := (program.run (fun _ => densePairValue hidden)).1
    IsBalanced output ∧ IsEF11 (fun _ => densePairValue hidden) output

/-- The cap is required only on the promised hidden sets. Unbalanced outputs never succeed. -/
theorem card_densePairProgramSuccesses_le {n b budget : ℕ} (hb : 0 < b) (hbn : b < n)
    (program : ValueProgram n (n + b) (Allocation n (n + b)))
    (capped : ∀ hidden ∈ densePairInputs n b,
      (program.run (fun _ => densePairValue hidden)).2.length ≤ budget) :
    (densePairProgramSuccesses program).card ≤ 2 ^ budget * 2 ^ b := by
  classical
  let correct (hidden : Finset (Fin (n + b))) (output : Allocation n (n + b)) :=
    IsBalanced output ∧ IsEF11 (fun _ => densePairValue hidden) output
  let fallback := (program.run (fun _ _ => 0)).1
  have count := card_capped_successes_le (densePairInputs n b) fallback densePairOracle program
    correct (by simpa only [densePairOracle_asReal] using capped) (bound := 2 ^ b) (by
      intro output
      by_cases balanced : IsBalanced output
      · simpa only [correct, balanced, true_and, densePairInputs] using
          (card_densePair_fair output hb hbn balanced).le
      · simp [correct, balanced])
  simpa only [densePairProgramSuccesses, densePairOracle_asReal, correct] using count

/-- Success fraction under a uniform hidden set, with `m = n + b`. -/
theorem densePairProgram_successFraction_le {n b budget : ℕ} (hb : 0 < b) (hbn : b < n)
    (program : ValueProgram n (n + b) (Allocation n (n + b)))
    (capped : ∀ hidden ∈ densePairInputs n b,
      (program.run (fun _ => densePairValue hidden)).2.length ≤ budget) :
    ((densePairProgramSuccesses program).card : ℝ) / ((densePairInputs n b).card : ℝ) ≤
      ((2 ^ budget * 2 ^ b : ℕ) : ℝ) / ((n + b).choose b : ℝ) := by
  rw [densePairInputs_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_densePairProgramSuccesses_le hb hbn program capped


end FairDivision.BF.Addendum
