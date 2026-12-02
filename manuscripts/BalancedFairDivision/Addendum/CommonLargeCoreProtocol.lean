import BalancedFairDivision.Addendum.CommonCappedTranscript
import BalancedFairDivision.Addendum.CommonCoreSmoothing

/-! Deterministic capped protocols for the common large-core threshold family. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

open HeterogeneousCoverage CommonCappedTranscript
open scoped BigOperators

def largeCoreOracle {n m : ℕ} (hidden : Finset (Fin m)) (threshold : ℕ) :
    BooleanOracle n m :=
  fun _ items => decide (threshold ≤ (items ∩ hidden).card)

theorem largeCoreOracle_asReal {n m : ℕ} (hidden : Finset (Fin m)) (threshold : ℕ) :
    asReal (largeCoreOracle (n := n) hidden threshold) =
      fun _ => hiddenThresholdValue hidden threshold := by
  funext agent items
  by_cases marked : threshold ≤ (items ∩ hidden).card <;>
    simp [asReal, largeCoreOracle, hiddenThresholdValue, marked]

open scoped Classical in
noncomputable def largeCoreProgramSuccesses {n m : ℕ} (core : Finset (Fin m)) (a : ℕ)
    (program : ValueProgram n m (Allocation n m)) : Finset (Finset (Fin m)) :=
  (core.powersetCard (n * (a / 2))).filter fun hidden =>
    let output := (program.run (fun _ => hiddenThresholdValue hidden (a / 2))).1
    IsBalanced output ∧ IsEF11 (fun _ => hiddenThresholdValue hidden (a / 2)) output

/-- The query cap is required only on the promised hidden sets. For even `a`, these are
the half-core subsets; the numerator bound also holds at the rounded-down quota. -/
theorem card_largeCoreProgramSuccesses_le {n m a budget : ℕ} (core : Finset (Fin m))
    (hcore : core.card = n * a) (program : ValueProgram n m (Allocation n m))
    (capped : ∀ hidden ∈ core.powersetCard (n * (a / 2)),
      (program.run (fun _ => hiddenThresholdValue hidden (a / 2))).2.length ≤ budget) :
    (largeCoreProgramSuccesses core a program).card ≤ 2 ^ budget * a.choose (a / 2) ^ n := by
  classical
  let correct (hidden : Finset (Fin m)) (output : Allocation n m) :=
    IsBalanced output ∧ IsEF11 (fun _ => hiddenThresholdValue hidden (a / 2)) output
  let fallback := (program.run (fun _ _ => 0)).1
  have count := card_capped_successes_le (core.powersetCard (n * (a / 2))) fallback
    (fun hidden => largeCoreOracle hidden (a / 2)) program correct
    (by simpa only [largeCoreOracle_asReal] using capped) (bound := a.choose (a / 2) ^ n) (by
      intro output
      have hfiber (agent : Fin n) : core.filter (fun item => output item = agent) =
          core ∩ bundle output agent := by
        ext item
        simp [bundle]
      have hsum : ∑ agent ∈ (Finset.univ : Finset (Fin n)),
          (core ∩ bundle output agent).card = (Finset.univ : Finset (Fin n)).card * a := by
        simpa only [hfiber, hcore, Finset.card_univ, Fintype.card_fin] using
          (Finset.card_eq_sum_card_fiberwise (s := core) (t := Finset.univ) (f := output)
            (fun _ _ => Finset.mem_univ _)).symm
      calc
        _ ≤ ((core.powersetCard (n * (a / 2))).filter fun hidden =>
            IsEF11 (fun _ => hiddenThresholdValue hidden (a / 2)) output).card := by
          apply Finset.card_le_card
          intro hidden hhidden
          simp only [Finset.mem_filter] at hhidden ⊢
          exact ⟨hhidden.1, hhidden.2.2⟩
        _ = ∏ agent : Fin n, (core ∩ bundle output agent).card.choose (a / 2) :=
          card_hiddenThreshold_fair output core (a / 2)
        _ ≤ _ := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            BalancedFairDivision.Addendum.CommonCoreSmoothing.prod_choose_le_uniform
              Finset.univ (fun agent => (core ∩ bundle output agent).card) (a / 2) a hsum)
  simpa only [largeCoreProgramSuccesses, largeCoreOracle_asReal, correct] using count


end FairDivision.BF.Addendum
