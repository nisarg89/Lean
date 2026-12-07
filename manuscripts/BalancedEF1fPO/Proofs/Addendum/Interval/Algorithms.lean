import BalancedEF1fPO.Proofs.Addendum.Interval.Existence
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.FractionalPaddedSearch
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.StandardForm.IntegralPaddedSearch
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.SearchRelation
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.CheckedReduction
import ArithmeticPrograms.Machines.CanonicalWordTime
import GameTheoryComplexity.PPAD.Defs

/-! Addendum A2 and A3. Relations use the ordinary signed table and both
input bounds. Each runtime guarantee quantifies over one actual finite-alphabet
Turing machine before all input sizes. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval

/-- A2. A polynomial verifier and uniform reduction to the canonical End-of-Line problem. -/
theorem intervalSearch_mem_PPAD : intervalRelation ∈ GameTheory.Complexity.PPAD := by
  exact CheckedReduction.membership

/-- Harmless endpoint conventions for zero items and one agent. The exponent
on input encoding length is an absolute constant. -/
def bitBudget (C a b n m B : ℕ) : ℕ :=
  let agents := if m = 0 then 0 else n
  C * ((agents+1)*(m+1)+1)^(a*(agents+1)) * (B+1)^b

/-- A3. Both machines return the exact allocation. The output of the second
is rational while PO compares against every real interval-feasible competitor. -/
theorem fixed_agents_exact :
    ∃ C a b : ℕ, ∃ (integralAnswer : IntegralInput → List Bool)
      (fractionalAnswer : FractionalInput → List Bool),
      Optimization.CanonicalWordTime.Runs IntegralInput.word integralAnswer
        (fun I => bitBudget C a b I.n I.m I.word.length) ∧
      (∀ I : IntegralInput, ∃ A : Allocation I.n I.m,
        integralAnswer I = allocationBits A ∧ IntegralSolution I.lo I.hi (toReal I.values) A) ∧
      Optimization.CanonicalWordTime.Runs FractionalInput.word fractionalAnswer
        (fun I => bitBudget C a b I.n I.m I.word.length) ∧
      (∀ I : FractionalInput, ∃ x : Fin I.n → Fin I.m → ℚ,
        fractionalAnswer I = fractionalOutput x ∧
        DivisibleSolution I.lo I.hi (toReal I.values) (toReal x)) := by
  let agents (n m : ℕ) := if m = 0 then 0 else n
  have fits {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ) (lo hi : ℚ) :
      PublicBudgetWire.n (inputBits v lo hi) ≤ agents n m ∧
      PublicBudgetWire.m (inputBits v lo hi) ≤ m := by
    obtain ⟨items,agentCount⟩ := PublicBudgetWire.dims hn v lo hi
    exact ⟨agentCount.le,items.le⟩
  let imachine (I : IntegralInput) := IntegralPaddedSearch.finish (PublicSearchClock.middle I.word)
  let fmachine (I : FractionalInput) := FractionalPaddedSearch.finish (PublicSearchClock.middle I.word)
  obtain ⟨ci,ai,di,ki,TI,RI⟩ := PublicSearchClock.charged IntegralInput.word (fun I => agents I.n I.m) IntegralInput.m
    (fun I => (fits I.positive I.values I.lo I.hi).1) (fun I => (fits I.positive I.values I.lo I.hi).2)
    IntegralPaddedSearch.finish IntegralPaddedSearch.physical
  obtain ⟨cf,af,df,kf,TF,RF⟩ := PublicSearchClock.charged FractionalInput.word (fun I => agents I.n I.m) FractionalInput.m
    (fun I => (fits I.positive I.values I.lo I.hi).1) (fun I => (fits I.positive I.values I.lo I.hi).2)
    FractionalPaddedSearch.finish FractionalPaddedSearch.physical
  let C := max ci cf
  let a := max ai af
  let b := max di df
  have time {c e d : ℕ} (hc : c ≤ C) (he : e ≤ a) (hd : d ≤ b) (n m L : ℕ) :
      FixedAgentUniformWorkBounds.bitEnvelope c e d (agents n m) m L ≤ bitBudget C a b n m L := by
    unfold FixedAgentUniformWorkBounds.bitEnvelope FixedAgentUniformWorkBounds.base bitBudget
    exact Nat.mul_le_mul
      (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right (agents n m+1) he)))
      (Nat.pow_le_pow_right (by omega) hd)
  refine ⟨C,a,b,imachine,fmachine,⟨ki,TI,?_⟩,IntegralPaddedSearch.correct,⟨kf,TF,?_⟩,
    FractionalPaddedSearch.correct⟩
  · intro I
    exact Complexity.TM.ProducesInTime.mono (time (le_max_left ..) (le_max_left ..) (le_max_left ..)
      I.n I.m I.word.length) (RI I)
  · intro I
    exact Complexity.TM.ProducesInTime.mono (time (le_max_right ..) (le_max_right ..) (le_max_right ..)
      I.n I.m I.word.length) (RF I)

end FairDivision.FE.MixedManna.Interval
