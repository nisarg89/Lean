import ComparatorChallenges.EF1FPO
import OAI.Optimization.LinearProgramming.RAM.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import ArithmeticPrograms.Arithmetic
import FairDivision.ChoreMarkets

/-! The remaining manuscript statements, from the pre-proof contracts.
The binary theorem and its interpreting definitions are inherited from the earlier challenge. -/

set_option autoImplicit false

namespace EF1FPO.V5Preparation

abbrev Table (n m : ℕ) := Fin n → Fin m → ℕ

variable {n m : ℕ}

abbrev input (hn : 0 < n) (a b : Table n m) : Instance :=
  ⟨n, m, hn, fun i g => (a i g : ℚ) / (b i g : ℚ),
    fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

end EF1FPO.V5Preparation

namespace EF1FPO

namespace Instance

/-- Complete competitors with an integral share for every agent and good. -/
def IsIntegral (I : Instance) (x : I.Shares) : Prop :=
  I.IsFractional x ∧ ∀ i g, x i g = 0 ∨ x i g = 1

/-- PO excludes Pareto domination by complete integral allocations. -/
def IsPO (I : Instance) (A : I.Allocation) : Prop :=
  ∀ x : I.Shares, I.IsIntegral x →
    ¬ ((∀ i, I.utility i (FairDivision.bundle A i) ≤ I.fractionalUtility x i) ∧
      ∃ i, I.utility i (FairDivision.bundle A i) < I.fractionalUtility x i)

end Instance

open OAI.Optimization.LinearProgramming

theorem ef1_po_strongly_polynomial :
    ∃ (program : RAM.Program) (P Q : Polynomial ℕ),
      ∀ (n m : ℕ) (hn : 0 < n) (a b : Fin n → Fin m → ℕ)
        (hb : ∀ i g, 0 < b i g),
        let input : List ℚ := (List.ofFn fun i : Fin n =>
          (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten
        let I : Instance := ⟨n, m, hn, (fun i g => (a i g : ℚ) / (b i g : ℚ)),
          fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
        ∃ (k : ℕ) (states : Fin (k + 1) → RAM.State ℚ) (A : I.Allocation),
          RAM.Trace program (RAM.start [n, m] input) k states ∧
          k ≤ P.eval (n + m) ∧
          (∀ t, RAM.scalarBound (Q.eval (n + m + RAM.totalBits input + 1)) (states t)) ∧
          (states (Fin.last k)).output.isSome = true ∧
          (∀ g : Fin m, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
          I.IsEF1 A ∧ I.IsPO A := by
  sorry

theorem ef1_fpo_strongly_polynomial :
    ∃ (program : RAM.Program) (P Q : Polynomial ℕ),
      ∀ (n m : ℕ) (hn : 0 < n) (a b : Fin n → Fin m → ℕ)
        (hb : ∀ i g, 0 < b i g),
        let input : List ℚ := (List.ofFn fun i : Fin n =>
          (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten
        let I : Instance := ⟨n, m, hn, (fun i g => (a i g : ℚ) / (b i g : ℚ)),
          fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
        ∃ (k : ℕ) (states : Fin (k + 1) → RAM.State ℚ) (A : I.Allocation),
          RAM.Trace program (RAM.start [n, m] input) k states ∧
          k ≤ P.eval (n + m) ∧
          (∀ t, RAM.scalarBound (Q.eval (n + m + RAM.totalBits input + 1)) (states t)) ∧
          (states (Fin.last k)).output.isSome = true ∧
          (∀ g : Fin m, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
          I.IsEF1 A ∧ I.IsFPO A := by
  sorry

end EF1FPO

open FairDivision FairDivision.ChoreMarkets
open scoped BigOperators

namespace EF1FPO.Chores

noncomputable def exampleCosts : Costs 2 3 := ![![10, 1, 1], ![1, 1, 10]]

def leftAllocation : Allocation 2 3 := ![1, 0, 0]

def rightAllocation : Allocation 2 3 := ![1, 1, 0]

noncomputable def balancingWeight (d : Costs 2 3) (A : Allocation 2 3) : Weights 2 :=
  let c₀ := additiveValue d 0 (bundle A 0)
  let c₁ := additiveValue d 1 (bundle A 1)
  ![c₁ / (c₀ + c₁), c₀ / (c₀ + c₁)]

def HasTwoKKMPoints (d : Costs 2 3) (wLeft wRight : Weights 2) : Prop :=
  wLeft ≠ wRight ∧
    IsKKMPoint d wLeft ∧ IsKKMPoint d wRight ∧
    IsUniqueSupported d wLeft leftAllocation ∧ IsUniqueSupported d wRight rightAllocation

def IsForestForPositiveWeights (d : Costs 2 3) : Prop :=
  ∀ w : Weights 2, (∀ i, 0 < w i) → (mbbGraph d w).IsAcyclic

def shrink (τ : ℝ) (y : Weights 2) : Weights 2 :=
  fun i => τ + (1 - 2 * τ) * y i

/-- The two exact weights and allocations in Appendix C. -/
theorem two_kkm_points :
    IsPositive exampleCosts ∧
      HasTwoKKMPoints exampleCosts ![1 / 3, 2 / 3] ![2 / 3, 1 / 3] ∧
      IsForestForPositiveWeights exampleCosts := by
  sorry

/-- All six costs may vary independently, and the KKM points vary with them. -/
theorem two_kkm_points_perturbation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : Costs 2 3, (∀ i g, |d i g - exampleCosts i g| < ε) →
      IsPositive d ∧
      HasTwoKKMPoints d (balancingWeight d leftAllocation) (balancingWeight d rightAllocation) ∧
      IsForestForPositiveWeights d ∧
      (∀ i, 1 / 40 < balancingWeight d leftAllocation i) ∧
      (∀ i, 1 / 40 < balancingWeight d rightAllocation i) := by
  sorry

/-- For any fixed shrinkage below the example's bound, the two points remain
interior in the shrunken coordinates on an open neighborhood of the example. -/
theorem two_kkm_points_shrunken (τ : ℝ) (hτ : 0 < τ) (hτmax : τ < 1 / 40) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : Costs 2 3, (∀ i g, |d i g - exampleCosts i g| < ε) →
      ∃ yLeft yRight : Weights 2,
        IsPositiveSimplex yLeft ∧ IsPositiveSimplex yRight ∧ yLeft ≠ yRight ∧
        HasTwoKKMPoints d (shrink τ yLeft) (shrink τ yRight) ∧
        IsForestForPositiveWeights d := by
  sorry

end EF1FPO.Chores

namespace EF1FPO

open ArithmeticPrograms

namespace FixedAgents

def logAllowance (m : ℕ) : ℕ := 1 + Nat.log2 (m + 1)

def inputMemory {n m : ℕ} (a b : Fin n → Fin m → ℕ) : Script.Memory :=
  let xs := (List.ofFn fun i : Fin n =>
    (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten.toArray
  ⟨fun j => xs[j]?.getD 0, #[]⟩

end FixedAgents

theorem ef1_fpo_fixed_agents (n : ℕ) (hn : 0 < n) :
    ∃ (C : ℕ) (program : (m : ℕ) → Script (Fin m → Fin n)),
      ∀ (m : ℕ) (a b : Fin n → Fin m → ℕ) (hb : ∀ i g, 0 < b i g),
        let run := (program m).eval (FixedAgents.inputMemory a b)
        let I := V5Preparation.input hn a b
        run.cost ≤ C * (m + 1) * FixedAgents.logAllowance m ^ (n - 1) ∧
          I.IsEF1 run.value.1 ∧ I.IsFPO run.value.1 := by
  sorry

end EF1FPO
