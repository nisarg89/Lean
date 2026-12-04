import Voting.ParticipatoryBudgeting.Core
import OAI.Optimization.LinearProgramming.RAM.Basic

/-! The rational input encoding and uniform RAM specification for Appendix D. -/

set_option autoImplicit false
open scoped BigOperators
open OAI.Optimization.LinearProgramming

namespace AdditamentPB

variable {n m : ℕ}

structure RationalElection (n m : ℕ) where
  voters_pos : 0 < n
  candidates_pos : 0 < m
  cost : Fin m → ℕ
  cost_pos : ∀ c, 0 < cost c
  budget : ℕ
  budget_pos : 0 < budget
  utility : Fin n → Fin m → ℚ
  utility_nonneg : ∀ i c, 0 ≤ utility i c
  utility_le_one : ∀ i c, utility i c ≤ 1
  utility_attains_one : ∀ i, ∃ c, utility i c = 1

namespace RationalElection

noncomputable def toElection (E : RationalElection n m) : Election n m where
  voters_pos := E.voters_pos
  candidates_pos := E.candidates_pos
  cost c := E.cost c
  cost_pos c := by exact_mod_cast E.cost_pos c
  budget := E.budget
  budget_pos := by exact_mod_cast E.budget_pos
  utility i c := E.utility i c
  utility_nonneg i c := by exact_mod_cast E.utility_nonneg i c
  utility_le_one i c := by exact_mod_cast E.utility_le_one i c
  utility_attains_one i := by
    obtain ⟨c, hc⟩ := E.utility_attains_one i
    exact ⟨c, by exact_mod_cast hc⟩

def unitCosts (E : RationalElection n m) : Prop := ∀ c, E.cost c = 1

def costList (E : RationalElection n m) : List ℕ := (List.finRange m).map E.cost

def ramInput (E : RationalElection n m) : List ℚ :=
  (E.budget : ℚ) :: (E.costList.map fun c => (c : ℚ)) ++
    (List.finRange n).flatMap fun i => (List.finRange m).map (E.utility i)

def inputBits (E : RationalElection n m) : ℕ :=
  2 + n.log2 + m.log2 + RAM.totalBits E.ramInput

def ramStart (E : RationalElection n m) : RAM.State ℚ :=
  RAM.start [n, m] E.ramInput

end RationalElection

/-- The branch instructions and arithmetic of the RAM give a single uniform
algorithm. A successful halt has tag zero and leaves a 0/1 indicator vector
for the returned committee in data registers 0 through m-1. -/
def RAMReturns (p : RAM.Program) (E : RationalElection n m) (steps : ℕ)
    (tr : Fin (steps + 1) → RAM.State ℚ) (W : Finset (Fin m)) : Prop :=
  RAM.Trace p E.ramStart steps tr ∧
    (tr (Fin.last steps)).output = some 0 ∧
    ∀ c : Fin m, (tr (Fin.last steps)).data c.val = if c ∈ W then 1 else 0

/-- A full executable run uses fixed code and produces the committee it certifies.
The two input-size bounds apply to every intermediate state, including the
initial input and the returned indicator vector. -/
def ComputesSimultaneousQuotas : Prop :=
  ∃ (p : RAM.Program) (operationC operationD sizeC sizeD : ℕ),
    ∀ {n m : ℕ} (E : RationalElection n m),
      ∃ (W : Finset (Fin m)) (steps : ℕ) (tr : Fin (steps + 1) → RAM.State ℚ),
        RAMReturns p E steps tr W ∧
        E.toElection.additamentCorePlus .hare 1 W ∧
        E.toElection.additamentCore .droop 1 W ∧
        steps ≤ RAM.polyBound operationC operationD (E.inputBits + E.budget) ∧
        (∀ k, RAM.scalarBound (RAM.polyBound sizeC sizeD (E.inputBits + E.budget)) (tr k) ∧
          ∀ a, ((tr k).index a).log2 ≤
            RAM.polyBound sizeC sizeD (E.inputBits + E.budget)) ∧
        (E.unitCosts →
          steps ≤ RAM.polyBound operationC operationD (n + m) ∧
          ∀ k, RAM.scalarBound (RAM.polyBound sizeC sizeD E.inputBits) (tr k) ∧
            ∀ a, ((tr k).index a).log2 ≤ RAM.polyBound sizeC sizeD E.inputBits)

end AdditamentPB
