import Mathlib

/-! Parts of the reviewed election and machine models that interpret the theorem statements. -/

set_option autoImplicit false

namespace FairDivision

open scoped BigOperators

def additiveValue {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (i : Fin n) (B : Finset (Fin m)) : ℝ :=
  ∑ g ∈ B, v i g

def fractionalValue {n m : ℕ} (v x : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ g : Fin m, x i g * v i g

end FairDivision

namespace MetricDistortion

abbrev Ranking(m : ℕ) := Equiv.Perm (Fin m)

abbrev Profile (n m : ℕ) := Fin n → Ranking m

end MetricDistortion

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace RAM

variable {K : Type*}

inductive Instr where
  | const (dst : Nat) (q : ℚ)
  | copy (dst src : Nat)
  | add (dst left right : Nat)
  | sub (dst left right : Nat)
  | mul (dst left right : Nat)
  | div (dst left right : Nat)
  | load (dst addr : Nat)
  | store (addr src : Nat)
  | addrConst (dst n : Nat)
  | addrCopy (dst src : Nat)
  | incr (dst src : Nat)
  | decr (dst src : Nat)
  | addrLoad (dst addr : Nat)
  | addrStore (addr src : Nat)
  | branchLT (left right yes no : Nat)
  | branchAddrLT (left right yes no : Nat)
  | jump (target : Nat)
  | halt (tag : Nat)

abbrev Program := List Instr

structure State (K : Type*) where
  pc : Nat
  data : Nat → K
  index : Nat → Nat
  output : Option Nat

def start [Zero K] (dims : List Nat) (input : List K) : State K where
  pc := 0
  data i := input[i]?.getD 0
  index i := dims[i]?.getD 0
  output := none

def State.putData (s : State K) (dst : Nat) (x : K) : State K :=
  { s with pc := s.pc + 1, data := Function.update s.data dst x }

def State.putIndex (s : State K) (dst x : Nat) : State K :=
  { s with pc := s.pc + 1, index := Function.update s.index dst x }

/-- The instruction dispatcher. Jump destinations and direct register numbers occur in the
fixed program. Indirect addresses come solely from the address bank. -/
def execInstr [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i : Instr) (s : State K) : Option (State K) :=
  match i with
  | .const d q => some (s.putData d (q : K))
  | .copy d a => some (s.putData d (s.data a))
  | .add d a b => some (s.putData d (s.data a + s.data b))
  | .sub d a b => some (s.putData d (s.data a - s.data b))
  | .mul d a b => some (s.putData d (s.data a * s.data b))
  | .div d a b => if s.data b = 0 then none else some (s.putData d (s.data a / s.data b))
  | .load d a => some (s.putData d (s.data (s.index a)))
  | .store a d => some (s.putData (s.index a) (s.data d))
  | .addrConst d n => some (s.putIndex d n)
  | .addrCopy d a => some (s.putIndex d (s.index a))
  | .incr d a => some (s.putIndex d (s.index a + 1))
  | .decr d a => some (s.putIndex d (s.index a - 1))
  | .addrLoad d a => some (s.putIndex d (s.index (s.index a)))
  | .addrStore a d => some (s.putIndex (s.index a) (s.index d))
  | .branchLT a b yes no => some { s with pc := if s.data a < s.data b then yes else no }
  | .branchAddrLT a b yes no => some { s with pc := if s.index a < s.index b then yes else no }
  | .jump target => some { s with pc := target }
  | .halt tag => some { s with output := some tag }

/-- A halted machine, an invalid instruction address and a zero divisor have no successor. -/
def step [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (s : State K) : Option (State K) :=
  match s.output, p[s.pc]? with
  | none, some i => execInstr i s
  | _, _ => none

/-- All states, including the initial and final register files, of exactly `k` instructions. -/
def Trace [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Program) (s : State K) (k : Nat) (t : Fin (k + 1) → State K) : Prop :=
  t 0 = s ∧ ∀ i : Fin k, step p (t i.castSucc) = some (t i.succ)

/-- A polynomial envelope for an integer input size. -/
def polyBound (c e n : Nat) : Nat := c * (n + 1) ^ e

/-- One sign bit, one or more numerator bits and one or more denominator bits,
on the canonical reduced rational representation. -/
def ratBits (q : ℚ) : Nat := 3 + q.num.natAbs.log2 + q.den.log2

def totalBits (xs : List ℚ) : Nat := (xs.map ratBits).sum

def scalarBound (B : Nat) (s : State ℚ) : Prop := ∀ j, ratBits (s.data j) ≤ B

end RAM
end LinearProgramming
end Optimization
end OAI

namespace AdditamentPB

open scoped BigOperators
open Finset

/-- An additive election with strictly positive costs and normalized utility rows. -/
structure Election (n m : ℕ) where
  voters_pos : 0 < n
  candidates_pos : 0 < m
  cost : Fin m → ℝ
  cost_pos : ∀ c, 0 < cost c
  budget : ℝ
  budget_pos : 0 < budget
  utility : Fin n → Fin m → ℝ
  utility_nonneg : ∀ i c, 0 ≤ utility i c
  utility_le_one : ∀ i c, utility i c ≤ 1
  utility_attains_one : ∀ i, ∃ c, utility i c = 1

/-- The weak Hare quota and the strict Droop quota. -/
inductive Quota
  | hare
  | droop
  deriving DecidableEq

/-- Participation and proposed amounts are nonnegative real numbers. -/
structure Deviation (n m : ℕ) where
  y : Fin n → ℝ
  z : Fin m → ℝ
  y_nonneg : ∀ i, 0 ≤ y i
  z_nonneg : ∀ c, 0 ≤ z c
  participant : ∃ i, 0 < y i

noncomputable section

variable {n m : ℕ}

namespace Election

variable (E : Election n m)

/-- Total cost of a committee. -/
def costOf (W : Finset (Fin m)) : ℝ := ∑ c ∈ W, E.cost c

/-- Total additive utility of a committee. -/
abbrev value (i : Fin n) (W : Finset (Fin m)) : ℝ :=
  FairDivision.additiveValue E.utility i W

/-- Committees fitting the actual budget. -/
def feasible (W : Finset (Fin m)) : Prop := E.costOf W ≤ E.budget

def unitCosts : Prop := ∀ c, E.cost c = 1

def approval : Prop := ∀ i c, E.utility i c = 0 ∨ E.utility i c = 1

def approvalSet (i : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun c => E.utility i c = 1)

/-- Maximum utility over the candidates in the proposal outside the committee. -/
def favoriteIn (i : Fin n) (W X : Finset (Fin m)) : ℝ :=
  (insert 0 ((X \ W).image (E.utility i))).max' (Finset.insert_nonempty _ _)

/-- Utility of a favorite unselected candidate. -/
def favorite (i : Fin n) (W : Finset (Fin m)) : ℝ :=
  E.favoriteIn i W Finset.univ

/-- The finite costs of committees exceeding the budget. -/
def infeasibleCosts : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (Fin m)).powerset.image E.costOf).filter
    (fun b => E.budget < b)

/-- The first infeasible cost, using zero when the infeasible cost set is empty. -/
def leastInfeasibleCost : ℝ := by
  classical
  exact if h : E.infeasibleCosts.Nonempty then E.infeasibleCosts.min' h else 0

/-- The monetary price per cost unit. The Droop rate is zero if every committee fits. -/
def rate : Quota → ℝ
  | .hare => (n : ℝ) / E.budget
  | .droop => (n : ℝ) / E.leastInfeasibleCost

def deviationCost (D : Deviation n m) : ℝ := ∑ c, E.cost c * D.z c

def deviationValue (W : Finset (Fin m)) (D : Deviation n m) (i : Fin n) : ℝ :=
  FairDivision.fractionalValue E.utility
    (fun j c => if c ∈ W then min (D.y j) (D.z c) else D.z c) i

def affordable : Quota → Deviation n m → Prop
  | .hare, D => E.rate .hare * E.deviationCost D ≤ ∑ i, D.y i
  | .droop, D => E.rate .droop * E.deviationCost D < ∑ i, D.y i

/-- Affordability of a genuine coalition proposing a whole committee. -/
def affordableCommittee (q : Quota) (S : Finset (Fin n)) (T : Finset (Fin m)) : Prop :=
  S.Nonempty ∧ match q with
  | .hare => E.rate .hare * E.costOf T ≤ (S.card : ℝ)
  | .droop => E.rate .droop * E.costOf T < (S.card : ℝ)

end Election

end

end AdditamentPB
