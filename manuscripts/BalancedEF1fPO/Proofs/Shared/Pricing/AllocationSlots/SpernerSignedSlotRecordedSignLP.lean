import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignDual
import ArithmeticPrograms.LinearProgramming.FiniteLPField

/-!
# Rational standard-form LP for fixed-sign signed-slot flow

For a fixed sign pattern, each variable is one item-to-signed-slot arc. The
rows encode item equality in two directions, unit slot capacity, the two
agent quota bounds, and zero capacity on forbidden-sign arcs. Nonnegativity
is the standard-form variable condition. The exact rational cost is the
negative of the manuscript's fixed-sign affine arc score.

The vendored EconCSLib strong-duality theorem applies over `ℚ` directly. It
returns rational row multipliers if an integral assignment is also optimal
for this *fractional* LP. The latter is the network-flow integrality theorem
still missing from the checked library and this project; finite maximization
over integral assignments alone does not supply it.

Compiled with a focused standard-axiom audit (2026-10-31).
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- All potential item-to-signed-slot arcs, including forbidden-sign arcs
whose LP variables are forced to zero. -/
abbrev SpernerRecordedSlotLPEdge (n m : ℕ) :=
  Fin m × SpernerSignedSlot n (m / n)

/-- Polynomially many finite rows of the fixed-sign flow LP. -/
inductive SpernerRecordedSlotLPRow (n m : ℕ) where
  | itemLower (g : Fin m)
  | itemUpper (g : Fin m)
  | slotCapacity (s : SpernerSignedSlot n (m / n))
  | agentLower (i : Fin n)
  | agentUpper (i : Fin n)
  | forbidSign (e : SpernerRecordedSlotLPEdge n m)
  deriving DecidableEq, Fintype

/-- Standard-form `A x ≥ b` coefficient. A forbidden-sign row is the zero
row when its named edge is allowed, and `-x_e ≥ 0` otherwise. -/
def spernerRecordedSlotLPA {n m : ℕ}
    (sign : Fin m → Bool)
    (row : SpernerRecordedSlotLPRow n m)
    (edge : SpernerRecordedSlotLPEdge n m) : ℚ :=
  match row with
  | .itemLower g => if edge.1 = g then 1 else 0
  | .itemUpper g => if edge.1 = g then -1 else 0
  | .slotCapacity s => if edge.2 = s then -1 else 0
  | .agentLower i => if edge.2.1 = i then 1 else 0
  | .agentUpper i => if edge.2.1 = i then -1 else 0
  | .forbidSign e =>
      if e.2.2.1 = sign e.1 then 0 else
        if edge = e then -1 else 0

/-- Rational RHS of the fixed-sign assignment-flow LP. -/
def spernerRecordedSlotLPB {n m : ℕ}
    (row : SpernerRecordedSlotLPRow n m) : ℚ :=
  match row with
  | .itemLower _ => 1
  | .itemUpper _ => -1
  | .slotCapacity _ => -1
  | .agentLower _ => (m / n : ℕ)
  | .agentUpper _ => -((m / n + 1 : ℕ) : ℚ)
  | .forbidSign _ => 0

/-- The standard-form minimization cost is minus the manuscript's affine
fixed-sign item-to-slot edge score. -/
def spernerRecordedSlotLPCost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (edge : SpernerRecordedSlotLPEdge n m) : ℚ :=
  -spernerRecordedItemSlotArcScore
    v alpha price eps sign edge.1 edge.2

/-- Rational fractional flows in the exact finite standard form. -/
def SpernerRecordedSlotLPFeasible {n m : ℕ}
    (sign : Fin m → Bool)
    (x : SpernerRecordedSlotLPEdge n m → ℚ) : Prop :=
  (∀ row : SpernerRecordedSlotLPRow n m,
    spernerRecordedSlotLPB row ≤
      ∑ edge : SpernerRecordedSlotLPEdge n m,
        spernerRecordedSlotLPA sign row edge * x edge) ∧
  (∀ edge, 0 ≤ x edge)

/-- Exact gap separating an integral maximum from a fractional LP maximum.
For a fixed integral `S`, this is the lower-bound hypothesis required by
rational strong duality. It must be derived from flow-polytope integrality;
it is not implied by finite maximization over integral slot maps. -/
def SpernerRecordedSlotLPIntegralOptimum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m) : Prop :=
  ∀ x : SpernerRecordedSlotLPEdge n m → ℚ,
    SpernerRecordedSlotLPFeasible sign x →
      -spernerRecordedSlotScore v alpha price eps sign S ≤
        ∑ edge : SpernerRecordedSlotLPEdge n m,
          spernerRecordedSlotLPCost v alpha price eps sign edge * x edge

/-- The checked generic LP theorem directly returns *rational* optimal
row multipliers when a feasible fractional flow and the exact fractional
optimum bound are supplied. No real-to-rational transfer is needed. -/
theorem exists_spernerRecordedSlotLP_rationalDual
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m)
    (hfeas : ∃ x : SpernerRecordedSlotLPEdge n m → ℚ,
      SpernerRecordedSlotLPFeasible sign x)
    (hopt : SpernerRecordedSlotLPIntegralOptimum
      v alpha price eps sign S) :
    ∃ u : SpernerRecordedSlotLPRow n m → ℚ,
      (∀ row, 0 ≤ u row) ∧
      (∀ edge : SpernerRecordedSlotLPEdge n m,
        (∑ row : SpernerRecordedSlotLPRow n m,
          u row * spernerRecordedSlotLPA sign row edge) ≤
            spernerRecordedSlotLPCost v alpha price eps sign edge) ∧
      -spernerRecordedSlotScore v alpha price eps sign S ≤
        ∑ row : SpernerRecordedSlotLPRow n m,
          u row * spernerRecordedSlotLPB row := by
  apply lp_strong_duality_finite_field
    (spernerRecordedSlotLPA sign)
    spernerRecordedSlotLPB
    (spernerRecordedSlotLPCost v alpha price eps sign)
    (-spernerRecordedSlotScore v alpha price eps sign S)
    hfeas
  intro x hx hnonneg
  exact hopt x ⟨hx, hnonneg⟩

end FairDivision.FE
