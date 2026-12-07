import FairDivision.Computation.Optimization.Convexity.ScoreMax

/-!
# The manuscript's signed-slot score-flow output

Each item enters a positive- or negative-price slot of one agent. Slot `h`
is zero-indexed here, so the paper's coefficient `r+2-(h+1)` is written
`r+1-h`. Injectivity enforces unit slot capacity; balancedness enforces the
agent-arc lower and upper bounds after projecting to an allocation.

This file states the exact finite signed-slot optimization problem. A later
network module must construct its incidence matrix, prove integral max-flow
attainment and the slot-score/prefix-score equivalence, and certify its
polynomial-time implementation. The finite score interface in this file has
a focused Lean build; the network optimizer remains open.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The sign class chosen at the exact selected price; ties use positive. -/
def spernerPriceSign {m : ℕ} (p : Fin m → ℚ) (g : Fin m) : Bool :=
  decide (0 ≤ p g)

/-- The magnitude of a selected price with the recorded sign. -/
def spernerSignedMagnitude {m : ℕ} (p : Fin m → ℚ)
    (g : Fin m) : ℚ :=
  if spernerPriceSign p g then p g else -p g

theorem spernerSignedMagnitude_nonneg {m : ℕ}
    (p : Fin m → ℚ) (g : Fin m) :
    0 ≤ spernerSignedMagnitude p g := by
  by_cases h : 0 ≤ p g
  · simpa [spernerSignedMagnitude, spernerPriceSign, h] using h
  · have hn : 0 ≤ -p g := neg_nonneg.mpr (le_of_not_ge h)
    simpa [spernerSignedMagnitude, spernerPriceSign, h] using hn

/-- One agent/sign/rank slot, with ranks `0,...,r`. -/
abbrev SpernerSignedSlot (n r : ℕ) := Fin n × Bool × Fin (r + 1)

/-- An integral choice of one signed slot for each item. -/
structure SpernerSignedSlotAssignment (n m : ℕ) where
  slot : Fin m → SpernerSignedSlot n (m / n)

/-- Project an integral signed-slot flow to its item allocation. -/
def SpernerSignedSlotAssignment.allocation {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) : Allocation n m :=
  fun g => (S.slot g).1

/-- Unit slot capacities, sign compatibility, and the agent's balanced
lower/upper supply constraints. -/
def SpernerSignedSlotAssignment.Feasible {n m : ℕ}
    (p : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m) : Prop :=
  Function.Injective S.slot ∧
    (∀ g, (S.slot g).2.1 = spernerPriceSign p g) ∧
      IsBalanced S.allocation

/-- The literal score on an item-to-signed-slot edge. -/
def spernerSignedSlotScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ)
    (S : SpernerSignedSlotAssignment n m) : ℚ :=
  Finset.univ.sum (fun g : Fin m =>
    alpha (S.slot g).1 * v (S.slot g).1 g +
      eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
        spernerSignedMagnitude p g)

/-- The two substantial combinatorial facts needed to identify the
signed-slot objective with the manuscript's prefix score. The first
bounds any slotting by its projected allocation's score. The second
realizes every balanced allocation with an optimal within-bundle slotting.
This predicate records an open proof obligation, rather than asserting it. -/
def SpernerSlotPrefixBridge {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ) : Prop :=
  (∀ S : SpernerSignedSlotAssignment n m,
      S.Feasible p →
        (spernerSignedSlotScore v alpha p eps S : ℝ) ≤
          balancedScore (fun i g => (v i g : ℝ))
            (fun i => (alpha i : ℝ)) (fun g => (p g : ℝ))
            (eps : ℝ) S.allocation) ∧
  (∀ B : Allocation n m, IsBalanced B →
      ∃ S : SpernerSignedSlotAssignment n m,
        S.Feasible p ∧ S.allocation = B ∧
          balancedScore (fun i g => (v i g : ℝ))
            (fun i => (alpha i : ℝ)) (fun g => (p g : ℝ))
            (eps : ℝ) B ≤
              (spernerSignedSlotScore v alpha p eps S : ℝ))

/-- Once the signed-slot representation is established, an integral
maximum-cost flow yields exactly the paper's perturbed-score maximizer. -/
theorem spernerSignedSlot_max_implies_scoreMax {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ)
    (hbridge : SpernerSlotPrefixBridge v alpha p eps)
    (S : SpernerSignedSlotAssignment n m)
    (hS : S.Feasible p)
    (hmax : ∀ T : SpernerSignedSlotAssignment n m,
      T.Feasible p →
        spernerSignedSlotScore v alpha p eps T ≤
          spernerSignedSlotScore v alpha p eps S) :
    IsScoreMax (fun i g => (v i g : ℝ))
      (fun i => (alpha i : ℝ)) (fun g => (p g : ℝ))
      (eps : ℝ) S.allocation := by
  refine ⟨hS.2.2, ?_⟩
  intro B hB
  obtain ⟨T, hT, hproj, hrealize⟩ := hbridge.2 B hB
  have hopt := hmax T hT
  have hoptReal :
      (spernerSignedSlotScore v alpha p eps T : ℝ) ≤
        (spernerSignedSlotScore v alpha p eps S : ℝ) := by
    exact_mod_cast hopt
  exact hrealize.trans (hoptReal.trans (hbridge.1 S hS))

end FairDivision.FE
