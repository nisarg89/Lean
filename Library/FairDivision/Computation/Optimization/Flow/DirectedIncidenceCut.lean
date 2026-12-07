import FairDivision.Computation.Optimization.Flow.DirectedIncidence

/-!
# Cut identities for finite directed multigraph flows

Each arc has its own identity, including when two arcs share endpoints.
The cut formula is the algebraic step in the published basic-flow integrality
argument. It uses Mathlib's finite-sum API rather than a second graph model.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Directed incidence with rational coefficients, for rational flows. -/
def directedIncidenceRat {V E : Type*} [DecidableEq V]
    (tail head : E → V) : Matrix V E ℚ :=
  fun v e => (if v = tail e then 1 else 0) -
    (if v = head e then 1 else 0)

/-- Rational incidence is the cast of the integer incidence matrix;
there is one underlying arc-column convention. -/
theorem directedIncidenceRat_eq_intCast {V E : Type*}
    [DecidableEq V] (tail head : E → V) (v : V) (e : E) :
    directedIncidenceRat tail head v e =
      (directedIncidence tail head v e : ℚ) := by
  simp [directedIncidenceRat, directedIncidence]

/-- Summing one arc column over a cut leaves only its two boundary tests. -/
theorem directedIncidenceRat_sum_cut {V E : Type*}
    [DecidableEq V] (tail head : E → V)
    (S : Finset V) (e : E) :
    ∑ v ∈ S, directedIncidenceRat tail head v e =
      (if tail e ∈ S then (1 : ℚ) else 0) -
      (if head e ∈ S then (1 : ℚ) else 0) := by
  simp [directedIncidenceRat, Finset.sum_sub_distrib]

/-- Cut balance for any rational flow on a finite directed multigraph. -/
theorem directedIncidenceRat_flow_cut {V E : Type*}
    [DecidableEq V] [Fintype E]
    (tail head : E → V) (S : Finset V) (f : E → ℚ) :
    (∑ v ∈ S, ∑ e : E, directedIncidenceRat tail head v e * f e) =
      ∑ e : E, ((if tail e ∈ S then (1 : ℚ) else 0) -
        (if head e ∈ S then (1 : ℚ) else 0)) * f e := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul, directedIncidenceRat_sum_cut]

/-- When one arc alone crosses a cut with nonzero flow, the cut balance
recovers its amount. This is the exact algebraic core used by network-flow
integrality proofs; finding a suitable cut is a separate graph lemma. -/
theorem directedIncidenceRat_flow_single_crossing {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (S : Finset V) (f : E → ℚ) (e : E)
    (ht : tail e ∈ S) (hh : head e ∉ S)
    (hother : ∀ e' : E, e' ≠ e →
      f e' = 0 ∨ (tail e' ∈ S ↔ head e' ∈ S)) :
    (∑ v ∈ S, ∑ e' : E, directedIncidenceRat tail head v e' * f e') = f e := by
  rw [directedIncidenceRat_flow_cut]
  rw [Finset.sum_eq_single e]
  · simp [ht, hh]
  · intro e' _ hne
    rcases hother e' hne with hz | hsame
    · simp [hz]
    · by_cases htail : tail e' ∈ S
      · simp [htail, hsame.mp htail]
      · have hhead : head e' ∉ S := fun h => htail (hsame.mpr h)
        simp [htail, hhead]
  · simp

/-- Integer vertex supplies force an arc amount to be integral whenever a
single-crossing cut can be found for each nonzero arc. The graph-theoretic
construction of those cuts is isolated from this finite-sum argument. -/
theorem directedIncidenceRat_integral_of_single_crossing_cuts {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (f : E → ℚ) (b : V → ℤ)
    (hbalance : ∀ v : V,
      (∑ e : E, directedIncidenceRat tail head v e * f e) = (b v : ℚ))
    (hcuts : ∀ e : E, f e ≠ 0 →
      ∃ S : Finset V, tail e ∈ S ∧ head e ∉ S ∧
        ∀ e' : E, e' ≠ e →
          f e' = 0 ∨ (tail e' ∈ S ↔ head e' ∈ S)) :
    ∀ e : E, ∃ z : ℤ, f e = (z : ℚ) := by
  intro e
  by_cases hz : f e = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨S, ht, hh, hother⟩ := hcuts e hz
  have hsum : (∑ v ∈ S, ∑ e' : E,
      directedIncidenceRat tail head v e' * f e') =
      ∑ v ∈ S, (b v : ℚ) := by
    exact Finset.sum_congr rfl (fun v _ => hbalance v)
  rw [directedIncidenceRat_flow_single_crossing tail head S f e ht hh hother] at hsum
  refine ⟨∑ v ∈ S, b v, ?_⟩
  simpa only [Int.cast_sum] using hsum

end FairDivision.Optimization
