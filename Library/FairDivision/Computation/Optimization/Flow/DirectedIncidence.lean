import Mathlib

/-!
# Finite directed incidence matrices

Arcs are a separate finite type, so parallel arcs retain their identities.
An arc column contributes `+1` at its tail and `-1` at its head. These
identities prepare the generic network-integrality argument needed for the
FE signed-slot LP. Total unimodularity and LP integrality are separate
future theorems.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Directed node-arc incidence over integer coefficients. -/
def directedIncidence {V E : Type*} [DecidableEq V]
    (tail head : E → V) : Matrix V E ℤ :=
  fun v e => (if v = tail e then 1 else 0) -
    (if v = head e then 1 else 0)

/-- Every directed-incidence column has coefficient sum zero. This also
covers a loop, whose column is identically zero. -/
theorem directedIncidence_column_sum_zero {V E : Type*}
    [Fintype V] [DecidableEq V]
    (tail head : E → V) (e : E) :
    ∑ v : V, directedIncidence tail head v e = 0 := by
  simp [directedIncidence, Finset.sum_sub_distrib]

/-- At a vertex other than an arc's two endpoints, the coefficient is zero. -/
theorem directedIncidence_eq_zero_of_ne {V E : Type*}
    [DecidableEq V] (tail head : E → V) (v : V) (e : E)
    (ht : v ≠ tail e) (hh : v ≠ head e) :
    directedIncidence tail head v e = 0 := by
  simp [directedIncidence, ht, hh]

/-- A loop contributes zero to every conservation equation. -/
theorem directedIncidence_loop {V E : Type*}
    [DecidableEq V] (tail head : E → V) (e : E)
    (h : tail e = head e) (v : V) :
    directedIncidence tail head v e = 0 := by
  simp [directedIncidence, h]

end FairDivision.Optimization
