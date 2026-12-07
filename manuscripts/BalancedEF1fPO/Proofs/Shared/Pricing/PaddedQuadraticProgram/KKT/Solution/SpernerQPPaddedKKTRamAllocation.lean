import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import Lax109476Proofs.RamEllipsoidStep

/-!
# Concrete initial RAM arrays for the FE padded KKT call

The transfer theorem allows the initial zero-array extents to be chosen for
each input. This allocator gives the query fields, flat LP data, and optimal
certificate their exact fixed-size extents. It does not allocate according
to an active-set enumeration.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRamAllocation

open Lax808846Proofs.Imp
open Lax109476Proofs.RamEllipsoidStep
open FairDivision.FE

private def tripleNames (a : String) : List String :=
  [a ++ ".s", a ++ ".n", a ++ ".d"]

private def rows (n m : ℕ) : ℕ :=
  spernerQPPaddedKKTRowCount n m

private def split (n m : ℕ) : ℕ :=
  spernerQPPaddedKKTSplitCount n m

/-- The word-RAM program uses precisely these array lengths. -/
def extent (n m : ℕ) (a : String) : ℕ :=
  if a ∈ tripleNames "fe.v" then n * m
  else if a ∈ tripleNames "fe.rho" then 1
  else if a ∈ tripleNames "fe.M0" then 1
  else if a ∈ tripleNames "fe.lam" then 1
  else if a ∈ tripleNames "fe.w" then n
  else if a ∈ tripleNames "fe.xi" then n
  else if a ∈ tripleNames "fe.price" then m
  else if a ∈ tripleNames "fe.positiveXi" then n
  else if a ∈ tripleNames "fe.lp" then
    rows n m * split n m + rows n m + split n m
  else if a ∈ tripleNames "fe.cert" then rows n m + split n m
  else if a = "fe.mask" then spernerQPRowCount n m
  else 0

private theorem one_extent (n m : ℕ) (a : String) (k : ℕ)
    (h : ∀ s ∈ [".s", ".n", ".d"], extent n m (a ++ s) = k)
    (words : List ℕ) :
    Extents a k (initEnv (extent n m) words) := by
  intro s hs
  simp only [initEnv, List.length_replicate]
  exact h s hs

theorem query_extents (q : SpernerQPPaddedKKTQuery)
    (words : List ℕ) :
    q.InputExtents (initEnv (extent q.n q.m) words) := by
  unfold SpernerQPPaddedKKTQuery.InputExtents
  repeat' apply And.intro
  all_goals apply one_extent
  all_goals intro s hs
  all_goals simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  all_goals rcases hs with rfl | rfl | rfl
  all_goals simp [extent, tripleNames]

theorem flat_lp_extent (n m : ℕ) (words : List ℕ) :
    Extents "fe.lp"
      (rows n m * split n m + rows n m + split n m)
      (initEnv (extent n m) words) := by
  apply one_extent
  intro s hs
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;>
    simp [extent, tripleNames]

theorem certificate_extent (n m : ℕ) (words : List ℕ) :
    Extents "fe.cert" (rows n m + split n m)
      (initEnv (extent n m) words) := by
  apply one_extent
  intro s hs
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;>
    simp [extent, tripleNames]

theorem mask_extent (n m : ℕ) (words : List ℕ) :
    ((initEnv (extent n m) words).arrs "fe.mask").length =
      spernerQPRowCount n m := by
  simp [initEnv, extent, tripleNames]

end FairDivision.FE.SpernerQPPaddedKKTRamAllocation
