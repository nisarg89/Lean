import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.ComputableRationalFairness
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteBoundaryItemSelector
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.AffineWitnessBranches

/-!
# A deterministic rational shifted-divergence label

The PPAD query evaluates the manuscript's rational residuals and positive-
part flows exactly, then chooses the first minimum-divergence agent in
`List.finRange` order. These definitions are computable Rat operations.
The cast lemmas compare their mathematical value with the existing real
finite-label support theorem. Machine-time and bit-cost bounds remain open.

The focused module and axiom audit compile with only standard Lean axioms.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The exact affine welfare weight of agent `i` at a rational query. -/
def spernerRationalWeight (n : ℕ) (rho : ℚ)
    (w : Fin n → ℚ) (i : Fin n) : ℚ :=
  rho + (1 - (n : ℚ) * rho) * w i

/-- The manuscript's rational shifted flow, with a zero diagonal. -/
def spernerRationalShiftedFlow {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (A : BalancedAllocation n m) (i j : Fin n) : ℚ :=
  if i = j then 0 else
    max (spernerRationalWeight n rho w i *
        rationalFairnessResidual hn hmn v A i j +
      gamma * (spernerRationalWeight n rho w j -
        spernerRationalWeight n rho w i) - 4 * delta) 0

/-- Outgoing minus incoming exact rational shifted flow. -/
def spernerRationalShiftedDivergence {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (A : BalancedAllocation n m) (i : Fin n) : ℚ :=
  (∑ j : Fin n,
    spernerRationalShiftedFlow hn hmn v rho gamma delta w A i j) -
  (∑ j : Fin n,
    spernerRationalShiftedFlow hn hmn v rho gamma delta w A j i)

/-- The first minimum-divergence agent, computed in increasing Fin order. -/
def spernerRationalShiftedLabel {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (A : BalancedAllocation n m) : Fin n := by
  let d := spernerRationalShiftedDivergence hn hmn v rho gamma delta w A
  let o := List.argmin d (List.finRange n)
  have ho : o.isSome :=
    Option.ne_none_iff_isSome.mp fun hnone =>
      (Nat.ne_of_gt hn)
        (List.finRange_eq_nil_iff.mp
          (List.argmin_eq_none.mp hnone))
  exact Option.get o ho

/-- The computed rational label really minimizes the rational divergence. -/
theorem spernerRationalShiftedLabel_min {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (A : BalancedAllocation n m) (k : Fin n) :
    spernerRationalShiftedDivergence hn hmn v rho gamma delta w A
        (spernerRationalShiftedLabel hn hmn v rho gamma delta w A) ≤
      spernerRationalShiftedDivergence hn hmn v rho gamma delta w A k := by
  unfold spernerRationalShiftedLabel
  dsimp only
  exact List.le_of_mem_argmin
    (List.mem_finRange k) (Option.get_mem _)

/-- Rational query weights embed into the real affine simplex weights. -/
theorem spernerRationalWeight_cast {n : ℕ}
    (rho : ℚ) (wq : Fin n → ℚ)
    (wr : stdSimplex ℝ (Fin n))
    (hw : ∀ i, (wq i : ℝ) = wr.1 i) (i : Fin n) :
    (spernerRationalWeight n rho wq i : ℝ) =
      simplexWeights (rho : ℝ) wr i := by
  simp [spernerRationalWeight, simplexWeights, hw i]

/-- Exact rational shifted flow equals the real shifted flow used by the
manuscript's boundary theorem. -/
theorem spernerRationalShiftedFlow_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ)
    (wq : Fin n → ℚ) (wr : stdSimplex ℝ (Fin n))
    (hw : ∀ i, (wq i : ℝ) = wr.1 i)
    (A : BalancedAllocation n m) (i j : Fin n) :
    (spernerRationalShiftedFlow hn hmn v rho gamma delta wq A i j : ℝ) =
      shiftedFairnessFlow (simplexWeights (rho : ℝ) wr)
        (fun X a b => fairnessResidual hn hmn
          (fun t g => (v t g : ℝ)) X a b)
        (gamma : ℝ) (delta : ℝ) A i j := by
  by_cases hij : i = j
  · simp [spernerRationalShiftedFlow, shiftedFairnessFlow, hij]
  · simp only [spernerRationalShiftedFlow, shiftedFairnessFlow,
      hij, ↓reduceIte, Rat.cast_max, Rat.cast_zero,
      Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_ofNat]
    rw [spernerRationalWeight_cast rho wq wr hw i,
      spernerRationalWeight_cast rho wq wr hw j,
      rationalFairnessResidual_cast hn hmn v A i j]

/-- The full rational divergence agrees with the real finite divergence. -/
theorem spernerRationalShiftedDivergence_cast {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ)
    (wq : Fin n → ℚ) (wr : stdSimplex ℝ (Fin n))
    (hw : ∀ i, (wq i : ℝ) = wr.1 i)
    (A : BalancedAllocation n m) (i : Fin n) :
    (spernerRationalShiftedDivergence hn hmn v rho gamma delta wq A i : ℝ) =
      finiteShiftedDivergence hn hmn
        (fun a g => (v a g : ℝ))
        (rho : ℝ) (gamma : ℝ) (delta : ℝ) wr A i := by
  unfold spernerRationalShiftedDivergence finiteShiftedDivergence
    orderedFlowDivergence
  simp only [Rat.cast_sub, Rat.cast_sum,
    spernerRationalShiftedFlow_cast hn hmn v rho gamma delta
      wq wr hw A]

/-- The rational first minimum is also a real minimum, so the existing
per-item boundary theorem applies without an argmin tie-breaking bridge. -/
theorem spernerRationalShiftedLabel_real_min {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ)
    (wq : Fin n → ℚ) (wr : stdSimplex ℝ (Fin n))
    (hw : ∀ i, (wq i : ℝ) = wr.1 i)
    (A : BalancedAllocation n m) (k : Fin n) :
    finiteShiftedDivergence hn hmn
      (fun a g => (v a g : ℝ))
      (rho : ℝ) (gamma : ℝ) (delta : ℝ) wr A
      (spernerRationalShiftedLabel hn hmn v rho gamma delta wq A) ≤
    finiteShiftedDivergence hn hmn
      (fun a g => (v a g : ℝ))
      (rho : ℝ) (gamma : ℝ) (delta : ℝ) wr A k := by
  rw [← spernerRationalShiftedDivergence_cast hn hmn v rho gamma delta
    wq wr hw A _,
    ← spernerRationalShiftedDivergence_cast hn hmn v rho gamma delta
    wq wr hw A k]
  exact_mod_cast spernerRationalShiftedLabel_min
    hn hmn v rho gamma delta wq A k

end FairDivision.FE
