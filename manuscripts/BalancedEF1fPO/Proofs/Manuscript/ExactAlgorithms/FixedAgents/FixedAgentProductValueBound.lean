import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductIntegerTable
import Mathlib.Tactic

/-!
# The value bound computed after product scaling

The replacement FE search runs on the product-scaled integer table.
Its radius therefore uses the maximum absolute entry of that scaled
table, which can be found by scanning the numerator-magnitude array.
This file gives the exact pure equality needed by the counted scan.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The physical numerator magnitudes of the product-scaled table. -/
def fixedAgentProductMagnitudes {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : List ℕ :=
  List.ofFn fun t : Fin (n * m) =>
    let p : Fin n × Fin m := finProdFinEquiv.symm t
    (fixedAgentProductIntegerValues v p.1 p.2).natAbs

/-- The scalar a machine obtains by starting at one and scanning
all product-scaled numerator magnitudes. -/
def fixedAgentProductScanBound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : ℕ :=
  (fixedAgentProductMagnitudes v).foldl max 1

private theorem fixedAgentFoldlMax_ge_seed
    (xs : List ℕ) (seed : ℕ) :
    seed ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
      simpa [List.foldl_cons] using
        (le_max_left seed x).trans (ih (max seed x))

private theorem fixedAgentFoldlMax_mem_le
    (xs : List ℕ) (seed x : ℕ) (hx : x ∈ xs) :
    x ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | htail
      · exact (le_max_right seed x).trans
          (fixedAgentFoldlMax_ge_seed ys (max seed x))
      · simpa [List.foldl_cons] using ih (max seed y) htail

theorem fixedAgentFoldlMax_le
    (xs : List ℕ) (seed cap : ℕ)
    (hseed : seed ≤ cap) (hx : ∀ x ∈ xs, x ≤ cap) :
    xs.foldl max seed ≤ cap := by
  induction xs generalizing seed with
  | nil => simpa using hseed
  | cons y ys ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact max_le hseed (hx y (by simp))
      · intro x hmem
        exact hx x (by simp [hmem])

/-- The scan result is precisely the FE value parameter of the
product-scaled search, including an empty table. -/
theorem fixedAgentProductScanBound_eq_valueBound
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    fixedAgentProductScanBound v =
      rationalTableValueBound (fixedAgentProductScaledValues v) := by
  let xs := fixedAgentProductMagnitudes v
  let F : Fin n × Fin m → ℕ :=
    fun p => (fixedAgentProductIntegerValues v p.1 p.2).natAbs
  have hEntry (p : Fin n × Fin m) :
      F p ∈ xs := by
    let t := finProdFinEquiv p
    have ht : (finProdFinEquiv.symm t) = p := by
      simp [t]
    apply List.mem_ofFn.mpr
    refine ⟨t, ?_⟩
    simpa [xs, fixedAgentProductMagnitudes, F, ht]
  have hList (x : ℕ) (hx : x ∈ xs) :
      ∃ p : Fin n × Fin m, F p = x := by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨finProdFinEquiv.symm t, rfl⟩
  have hSup : (Finset.univ.sup F) ≤ xs.foldl max 1 := by
    apply Finset.sup_le
    intro p _
    exact fixedAgentFoldlMax_mem_le xs 1 (F p) (hEntry p)
  have hFold : xs.foldl max 1 ≤ max 1 (Finset.univ.sup F) := by
    apply fixedAgentFoldlMax_le
    · exact le_max_left _ _
    · intro x hx
      obtain ⟨p, rfl⟩ := hList x hx
      exact (Finset.le_sup (s := Finset.univ)
        (f := F) (Finset.mem_univ p)).trans
        (le_max_right _ _)
  have hOne : 1 ≤ xs.foldl max 1 :=
    fixedAgentFoldlMax_ge_seed xs 1
  have hEq : xs.foldl max 1 = max 1 (Finset.univ.sup F) := by
    exact le_antisymm hFold (max_le hOne hSup)
  simpa [fixedAgentProductScanBound, xs,
    rationalTableValueBound,
    fixedAgentProductScaledValues_num_eq v, F] using hEq

end FairDivision.FE
