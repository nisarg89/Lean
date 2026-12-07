import FairDivision.Finite.ExactFairness.GlobalPricePairPerm
import FairDivision.Finite.ExactFairness.PairIndex
import FairDivision.Finite.ExactFairness.PairFlattenIndex
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.SuccPred

/-!
# Enumerating price pairs by class and side

The ordered price-pair list is a partition of the two copies of every
item. Its list order defines a bijection from pair index and side to
copy vertices, which can be used by the Birkhoff two-coloring.
-/

set_option autoImplicit false

namespace FairDivision

/-- The full price pair list as an equivalence between pairs-with-side
and the two copies of every item. -/
noncomputable def pricePairEquiv {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    Fin m × Bool ≃ CopyVertex m := by
  classical
  let pairs := allPricePairs A B p
  let xs := flattenPairs pairs
  have hlen : m * 2 = xs.length := by
    simp [xs, flattenPairs_length, pairs, allPricePairs_length, Nat.mul_comm]
  have hmem : ∀ x : CopyVertex m, x ∈ xs := by
    intro x
    have hp := allPricePairs_perm_univ A B p
    exact hp.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
  exact (Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans
    ((finProdFinEquiv).trans
      ((finCongr hlen).trans
        (List.Nodup.getEquivOfForallMemList xs
          (allPricePairs_nodup A B p) hmem)))

/-- Pair index `j`, left side is the first listed endpoint. -/
theorem pricePairEquiv_apply_false {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (j : Fin m) :
    pricePairEquiv A B p (j, false) =
      ((allPricePairs A B p)[j.val]'(by
        simpa [allPricePairs_length] using j.isLt)).1 := by
  simp [pricePairEquiv, List.Nodup.getEquivOfForallMemList,
    finProdFinEquiv, finTwoEquiv]
  exact flattenPairs_get_left (allPricePairs A B p)
    ⟨j.val, by simpa [allPricePairs_length] using j.isLt⟩

/-- Pair index `j`, right side is the second listed endpoint. -/
theorem pricePairEquiv_apply_true {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (j : Fin m) :
    pricePairEquiv A B p (j, true) =
      ((allPricePairs A B p)[j.val]'(by
        simpa [allPricePairs_length] using j.isLt)).2 := by
  simp [pricePairEquiv, List.Nodup.getEquivOfForallMemList,
    finProdFinEquiv, finTwoEquiv]
  simpa only [Nat.add_comm] using flattenPairs_get_right
    (allPricePairs A B p)
    ⟨j.val, by simpa [allPricePairs_length] using j.isLt⟩

/-- The price-pair class partition has two copies in each class. -/
theorem pricePairClass_fiber_card {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin m) :
    ((Finset.univ : Finset (CopyVertex m)).filter
      (fun x => pairClass (pricePairEquiv A B p) x = i)).card = 2 :=
  pairClass_fiber_card (pricePairEquiv A B p) i

end FairDivision
