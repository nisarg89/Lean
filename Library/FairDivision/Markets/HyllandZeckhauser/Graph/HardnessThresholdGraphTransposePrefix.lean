import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphTransposeIndex

/-!
# Prefix invariant for a costed dense-edge transpose

The transposition loop visits the original array in row-major order and
writes each word at its swapped destination. The swap is injective, so a
later store cannot disturb an already completed source position.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

def TransposePrefix {n : ℕ}
    (G : ThresholdGraph n) (current : List ℕ)
    (i : ℕ) : Prop :=
  current.length = n * n ∧
  i ≤ n * n ∧
  ∀ k : Fin (n * n), k.val < i →
    current.getD (swapFlatIndex n k).val 0 =
      (graphEdgeWords G).getD k.val 0

theorem TransposePrefix.zero {n : ℕ}
    (G : ThresholdGraph n) (current : List ℕ)
    (hlen : current.length = n * n) :
    TransposePrefix G current 0 := by
  refine ⟨hlen, Nat.zero_le _, ?_⟩
  intro k hk
  omega

theorem TransposePrefix.step {n : ℕ}
    (G : ThresholdGraph n) (current : List ℕ)
    (i : Fin (n * n))
    (hI : TransposePrefix G current i.val) :
    TransposePrefix G
      (current.set (swapFlatIndex n i).val
        ((graphEdgeWords G).getD i.val 0))
      (i.val + 1) := by
  rcases hI with ⟨hlen, _, hprefix⟩
  refine ⟨by simpa using hlen, by omega, ?_⟩
  intro k hk
  have hdest : (swapFlatIndex n k).val <
      current.length := by
    simpa [hlen] using (swapFlatIndex n k).isLt
  have hdestNew : (swapFlatIndex n k).val <
      (current.set (swapFlatIndex n i).val
        ((graphEdgeWords G).getD i.val 0)).length := by
    simpa using hdest
  by_cases hki : k = i
  · subst k
    rw [List.getD_eq_getElem _ _ hdestNew]
    simp [List.getElem_set_self]
  · have hswapNe :
        (swapFlatIndex n i).val ≠
          (swapFlatIndex n k).val := by
      intro h
      have heq : swapFlatIndex n i =
          swapFlatIndex n k := Fin.ext h
      have hback := congrArg (swapFlatIndex n) heq
      simp only [swapFlatIndex_involutive] at hback
      exact hki hback.symm
    have hset : (current.set (swapFlatIndex n i).val
        ((graphEdgeWords G).getD i.val 0)).getD
          (swapFlatIndex n k).val 0 =
        current.getD (swapFlatIndex n k).val 0 := by
      rw [List.getD_eq_getElem _ _ hdestNew,
        List.getD_eq_getElem _ _ hdest]
      exact List.getElem_set_of_ne hswapNe
        ((graphEdgeWords G).getD i.val 0) hdestNew
    exact hset.trans (hprefix k (by omega))

theorem TransposePrefix.finish {n : ℕ}
    (G : ThresholdGraph n) (current : List ℕ)
    (hI : TransposePrefix G current (n * n)) :
    current = transposedEdgeWords G := by
  rcases hI with ⟨hlen, _, hprefix⟩
  apply List.ext_getElem
  · simpa [transposedEdgeWords_length] using hlen
  · intro j hjCur hjTarget
    let q : Fin (n * n) := ⟨j, by simpa [hlen] using hjCur⟩
    let k := swapFlatIndex n q
    have hswap : swapFlatIndex n k = q :=
      swapFlatIndex_involutive n q
    have hvalue := hprefix k k.isLt
    have hcanonical := transposedEdgeWords_swap G k
    have hcurIndex : (swapFlatIndex n k).val <
        current.length := by
      simpa [hlen] using (swapFlatIndex n k).isLt
    have hsrcIndex : k.val <
        (graphEdgeWords G).length := by
      simpa [graphEdgeWords_length] using k.isLt
    rw [List.getD_eq_getElem _ _ hcurIndex,
      List.getD_eq_getElem _ _ hsrcIndex] at hvalue
    simpa [q, k, hswap, hlen,
      transposedEdgeWords_length] using
        hvalue.trans hcanonical.symm

end FairDivision.FE.Hardness
