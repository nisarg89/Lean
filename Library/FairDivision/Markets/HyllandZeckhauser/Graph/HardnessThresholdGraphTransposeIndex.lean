import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphTransposeScan

/-!
# Row-major index permutation for transposing the FE source graph

A flat source position `k` is decomposed into quotient row and
remainder column; the transposed destination swaps them. The index map
is an involution and identifies each numeric edge word exactly.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

def swapFlatIndex (n : ℕ) (k : Fin (n * n)) :
    Fin (n * n) :=
  let p := finProdFinEquiv.symm k
  finProdFinEquiv (p.2, p.1)

theorem swapFlatIndex_involutive (n : ℕ)
    (k : Fin (n * n)) :
    swapFlatIndex n (swapFlatIndex n k) = k := by
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [swapFlatIndex, Equiv.symm_apply_apply]

theorem swapFlatIndex_val (n : ℕ)
    (k : Fin (n * n)) :
    (swapFlatIndex n k).val =
      (k.val % n) * n + k.val / n := by
  simp [swapFlatIndex, finProdFinEquiv,
    Nat.add_comm, Nat.mul_comm]

theorem transposedEdgeWords_swap {n : ℕ}
    (G : ThresholdGraph n) (k : Fin (n * n)) :
    (transposedEdgeWords G)[(swapFlatIndex n k).val]'(by
        simpa [transposedEdgeWords_length] using (swapFlatIndex n k).isLt) =
    (graphEdgeWords G)[k.val]'(by
      simpa [graphEdgeWords_length] using k.isLt) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [swapFlatIndex,Equiv.symm_apply_apply]
  exact (transposedEdgeWords_at G v u).trans (graphEdgeWords_at G u v).symm

end FairDivision.FE.Hardness
