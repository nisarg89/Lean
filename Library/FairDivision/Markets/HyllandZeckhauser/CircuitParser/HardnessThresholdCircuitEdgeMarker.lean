import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeIndices
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Zero-array sparse marker for the circuit gadget graph

Marking the row-major positions in the sparse edge list produces the
exact dense zero/one graph array. Duplicate edge positions are safe:
writing one twice has the same result. This is the semantic invariant
for the later fixed gate-loop RAM marker.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Lax808846Proofs.Reasoning LiteralBitEmitterRAM

/-- Zeroed dense memory after one store of `1` per listed edge. -/
def markEdgeIndices (N : ℕ) (indices : List ℕ) : List ℕ :=
  indices.foldl (fun arr i => arr.set i 1)
    (List.replicate N 0)

theorem markEdgeIndices_eq_arrOf
    (N : ℕ) (indices : List ℕ)
    (hbound : ∀ i ∈ indices, i < N) :
    markEdgeIndices N indices =
      arrOf N (fun i => if i ∈ indices then 1 else 0) := by
  induction indices using List.reverseRecOn with
  | nil =>
      simpa only [markEdgeIndices,List.foldl_nil,List.not_mem_nil,ite_false] using replicate_eq_arrOf N 0
  | append_singleton «prefix» last ih =>
      have hprefix : ∀ i ∈ «prefix», i < N := by
        intro i hi
        exact hbound i (by simp [hi])
      have hlast : last < N :=
        hbound last (by simp)
      have hprefixMark := ih hprefix
      unfold markEdgeIndices at hprefixMark ⊢
      rw [List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil,hprefixMark]
      rw [set_arrOf]
      apply arrOf_congr
      intro i hi
      by_cases hilast : i = last
      · subst i
        simp
      · simp [List.mem_append, hilast,
          eq_comm, hilast]

/-- The sparse gate-list marker is exactly the row-major graph word. -/
theorem markCircuitEdgeIndices_eq_graphEdgeWords
    {n m : ℕ} (C : PureCircuit n m) :
    markEdgeIndices ((n + m * 4) * (n + m * 4))
      (thresholdCircuitEdgeIndexList C) =
      graphEdgeWords (thresholdGraphOfPureCircuit C) := by
  let N := n + m * 4
  let G := thresholdGraphOfPureCircuit C
  have hbound : ∀ k ∈ thresholdCircuitEdgeIndexList C,
      k < N * N := by
    simpa [N] using thresholdCircuitEdgeIndexList_bound C
  rw [markEdgeIndices_eq_arrOf (N * N)
    (thresholdCircuitEdgeIndexList C) hbound]
  apply List.ext_getElem
  · simp [graphEdgeWords_length, N]
  intro k hk₁ hk₂
  let p : Fin N × Fin N :=
    finProdFinEquiv.symm ⟨k, by simpa only [length_arrOf] using hk₁⟩
  have hindex : (finProdFinEquiv p).val = k := by
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨k, by simpa only [length_arrOf] using hk₁⟩)
  have hmem : k ∈ thresholdCircuitEdgeIndexList C ↔
      G.edge p.1 p.2 = true := by
    rw [← hindex]
    exact thresholdCircuitEdgeIndexList_mem_iff C p.1 p.2
  have hword :
      (graphEdgeWords G)[k]'(by simpa [N, graphEdgeWords_length]
        using hk₂) = bitWord (G.edge p.1 p.2) := by
    simpa [hindex] using graphEdgeWords_at G p.1 p.2
  rw [hword]
  by_cases hedge : G.edge p.1 p.2 = true
  · simp [arrOf, hmem.mpr hedge,
      hedge, bitWord]
  · have hfalse : G.edge p.1 p.2 = false := by
      cases h : G.edge p.1 p.2 <;>
        simp_all
    simp [arrOf, hmem, hfalse, bitWord]

end FairDivision.FE.Hardness
