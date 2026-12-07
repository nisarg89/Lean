import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeMarkStepRAM
import Lax808846Proofs.Spec
import Lax808846Proofs.Frame

/-!
# Fixed sparse edge-marker loop

Given an array of row-major edge positions and a zeroed dense graph
array, this one fixed IMP+ loop marks every listed edge.  Its invariant
is the fold over precisely the positions already read; it therefore
also handles repeated edge positions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitEdgeMarkLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The graph after the first `i` sparse edge positions have been marked. -/
def markedPrefix (N : ℕ) (indices : List ℕ) (i : ℕ) : List ℕ :=
  (indices.take i).foldl
    (fun arr p => arr.set p 1) (List.replicate N 0)

/-- Persistent loop state: the complete index array and the marked prefix. -/
def MarkerInvariant (N : ℕ) (indices : List ℕ)
    (tail : List ℕ) (ρ : Env) : Prop :=
  ρ.vars "edge.i" ≤ indices.length ∧
  ρ.vars "edge.count" = indices.length ∧
  ρ.arrs "edge.indices" = indices ∧
  ρ.arrs "graph.edges" =
    markedPrefix N indices (ρ.vars "edge.i") ∧
  ρ.inp = tail

/-- The source code is independent of the graph and the circuit size. -/
def markAllEdges : Com :=
  .seq (.assign "edge.i" (.lit 0))
    (.while (.lt (.var "edge.i") (.var "edge.count"))
      CircuitEdgeMarkStepRAM.markEdgeStep)

private theorem markedPrefix_succ
    (N : ℕ) (indices : List ℕ) (i : ℕ)
    (hi : i < indices.length) :
    markedPrefix N indices (i + 1) =
      (markedPrefix N indices i).set indices[i] 1 := by
  simp only [markedPrefix]
  rw [List.take_succ_eq_append_getElem hi,
    List.foldl_append, List.foldl_cons,List.foldl_nil]

private theorem markedPrefix_finish
    (N : ℕ) (indices : List ℕ) :
    markedPrefix N indices indices.length =
      markEdgeIndices N indices := by
  simp [markedPrefix, markEdgeIndices]

/-- An exact costed run from an already loaded sparse edge array. -/
theorem markAllEdges_spec
    (N B : ℕ) (indices tail : List ℕ)
    (hB : 1 < B)
    (hcountB : indices.length < B)
    (hNB : N < B)
    (hpositions : ∀ p ∈ indices, p < N) :
    Spec B
      (fun σ =>
        σ.vars "edge.count" = indices.length ∧
        σ.arrs "edge.indices" = indices ∧
        σ.arrs "graph.edges" = List.replicate N 0 ∧
        σ.inp = tail)
      markAllEdges
      (fun σ τ =>
        τ.arrs "graph.edges" =
          markEdgeIndices N indices ∧
        τ.arrs "edge.indices" = indices ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (14 * indices.length + 6) := by
  let I := MarkerInvariant N indices tail
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "edge.i" < indices.length)
      CircuitEdgeMarkStepRAM.markEdgeStep
      (fun ρ υ => I υ ∧
        υ.vars "edge.i" = ρ.vars "edge.i" + 1)
      10 := by
    intro ρ ⟨⟨hle, hcount, hindices, hgraph, hinp⟩, hlt⟩
    let i := ρ.vars "edge.i"
    let p := indices[i]
    have hindex : (ρ.arrs "edge.indices")[i]? = some p := by
      simpa [hindices, i, p] using
        (List.getElem?_eq_getElem (l := indices) (i := i) hlt)
    have hpN : p < N :=
      hpositions p (List.getElem_mem hlt)
    have hpGraph : p < (ρ.arrs "graph.edges").length := by
      rw [hgraph, markedPrefix]
      have hlenFold : ∀ (l a : List ℕ),
          (l.foldl (fun arr q => arr.set q 1) a).length =
            a.length := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons q qs ih =>
            intro a
            simpa only [List.foldl_cons, List.length_set]
              using ih (a.set q 1)
      simpa [hlenFold] using hpN
    obtain ⟨υ, hr, hgraphυ, hindicesυ, hiυ,
        hinυ, _⟩ :=
      CircuitEdgeMarkStepRAM.markEdgeStep_run B i p ρ
        hB (by omega) (by omega) rfl hindex hpGraph
    have hcountυ : υ.vars "edge.count" = indices.length := by
      rw [hr.frame_var "edge.count" (by decide)]
      exact hcount
    have hmarkedυ : υ.arrs "graph.edges" =
        markedPrefix N indices (υ.vars "edge.i") := by
      rw [hgraphυ, hgraph, hiυ]
      exact (markedPrefix_succ N indices i hlt).symm
    refine ⟨υ, hr, ?_, ?_⟩
    · exact ⟨by omega, hcountυ, hindicesυ.trans hindices,
        hmarkedυ, hinυ.trans hinp⟩
    · exact hiυ
  have hle : ∀ ρ, I ρ →
      ρ.vars "edge.i" ≤ indices.length :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "edge.count" = indices.length :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "edge.i" "edge.count" I indices.length 10
    hcountB hle hcount hstep
  intro σ ⟨hcountσ, hindicesσ, hgraphσ, hinpσ⟩
  have hpre : I (σ.setVar "edge.i" 0) := by
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hindicesσ
    · simpa [Env.setVar, markedPrefix] using hgraphσ
    · simpa [Env.setVar] using hinpσ
  obtain ⟨τ, hr, hIτ, hcursor⟩ := hloop σ hpre
  rcases hIτ with ⟨_, _, hindicesτ, hgraphτ, hinpτ⟩
  refine ⟨τ, ?_, ?_, hindicesτ, hinpτ, ?_⟩
  · simpa [markAllEdges] using hr
  · rw [hgraphτ, hcursor,
      markedPrefix_finish]
  · exact hr.out_eq (by decide)

/-- The same fixed loop writes exactly the graph of a Pure Circuit. -/
theorem markCircuitGraph_spec
    {n m B : ℕ} (C : PureCircuit n m) (tail : List ℕ)
    (hB : 1 < B)
    (hcountB : (thresholdCircuitEdgeIndexList C).length < B)
    (hNB : n + m * 4 < B)
    (hgraphB : (n + m * 4) * (n + m * 4) < B) :
    Spec B
      (fun σ =>
        σ.vars "edge.count" =
          (thresholdCircuitEdgeIndexList C).length ∧
        σ.arrs "edge.indices" =
          thresholdCircuitEdgeIndexList C ∧
        σ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) * (n + m * 4)) 0 ∧
        σ.inp = tail)
      markAllEdges
      (fun σ τ =>
        τ.arrs "graph.edges" =
          graphEdgeWords (thresholdGraphOfPureCircuit C) ∧
        τ.arrs "edge.indices" =
          thresholdCircuitEdgeIndexList C ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (14 * (thresholdCircuitEdgeIndexList C).length + 6) := by
  have hpositions : ∀ p ∈ thresholdCircuitEdgeIndexList C,
      p < (n + m * 4) * (n + m * 4) :=
    thresholdCircuitEdgeIndexList_bound C
  intro σ hσ
  obtain ⟨τ, hr, harr, hindices, hinp, hout⟩ :=
    (markAllEdges_spec
      ((n + m * 4) * (n + m * 4)) B
      (thresholdCircuitEdgeIndexList C) tail
      hB hcountB hgraphB hpositions) σ hσ
  refine ⟨τ, hr, ?_, hindices, hinp, hout⟩
  rw [harr, markCircuitEdgeIndices_eq_graphEdgeWords]

end CircuitEdgeMarkLoopRAM
end FairDivision.FE.Hardness
