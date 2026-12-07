import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeMarkLoopRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitPaddedIndexArray
import Mathlib.Tactic

/-!
# Sparse graph marking from a padded index bank

Each source gate has room for seven edge indices, but a particular
gadget may write fewer. The physical marker reads only `edge.count`
positions. Its correctness therefore depends on the used prefix, not
on equality of the complete allocated array. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitPaddedEdgeMarkerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitEdgeMarkLoopRAM

/-- Loop invariant for the first `used.length` cells of a persistent
possibly larger sparse index bank. -/
def PaddedMarkerInvariant
    (N : ℕ) (used bank tail : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "edge.i" ≤ used.length ∧
  ρ.vars "edge.count" = used.length ∧
  ρ.arrs "edge.indices" = bank ∧
  ρ.arrs "graph.edges" =
    markedPrefix N used
      (ρ.vars "edge.i") ∧
  ρ.inp = tail

private theorem markedPrefix_padded_succ
    (N : ℕ) (used : List ℕ)
    (i : ℕ) (hi : i < used.length) :
    markedPrefix N used (i + 1) =
      (markedPrefix N used i).set
        used[i] 1 := by
  simp only [markedPrefix, List.take_succ_eq_append_getElem hi,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The existing fixed marker loop consumes the designated prefix of
the sparse bank and leaves its unused capacity untouched. -/
theorem markAllEdges_padded_spec
    (N B : ℕ)
    (used bank tail : List ℕ)
    (hB : 1 < B)
    (hcountB : used.length < B)
    (hNB : N < B)
    (hpositions : ∀ p ∈ used, p < N)
    (hentries : ∀ i,
      (hi : i < used.length) →
        bank[i]? = some used[i]) :
    Spec B
      (fun σ =>
        σ.vars "edge.count" =
          used.length ∧
        σ.arrs "edge.indices" = bank ∧
        σ.arrs "graph.edges" =
          List.replicate N 0 ∧
        σ.inp = tail)
      markAllEdges
      (fun σ τ =>
        τ.arrs "graph.edges" =
          markEdgeIndices N used ∧
        τ.arrs "edge.indices" = bank ∧
        τ.inp = tail ∧
        τ.out = σ.out)
      (14 * used.length + 6) := by
  let I :=
    PaddedMarkerInvariant
      N used bank tail
  have hstep : Spec B
      (fun ρ =>
        I ρ ∧
        ρ.vars "edge.i" < used.length)
      CircuitEdgeMarkStepRAM.markEdgeStep
      (fun ρ υ =>
        I υ ∧
        υ.vars "edge.i" =
          ρ.vars "edge.i" + 1)
      10 := by
    intro ρ
      ⟨⟨hle, hcount, hbank,
        hgraph, hinp⟩, hlt⟩
    let i := ρ.vars "edge.i"
    let p := used[i]
    have hindex :
        (ρ.arrs "edge.indices")[i]? =
          some p := by
      simpa [hbank, i, p] using
        hentries i hlt
    have hpN : p < N :=
      hpositions p (List.getElem_mem hlt)
    have hpGraph :
        p < (ρ.arrs "graph.edges").length := by
      rw [hgraph, markedPrefix]
      have hlenFold :
          ∀ (xs a : List ℕ),
            (xs.foldl
              (fun arr q => arr.set q 1)
              a).length = a.length := by
        intro xs
        induction xs with
        | nil => intro a; simp
        | cons q qs ih =>
            intro a
            simpa only [List.foldl_cons,
              List.length_set] using
              ih (a.set q 1)
      simpa [hlenFold] using hpN
    obtain ⟨υ, hrEdge, hgraphυ,
        hbankυ, hiυ, hinυ, _⟩ :=
      CircuitEdgeMarkStepRAM.markEdgeStep_run
        B i p ρ hB (by omega)
        (by omega) rfl hindex hpGraph
    have hcountυ :
        υ.vars "edge.count" =
          used.length := by
      rw [hrEdge.frame_var
        "edge.count" (by decide)]
      exact hcount
    have hmarkedυ :
        υ.arrs "graph.edges" =
          markedPrefix N used
            (υ.vars "edge.i") := by
      rw [hgraphυ, hgraph, hiυ]
      exact
        (markedPrefix_padded_succ
          N used i hlt).symm
    refine ⟨υ, hrEdge, ?_, ?_⟩
    · exact ⟨by omega, hcountυ,
        by simpa [hbank] using hbankυ,
        hmarkedυ, hinυ.trans hinp⟩
    · exact hiυ
  have hle : ∀ ρ, I ρ →
      ρ.vars "edge.i" ≤
        used.length :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "edge.count" =
        used.length :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "edge.i" "edge.count"
    I used.length 10
    hcountB hle hcount hstep
  intro σ ⟨hcountσ, hbankσ,
    hgraphσ, hinpσ⟩
  have hpre :
      I (σ.setVar "edge.i" 0) := by
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hbankσ
    · simpa [Env.setVar, markedPrefix]
        using hgraphσ
    · simpa [Env.setVar] using hinpσ
  obtain ⟨τ, hr, hIτ, hcursor⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, hbankτ, hgraphτ,
      hinpτ⟩
  refine ⟨τ, ?_, ?_, hbankτ,
    hinpτ, ?_⟩
  · simpa [markAllEdges] using hr
  · rw [hgraphτ, hcursor]
    simp [markedPrefix, markEdgeIndices]
  · exact hr.out_eq (by decide)

end CircuitPaddedEdgeMarkerRAM
end FairDivision.FE.Hardness
