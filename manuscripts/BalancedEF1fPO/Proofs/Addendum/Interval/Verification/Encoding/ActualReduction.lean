import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.ActualPublicGrid
import Algorithms.Complexity.Kuhn.CircuitWitnesses.KuhnTopWitness
import Algorithms.Complexity.Kuhn.WordPrograms.CellVertexRecovery

/-! Compile the physical interval vertex labels and scan the actual retained cell. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ActualReduction
open FairDivision.Optimization Complexity RationalWordOpsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN SpernerND GameTheory.Complexity.Backend

abbrev W := List Bool

/-- The shared geometry program's interpretation on the original label packet. -/
structure PointerAgreement (P : FPWordPointerPair) where
  width : ∀ (source : W) (d q : ℕ),
    (P.ruler (KuhnMeshFrame.pack source d q)).length = kuhnNestedWordBits d q
  pointers : ∀ (source : W) {d q : ℕ} (top : SpernerColoring d q), 0 < d → 0 < q →
    (∀ p : Pt d q, ActualPublicGrid.colour (pair source (block (List.ofFn p.1))) =
      List.replicate (top.color p).val true) →
    ∀ v : W, v.length = kuhnNestedWordBits d q →
      P.predecessor (KuhnMeshFrame.pack source d q) v = (kuhnNestedColoringFromTop top).predecessorListSpec v ∧
      P.successor (KuhnMeshFrame.pack source d q) v = (kuhnNestedColoringFromTop top).successorListSpec v

noncomputable def source (P : FPWordPointerPair) := KuhnCircuitWitness.circuit P ∘ PublicVertexBank.frame

noncomputable def answer (z : W) := CellVertexRecovery.recover KuhnVertexWords.vertex ActualPublicGrid.owners
  RelationFNP.inner (pair (PublicVertexBank.frame (pairFst z)) (kuhnFlipSourceBit (pairSnd z)))

theorem source_fp (P : FPWordPointerPair) : source P ∈ FP := by
  exact mem_FP_comp ActualPublicGrid.physical.1 (KuhnCircuitWitness.circuit_fp P)

theorem answer_fp : answer ∈ FP := by
  have packet := mem_FP_pair (mem_FP_comp Cobham.fstBlock_mem_FP ActualPublicGrid.physical.1)
    (mem_FP_comp Cobham.sndBlock_mem_FP kuhnFlipSourceBit_mem_FP)
  exact mem_FP_comp packet (CellVertexRecovery.recover_fp KuhnVertexWords.vertex_fp
    ActualPublicGrid.physical.2.2 RelationFNP.inner_pred)

theorem solves {P : FPWordPointerPair} (agrees : PointerAgreement P)
    (I : IntegralInput) (y : W) (hm : 0 < I.m) (hn : 1 < I.n)
    (hy : rawEndOfLineRelation (source P I.word) y) : intervalRelation I.word (answer (pair I.word y)) := by
  rcases I with ⟨n, m, npos, v, lo, hi, had⟩
  change 0 < m at hm
  change 1 < n at hn
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ d =>
      let I : IntegralInput := ⟨d + 2, m, npos, v, lo, hi, had⟩
      change intervalRelation I.word (answer (pair I.word y))
      change rawEndOfLineRelation (source P I.word) y at hy
      let N := exactMesh (d + 2) m (upperQuota m hi) (NormalizedSeed.V I)
      obtain ⟨frame, hN, lab, proper, reads, cut⟩ := ActualPublicGrid.solves hm v lo hi had
      let top : SpernerColoring (d + 1) N := ⟨lab, fun p i h => h ▸ proper p⟩
      have encoded : PublicVertexBank.frame I.word = KuhnMeshFrame.pack I.word (d + 1) N := frame
      have legal (p : Pt (d + 1) N) :
          ActualPublicGrid.colour (pair I.word (block (List.ofFn p.1))) =
            List.replicate (top.color p).val true := reads p
      have hin : rawEndOfLineRelation (KuhnCircuitWitness.circuit P
          (KuhnMeshFrame.pack I.word (d + 1) N)) y := by
        simpa only [source, Function.comp_apply, encoded] using hy
      have transitions := agrees.pointers I.word top (Nat.succ_pos d) hN legal
      obtain ⟨cell, retained, rainbow⟩ := KuhnTopWitness.returned top hN P _ y
        (agrees.width _ _ _) (fun w hw => (transitions w hw).1) (fun w hw => (transitions w hw).2) hin
      have everyColour (i : Fin (d + 2)) : ∃ k, lab (cell.vertex k) = i := by
        have occurs : i ∈ cell.simplexVerts.image top.color := by
          rw [rainbow.2]
          exact Finset.mem_univ i
        obtain ⟨p, known, equal⟩ := Finset.mem_image.mp occurs
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (show p ∈ Finset.univ.image cell.vertex from known)
        exact ⟨k, equal⟩
      obtain ⟨_, _, accepted⟩ := CellVertexRecovery.retained I.word (kuhnFlipSourceBit y)
        (fun k => block (List.ofFn (cell.vertex k).1)) KuhnVertexWords.vertex ActualPublicGrid.owners
        RelationFNP.inner (by
          intro k
          rw [← retained]
          exact KuhnTopWitness.reads I.word cell k) (cut cell everyColour)
      have pass : RelationFNP.inner (pair I.word (answer (pair I.word y))) := by
        simpa only [answer, pairFst_pair, pairSnd_pair, encoded] using accepted
      obtain ⟨A, word, good⟩ := (RelationFNP.inner_correct I _).mp pass
      exact Or.inl ⟨I, A, rfl, word, good⟩

end FairDivision.FE.MixedManna.Interval.ActualReduction
