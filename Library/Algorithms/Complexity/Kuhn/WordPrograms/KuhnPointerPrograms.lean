import Algorithms.Complexity.Kuhn.Combinatorics.KuhnCellOrientation
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnRawCandidateOrder
import Algorithms.Complexity.Kuhn.CircuitWitnesses.GameTheoryPointerBridge
import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP
import ArithmeticPrograms.Machines.FPWordPredicates

/-! Uniform predecessor and successor maps using raw slots and the actual colour procedure. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnPointerPrograms
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN

abbrev W := List Bool

structure Attempt where
  run : W → W
  physical : run ∈ FP
  exact_run : ∀ {d q : ℕ} (source vertex : W), vertex.length = kuhnNestedWordBits d q → ∀ k : ℕ,
    run (child (pair (KuhnMeshFrame.pack source d q) vertex) k) =
      match (kuhnRecursiveStateFromList? d q vertex).bind (fun s => (kuhnRawLocalCandidates s)[k]?.join) with
      | none => [false]
      | some s => true :: kuhnRecursiveStateToList s

def count (z : W) := KuhnMeshFrame.dim (pairFst z) + 4

def slot (u : W) := (pairSnd u).length

def candidate (A : Attempt) (u : W) := (A.run u).drop 1

def target (A : Attempt) (u : W) := pair (pairFst (pairFst u)) (candidate A u)

def successful (A : Attempt) (u : W) : Prop :=
  (A.run u).getD 0 false = true ∧ (candidate A u).length = (pairSnd (pairFst u)).length

noncomputable def outgoingHit (A : Attempt) (label : W → W) (u : W) : Prop :=
  let z := pairFst u
  let dim := KuhnCellLabels.dimension z
  successful A u ∧ ((pairSnd z).getD 0 false = true ∨
    (0 < slot u ∧ slot u ≤ dim + 1 ∧ KuhnFacetOrientation.negative label (child z (slot u - 1))) ∨
    (slot u = dim + 2 ∧ KuhnCellOrientation.rainbow label z ∧ KuhnCellOrientation.hasPositive label z) ∨
    (slot u = dim + 3 ∧ KuhnCellOrientation.rainbow label (target A u) ∧
      KuhnCellOrientation.hasNegative label (target A u)))

noncomputable def scan (A : Attempt) (test : W → Prop) (z : W) : W := by
  classical
  exact if ∃ k < count z, test (child z k) then
    BoundedCandidateSearchFP.output count test (candidate A) z else pairSnd z

noncomputable def outgoing (A : Attempt) (label : W → W) := scan A (outgoingHit A label)

noncomputable def incomingHit (A : Attempt) (label : W → W) (u : W) : Prop :=
  successful A u ∧ candidate A u ≠ pairSnd (pairFst u) ∧ outgoing A label (target A u) = pairSnd (pairFst u)

noncomputable def incoming (A : Attempt) (label : W → W) := scan A (incomingHit A label)

private theorem candidate_fp (A : Attempt) : candidate A ∈ FP :=
  drop_mem_FP A.physical (UnaryFn.const 1)

private theorem scan_fp (A : Attempt) {test : W → Prop} (ht : FPPred test) : scan A test ∈ FP := by
  classical
  have hn : UnaryFn count := (KuhnMeshFrame.dim_unary.comp Cobham.fstBlock_mem_FP).add (UnaryFn.const 4)
  exact (FPPred.exists_lt hn ht).ite_mem_FP
    (BoundedCandidateSearchFP.output_fp hn ht (candidate_fp A)) Cobham.sndBlock_mem_FP

theorem physical (A : Attempt) {label : W → W} (hf : label ∈ FP) :
    outgoing A label ∈ FP ∧ incoming A label ∈ FP := by
  classical
  have first := Cobham.fstBlock_mem_FP
  have second := Cobham.sndBlock_mem_FP
  have item := mem_FP_comp first second
  have destination : target A ∈ FP := mem_FP_pair (mem_FP_comp first first) (candidate_fp A)
  have resultOK : FPPred (successful A) :=
    (FPPred.getBit A.physical (UnaryFn.const 0)).and
      (FPPred.eq (UnaryFn.length (candidate_fp A)) (UnaryFn.length item))
  have source := FPPred.getBit item (UnaryFn.const 0)
  have index : UnaryFn slot := UnaryFn.index
  have dim := KuhnCellLabels.dimension_unary.comp first
  obtain ⟨negative, _⟩ := KuhnFacetOrientation.physical hf
  obtain ⟨rainbow, positiveDoor, negativeDoor⟩ := KuhnCellOrientation.physical hf
  have lateral := (FPPred.lt (UnaryFn.const 0) index).and
    ((FPPred.le index (dim.add (UnaryFn.const 1))).and
      (negative.comp (mem_FP_pair first (index.sub (UnaryFn.const 1)).mem_FP)))
  have lift := (FPPred.eq index (dim.add (UnaryFn.const 2))).and
    ((rainbow.comp first).and (positiveDoor.comp first))
  have drop := (FPPred.eq index (dim.add (UnaryFn.const 3))).and
    ((rainbow.comp destination).and (negativeDoor.comp destination))
  have ht : FPPred (outgoingHit A label) := resultOK.and (source.or (lateral.or (lift.or drop)))
  have ho : outgoing A label ∈ FP := scan_fp A ht
  refine ⟨ho, scan_fp A ?_⟩
  exact resultOK.and ((FPWordPredicates.wordEq (candidate_fp A) item).not.and
    (FPWordPredicates.wordEq (mem_FP_comp destination ho) item))

theorem scan_select (A : Attempt) (test : W → Prop) (z : W) (good : W → Prop)
    (found : ∃ k < count z, test (child z k))
    (sound : ∀ k < count z, test (child z k) → good (candidate A (child z k))) :
    good (scan A test z) := by
  classical
  simpa only [scan, if_pos found] using
    BoundedCandidateSearchFP.correct count test (candidate A) good z found sound

theorem scan_default (A : Attempt) (test : W → Prop) (z : W)
    (failed : ¬∃ k < count z, test (child z k)) : scan A test z = pairSnd z := by
  classical
  simp [scan, failed]

private theorem scan_length (A : Attempt) (test : W → Prop) (z : W)
    (valid : ∀ u, test u → successful A u) : (scan A test z).length = (pairSnd z).length := by
  by_cases found : ∃ k < count z, test (child z k)
  · exact scan_select A test z (fun w => w.length = (pairSnd z).length) found (by
      intro k _ hit
      simpa [child] using (valid _ hit).2)
  · rw [scan_default A test z found]

theorem lengths (A : Attempt) (label : W → W) (z : W) :
    (outgoing A label z).length = (pairSnd z).length ∧
      (incoming A label z).length = (pairSnd z).length := by
  exact ⟨scan_length A (outgoingHit A label) z (fun _ h => h.1),
    scan_length A (incomingHit A label) z (fun _ h => h.1)⟩

end FairDivision.FE.MixedManna.KuhnPointerPrograms
