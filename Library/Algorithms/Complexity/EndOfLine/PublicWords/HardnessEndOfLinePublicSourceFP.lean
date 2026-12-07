import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicSourceSemantics
import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicSourceTableAgreement
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitEOL
import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineRoutedEndpoints
import ArithmeticPrograms.LinearProgramming.WordAdapters.NormalizedSourceFromExistingScalarEvaluationProvider
import Mathlib.Tactic

/-!
# Canonical GameTheory EOL public source to the actual internal field input

The source function is total machine FP and emits exactly UniformInput.encode
of the explicitly normalized finite circuit pair and zero source word. The
upstream source-promise flag is reused. Under its accepted promise, the typed
pair is a genuine CircuitEOLInstance. Exclusive retained endpoints transport
back to the exact public endOfLineRelation, including the designated source
exclusion. No raw-mismatch/endpoint converse is assumed.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PublicSourceFP

open Complexity
open GameTheory.Complexity.Backend
open PublicSourceSemantics

abbrev Word := List Bool

def sourceBits : Word → Word := PublicSourceTable.encode

def sourceZero (input : Word) : Fin (PublicSourceTable.bits input) → Bool := fun _ => false

theorem word_list_injective {N : ℕ} : Function.Injective (@eolWordToList N) := by
  change Function.Injective (List.ofFn : (Fin N → Bool) → List Bool)
  exact List.ofFn_injective

@[simp] theorem word_list_eq_iff {N : ℕ} (x y : Fin N → Bool) : eolWordToList x = eolWordToList y ↔ x = y := by
  change List.ofFn x = List.ofFn y ↔ x = y
  exact List.ofFn_inj

@[simp] theorem sourceZero_list (input : Word) :
    eolWordToList (sourceZero input) = endOfLineOrigin input := by
  change List.ofFn (fun _ : Fin (endOfLineWidth input) => false) =
    List.replicate (endOfLineWidth input) false
  exact List.ofFn_const _ false

/-- The exact canonical public source encoder is one total FP function. -/
theorem source_mem_FP : sourceBits ∈ FP := PublicSourceTable.encode_mem_FP

/-- Its output agrees byte-for-byte with the typed field compiler input. -/
theorem source_on_word (input : Word) : sourceBits input =
    FieldProgram.UniformInput.encode (PublicSourceScoped.circuits input) (sourceZero input) :=
  PublicSourceTableAgreement.encode_eq_uniformInput input

/-- Reuse the existing upstream source flag and its actual machine. -/
theorem sourceValid_pred : FPPred endOfLineSourceValid := by
  have hFlag : endOfLineSourceFlag ∈ FP :=
    (FEBlueprint.NormalizedSourceFromExisting.native_source_flags_FP_of_vector
      (FEBlueprint.NormalizedSourceFromExisting.native_vector_FP_of_scalar_evaluation
        FEBlueprint.NormalizedSourceFromExisting.native_scalar_evaluation_mem_P)).1
  have hWord : (fun input : Word => [(endOfLineSourceFlag input).getD 0 false]) ∈ FP := by
    apply mem_FP_of_eq hFlag
    intro input
    rcases endOfLineSourceFlag_flag input with hTrue | hFalse
    · simp [hTrue]
    · simp [hFalse]
  apply (FPPred.of_flag hWord).of_iff
  intro input
  rcases endOfLineSourceFlag_flag input with hTrue | hFalse
  · simp only [hTrue, List.getD_cons_zero]
    exact (iff_true_intro ((endOfLineSourceFlag_accept input).mp hTrue)).symm
  · simp only [hFalse, List.getD_cons_zero, Bool.false_eq_true]
    exact (iff_false_intro (fun h => by have h' := (endOfLineSourceFlag_accept input).mpr h; simp [hFalse] at h')).symm

/-- A promised canonical source gives the actual finite circuit instance
consumed by the field geometry, with no chosen circuit representation. -/
def promisedInstance (input : Word) (hSource : endOfLineSourceValid input) :
    CircuitEOLInstance (PublicSourceTable.bits input) (PublicSourceTable.gateCount input) (PublicSourceTable.gateCount input) where
  circuits := PublicSourceScoped.circuits input
  source := sourceZero input
  sourcePred := by
    apply word_list_injective
    rw [PublicSourceSemantics.predecessor_eval, sourceZero_list]
    exact hSource.1
  sourceMoves := by
    intro hSame
    apply hSource.2.1
    have h := PublicSourceSemantics.successor_eval input (sourceZero input)
    rw [hSame, sourceZero_list] at h
    exact h.symm
  firstEdgeValid := by
    apply word_list_injective
    rw [PublicSourceSemantics.predecessor_eval, PublicSourceSemantics.successor_eval, sourceZero_list]
    exact hSource.2.2

/-- A valid EOL source cannot have zero width. -/
theorem bits_positive (input : Word) (hSource : endOfLineSourceValid input) : 0 < PublicSourceTable.bits input := by
  by_contra hNot
  have hZero : PublicSourceTable.bits input = 0 := by omega
  have hAll : ∀ x y : Fin (PublicSourceTable.bits input) → Bool, x = y := by
    intro x y
    funext i
    have h := i.isLt
    omega
  exact (promisedInstance input hSource).sourceMoves (hAll _ _)

/-- Exact retained outgoing-edge transport for every public input. -/
theorem outgoing_iff (input : Word) (v : Fin (PublicSourceTable.bits input) → Bool) :
    GameTheory.Math.EndOfLine.HasSuccessor (endOfLinePredecessor input) (endOfLineSuccessor input) (eolWordToList v) ↔
      RoutedEndpoints.HasOutgoing (PublicSourceScoped.circuits input).predecessorFun
        (PublicSourceScoped.circuits input).successorFun v := by
  unfold GameTheory.Math.EndOfLine.HasSuccessor
  rw [← PublicSourceSemantics.successor_eval input v,
    ← PublicSourceSemantics.predecessor_eval input ((PublicSourceScoped.circuits input).successorFun v)]
  simp only [word_list_eq_iff, ne_eq]
  simp only [RoutedEndpoints.HasOutgoing, IsEdge, eq_self_iff_true, true_and, and_true]
  constructor
  · rintro ⟨hMove, hInverse⟩
    exact ⟨hInverse, Ne.symm hMove⟩
  · rintro ⟨hInverse, hMove⟩
    exact ⟨Ne.symm hMove, hInverse⟩

/-- Exact retained incoming-edge transport for every public input. -/
theorem incoming_iff (input : Word) (v : Fin (PublicSourceTable.bits input) → Bool) :
    GameTheory.Math.EndOfLine.HasPredecessor (endOfLinePredecessor input) (endOfLineSuccessor input) (eolWordToList v) ↔
      RoutedEndpoints.HasIncoming (PublicSourceScoped.circuits input).predecessorFun
        (PublicSourceScoped.circuits input).successorFun v := by
  unfold GameTheory.Math.EndOfLine.HasPredecessor
  rw [← PublicSourceSemantics.predecessor_eval input v,
    ← PublicSourceSemantics.successor_eval input ((PublicSourceScoped.circuits input).predecessorFun v)]
  simp only [word_list_eq_iff, ne_eq]
  simp only [RoutedEndpoints.HasIncoming, IsEdge, eq_self_iff_true, true_and, and_true]
  constructor
  · rintro ⟨hMove, hInverse⟩
    exact ⟨hInverse, hMove⟩
  · rintro ⟨hInverse, hMove⟩
    exact ⟨hMove, hInverse⟩

/-- Exclusive degree-one endpoints, as required by the canonical public
relation, agree exactly with the graph used by the field construction. -/
theorem endpoint_iff (input : Word) (v : Fin (PublicSourceTable.bits input) → Bool) :
    GameTheory.Math.EndOfLine.IsEndpoint (endOfLinePredecessor input) (endOfLineSuccessor input) (eolWordToList v) ↔
      RoutedEndpoints.IsEndpoint (PublicSourceScoped.circuits input).predecessorFun
        (PublicSourceScoped.circuits input).successorFun v := by
  rw [GameTheory.Math.EndOfLine.IsEndpoint, outgoing_iff, incoming_iff]
  unfold RoutedEndpoints.IsEndpoint
  tauto

/-- A noninitial retained graph endpoint is the exact accepted public EOL
witness, with all width and pointer requirements discharged. -/
theorem endpoint_relation (input : Word) (hSource : endOfLineSourceValid input)
    (v : Fin (PublicSourceTable.bits input) → Bool) (hNe : v ≠ sourceZero input)
    (hEndpoint : RoutedEndpoints.IsEndpoint (PublicSourceScoped.circuits input).predecessorFun
      (PublicSourceScoped.circuits input).successorFun v) : endOfLineRelation input (eolWordToList v) := by
  have hWidth : (eolWordToList v).length = endOfLineWidth input := by
    change (List.ofFn v).length = PublicSourceTable.bits input
    exact List.length_ofFn
  refine Or.inl ⟨hSource, hWidth, ?_, (endpoint_iff input v).mpr hEndpoint⟩
  intro hZero
  apply hNe
  apply word_list_injective
  simpa only [sourceZero_list] using hZero

/-- On invalid source promises the exact canonical relation accepts the
empty witness, using the existing upstream convention. -/
theorem invalid_source_relation (input : Word) (hSource : ¬ endOfLineSourceValid input) :
    endOfLineRelation input [] := Or.inr ⟨hSource, rfl⟩

end PublicSourceFP
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
