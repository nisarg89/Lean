import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalJunctions
import Algorithms.Complexity.EndOfLine.Words.EndOfLineFiniteCircuit
import Mathlib.Tactic

/-!
# Exact endpoint semantics of the routed binary graph

The geometric edge relation discards self-loops as well as inconsistent
pointer pairs. An active endpoint has exactly one incoming/outgoing edge.
The following proofs connect that geometric endpoint to the certificate's
existing raw End-of-Line mismatch relation and verify that the distinguished
source has one outgoing edge and no incoming edge. They do not replace the
remaining displacement-field or panchromatic-cluster extraction argument.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RoutedEndpoints

/-- The one possible retained outgoing edge of a node. -/
def HasOutgoing {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u : Fin N → Bool) : Prop := IsEdge P S u (S u)

/-- The one possible retained incoming edge of a node. -/
def HasIncoming {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u : Fin N → Bool) : Prop := IsEdge P S (P u) u

/-- Degree one in the actual loop-free graph, in either orientation. -/
def IsEndpoint {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u : Fin N → Bool) : Prop :=
  (HasIncoming P S u ∧ ¬ HasOutgoing P S u) ∨
    (HasOutgoing P S u ∧ ¬ HasIncoming P S u)

instance hasOutgoingDecidable {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u : Fin N → Bool) : Decidable (HasOutgoing P S u) :=
  inferInstanceAs (Decidable (IsEdge P S u (S u)))

instance hasIncomingDecidable {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u : Fin N → Bool) : Decidable (HasIncoming P S u) :=
  inferInstanceAs (Decidable (IsEdge P S (P u) u))

instance endpointDecidable {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u : Fin N → Bool) : Decidable (IsEndpoint P S u) := by
  unfold IsEndpoint
  infer_instance

/-- The usual End-of-Line source promise retains its first outgoing edge. -/
theorem source_hasOutgoing {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (source : Fin N → Bool)
    (hMoves : S source ≠ source) (hFirst : P (S source) = source) :
    HasOutgoing P S source := ⟨rfl, hFirst, Ne.symm hMoves⟩

/-- There is no loop-free edge entering the promised source. -/
theorem source_hasNoIncoming {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (source : Fin N → Bool)
    (hPred : P source = source) : ¬ HasIncoming P S source := by
  intro h
  exact h.2.2 hPred

/-- Every edge incident as an incoming edge is exactly the pointer-chosen
incoming candidate, rather than an alternative unenumerated graph edge. -/
theorem incoming_unique {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (h : IsEdge P S u v) : u = P v := h.2.1.symm

theorem outgoing_unique {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (h : IsEdge P S u v) : v = S u := h.1.symm

/-- Any active sink or source violates at least one raw circuit
consistency equation. Self-loop suppression cannot create a spurious
active endpoint whose two raw equations are both consistent. -/
theorem endpoint_rawMismatch {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u : Fin N → Bool)
    (h : IsEndpoint P S u) : P (S u) ≠ u ∨ S (P u) ≠ u := by
  rcases h with ⟨hIn, hNoOut⟩ | ⟨hOut, hNoIn⟩
  · left
    intro hConsistent
    apply hNoOut
    refine ⟨rfl, hConsistent, ?_⟩
    intro hLoop
    have hPred : P u = u := by simpa [← hLoop] using hConsistent
    exact hIn.2.2 hPred
  · right
    intro hConsistent
    apply hNoIn
    refine ⟨hConsistent, rfl, ?_⟩
    intro hLoop
    have hSucc : S u = u := by simpa [hLoop] using hConsistent
    exact hOut.2.2 hSucc.symm

/-- This is the exact existing finite End-of-Line answer predicate, with
the distinguished source exclusion stated explicitly. -/
theorem endpoint_solution {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u : Fin N → Bool) (hSource : u ≠ E.source)
    (hEndpoint : IsEndpoint E.predecessor E.successor u) : E.IsSolution u :=
  ⟨hSource, endpoint_rawMismatch E.predecessor E.successor u hEndpoint⟩

/-- Exact retained degree-one endpoint, excluding the distinguished source.
This retains more information than the raw inconsistent-pointer answer. -/
def IsNoninitialEndpoint {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u : Fin N → Bool) : Prop := u ≠ E.source ∧ IsEndpoint E.predecessor E.successor u

theorem IsNoninitialEndpoint.solution {N : ℕ} {E : FairDivision.FE.FiniteEOLInstance N}
    {u : Fin N → Bool} (h : IsNoninitialEndpoint E u) : E.IsSolution u :=
  endpoint_solution E u h.1 h.2

/-- A narrow node box names its endpoint by literal rational rounding.
This identifies the deterministic node decoder used after geometric
endpoint localization; it does not assume a decoder supplied by a caller. -/
def decodeNode {N : ℕ} (x : Fin 3 → Fin N → ℚ) : Fin N → Bool :=
  FiniteLocalRoutes.roundedBlock (x 0)

/-- Once an endpoint box has been located, its exact source-problem answer
is recovered by the fixed threshold decoder, in every graph component. -/
theorem decodeNode_solution {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin 3 → Fin N → ℚ) (u : Fin N → Bool) (r : ℚ) (hr : r < 1 / 4)
    (hBox : RationalJunctions.VertexTube x u r) (hSource : u ≠ E.source)
    (hEndpoint : IsEndpoint E.predecessor E.successor u) :
    E.IsSolution (decodeNode x) := by
  have hDecode : decodeNode x = u := RationalJunctions.rounded_vertex x u r hr hBox 0
  rw [hDecode]
  exact endpoint_solution E u hSource hEndpoint

/-- Literal box rounding preserves both the retained endpoint and the
source exclusion, before weakening to a raw mismatch answer. -/
theorem decodeNode_endpoint {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin 3 → Fin N → ℚ) (u : Fin N → Bool) (r : ℚ) (hr : r < 1 / 4)
    (hBox : RationalJunctions.VertexTube x u r) (hSource : u ≠ E.source)
    (hEndpoint : IsEndpoint E.predecessor E.successor u) :
    IsNoninitialEndpoint E (decodeNode x) := by
  have hDecode : decodeNode x = u := RationalJunctions.rounded_vertex x u r hr hBox 0
  rw [hDecode]
  exact ⟨hSource, hEndpoint⟩

end RoutedEndpoints
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
