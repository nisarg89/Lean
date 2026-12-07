import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramCircuit
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFieldParameters

/-!
# Exact promised labels and every-answer decoding for the actual circuit

This separates the completed literal circuit construction from the geometric
mesh inequality. The only quantitative hypotheses in the mesh lemma are the
actual field's Lipschitz bound and the displayed mesh inequality. No circuit
realization, evaluation or runtime hypothesis is introduced.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE
open FairDivision.FE.Hardness

variable {N M gs gp : ℕ}

theorem fieldCircuit_promisedLabel (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun) (hM : 2 ≤ M) :
    (fieldCircuit C E.source M).promisedLabel hM =
      StrongSpernerDisplacement.label hM (FieldParameters.field E) := by
  change strongSpernerOfRaw hM (fieldCircuit C E.source M).rawLabel =
    strongSpernerOfRaw hM (StrongSpernerDisplacement.rawLabel (FieldParameters.field E))
  congr 1
  funext x i
  exact fieldCircuit_rawLabel C E hP hS M hM x i

/-- Every actual solution cluster of the literal circuit consists of genuine
EOL approximate-zero points when the explicit mesh inequality holds. -/
theorem fieldCircuit_solution_approx_zero (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (hM : 2 ≤ M) (L : ℚ)
    (hLip : StrongSpernerDisplacement.CoordinateLipschitzOnCube (FieldParameters.field E) L)
    (hMesh : L / (M - 1 : ℕ) ≤ FieldParameters.accuracy N)
    {K : ℕ} (points : Fin K → Fin (3 * N + 1) → Fin M)
    (hAnswer : ((fieldCircuit C E.source M).promisedLabel hM).IsSolution points) (k : Fin K) :
    ∀ i, |FieldParameters.field E (StrongSpernerDisplacement.gridPoint (points k)) i| ≤
      FieldParameters.accuracy N := by
  rw [fieldCircuit_promisedLabel C E hP hS hM] at hAnswer
  exact StrongSpernerDisplacement.solution_approx_zero_of_mesh hM (FieldParameters.field E)
    L (FieldParameters.accuracy N) (FieldParameters.inwardOnCube E) hLip hMesh points hAnswer k

theorem fieldCircuit_solution_decodes (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (hM : 2 ≤ M) (L : ℚ)
    (hLip : StrongSpernerDisplacement.CoordinateLipschitzOnCube (FieldParameters.field E) L)
    (hMesh : L / (M - 1 : ℕ) ≤ FieldParameters.accuracy N)
    {K : ℕ} (points : Fin K → Fin (3 * N + 1) → Fin M)
    (hAnswer : ((fieldCircuit C E.source M).promisedLabel hM).IsSolution points) (k : Fin K) :
    E.IsSolution (RoutedEndpoints.decodeNode (EndpointCaps.body
      (StrongSpernerDisplacement.gridPoint (points k)))) := by
  exact FieldParameters.approximate_zero_solution E _
    (fieldCircuit_solution_approx_zero C E hP hS hM L hLip hMesh points hAnswer k)

/-- Fixed total parser/first-point/rounded-block decoder. It makes no search
through EOL vertices and chooses no special accepted target witness. -/
def decodeCircuitAnswer (N M : ℕ) (word : List Bool) : Option (Fin N → Bool) :=
  (StrongSpernerDisplacement.firstAnswerPoint (N := 3 * N + 1) (M := M) (by omega) word).map
    (fun x => RoutedEndpoints.decodeNode (EndpointCaps.body x))

/-- Soundness quantifies over every accepted serialized target answer. -/
theorem every_fieldCircuit_answer_sound (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (hM : 2 ≤ M) (L : ℚ)
    (hLip : StrongSpernerDisplacement.CoordinateLipschitzOnCube (FieldParameters.field E) L)
    (hMesh : L / (M - 1 : ℕ) ≤ FieldParameters.accuracy N)
    (word : List Bool)
    (hAnswer : ((fieldCircuit C E.source M).promisedLabel hM).IsTwoSignAnswerWord word) :
    ∃ v, decodeCircuitAnswer N M word = some v ∧ E.IsSolution v := by
  rw [fieldCircuit_promisedLabel C E hP hS hM] at hAnswer
  obtain ⟨x, hx, hCube, hSmall⟩ := StrongSpernerDisplacement.firstAnswerPoint_sound
    (N := 3 * N + 1) (by omega) hM (FieldParameters.field E) L (FieldParameters.accuracy N)
    (FieldParameters.inwardOnCube E) hLip hMesh word hAnswer
  refine ⟨RoutedEndpoints.decodeNode (EndpointCaps.body x), ?_,
    FieldParameters.approximate_zero_solution E x hSmall⟩
  simp [decodeCircuitAnswer, hx]


/-- Every accepted target word decodes a retained degree-one endpoint. -/
theorem every_fieldCircuit_answer_endpoint (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (hM : 2 ≤ M) (L : ℚ)
    (hLip : StrongSpernerDisplacement.CoordinateLipschitzOnCube (FieldParameters.field E) L)
    (hMesh : L / (M - 1 : ℕ) ≤ FieldParameters.accuracy N)
    (word : List Bool)
    (hAnswer : ((fieldCircuit C E.source M).promisedLabel hM).IsTwoSignAnswerWord word) :
    ∃ v, decodeCircuitAnswer N M word = some v ∧ RoutedEndpoints.IsNoninitialEndpoint E v := by
  rw [fieldCircuit_promisedLabel C E hP hS hM] at hAnswer
  obtain ⟨x, hx, hCube, hSmall⟩ := StrongSpernerDisplacement.firstAnswerPoint_sound
    (N := 3 * N + 1) (by omega) hM (FieldParameters.field E) L (FieldParameters.accuracy N)
    (FieldParameters.inwardOnCube E) hLip hMesh word hAnswer
  refine ⟨RoutedEndpoints.decodeNode (EndpointCaps.body x), ?_,
    FieldParameters.approximate_zero_endpoint E x hSmall⟩
  simp [decodeCircuitAnswer, hx]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
