import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphTransposeLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix

/-!
# Canonical numeric degree arrays of the FE source graph

The market descriptor producer uses one outdegree and one indegree word
per vertex.  Both lists are obtained from the same row-scan program,
the second after transposing the dense edge array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The target of a row-by-row degree scan. -/
def graphOutDegreeWords {n : ℕ} (G : ThresholdGraph n) :
    List ℕ :=
  List.ofFn (fun u : Fin n => (G.outNeighbors u).card)

/-- The target of a row-by-row scan of the transposed graph. -/
def graphInDegreeWords {n : ℕ} (G : ThresholdGraph n) :
    List ℕ :=
  graphOutDegreeWords G.transpose

theorem graphOutDegreeWords_length {n : ℕ}
    (G : ThresholdGraph n) :
    (graphOutDegreeWords G).length = n := by
  simp [graphOutDegreeWords]

theorem graphOutDegreeWords_at {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n) :
    (graphOutDegreeWords G)[u.val]'(by
      simpa [graphOutDegreeWords_length] using u.isLt) =
      (G.outNeighbors u).card := by
  simp [graphOutDegreeWords]

theorem graphInDegreeWords_length {n : ℕ}
    (G : ThresholdGraph n) :
    (graphInDegreeWords G).length = n := by
  simpa [graphInDegreeWords] using
    graphOutDegreeWords_length G.transpose

theorem graphInDegreeWords_at {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n) :
    (graphInDegreeWords G)[u.val]'(by
      simpa [graphInDegreeWords_length] using u.isLt) =
      (G.inNeighbors u).card := by
  simpa [graphInDegreeWords,
    G.transpose_outNeighbors] using
    graphOutDegreeWords_at G.transpose u

theorem graphOutDegreeWords_eq_numeric {n : ℕ}
    (G : ThresholdGraph n) :
    graphOutDegreeWords G =
      numericOutDegreeWords n (graphEdgeWords G) := by
  apply List.ext_getElem
  · simp [graphOutDegreeWords, numericOutDegreeWords]
  · intro i hi hj
    let u : Fin n := ⟨i, by
      simpa [graphOutDegreeWords_length] using hi⟩
    simpa [u, numericOutDegreeWords,
      numericOutDegree_graphEdgeWords] using
      (graphOutDegreeWords_at G u)

theorem graphInDegreeWords_eq_numeric {n : ℕ}
    (G : ThresholdGraph n) :
    graphInDegreeWords G =
      numericInDegreeWords n (graphEdgeWords G) := by
  apply List.ext_getElem
  · simp [graphInDegreeWords_length, numericInDegreeWords]
  · intro i hi hj
    let u : Fin n := ⟨i, by
      simpa [graphInDegreeWords_length] using hi⟩
    simpa [u, numericInDegreeWords,
      numericInDegree_graphEdgeWords] using
      (graphInDegreeWords_at G u)

end FairDivision.FE.Hardness
