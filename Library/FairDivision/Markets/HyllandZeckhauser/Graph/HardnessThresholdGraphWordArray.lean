import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordCodec
import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterRAM

/-!
# Dense numeric edge array for the FE source graph

The PPAD source word uses Boolean row-major edge bits. The IMP+ machine
uses the same bits as natural zero/one words. This leaf fixes the exact
array representation and reconstructs the typed threshold graph from it,
including self-loops.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM

def graphEdgeWords {n : ℕ} (G : ThresholdGraph n) : List ℕ :=
  bitWords (thresholdGraphEdgeBits G)

theorem graphEdgeWords_length {n : ℕ} (G : ThresholdGraph n) :
    (graphEdgeWords G).length = n * n := by
  simp [graphEdgeWords, bitWords, thresholdGraphEdgeBits]

theorem graphEdgeWords_at {n : ℕ} (G : ThresholdGraph n)
    (u v : Fin n) :
    (graphEdgeWords G)[(finProdFinEquiv (u, v)).val]'(by
      simpa [graphEdgeWords_length] using
        (finProdFinEquiv (u, v)).isLt) =
      bitWord (G.edge u v) := by
  simp only [graphEdgeWords, bitWords, List.getElem_map,
    thresholdGraphEdgeBits, List.getElem_ofFn, Fin.eta,
    Equiv.symm_apply_apply]

theorem graphEdgeWords_bound {n : ℕ} (G : ThresholdGraph n) :
    ∀ w ∈ graphEdgeWords G, w ≤ 1 := by
  intro w hw
  simp only [graphEdgeWords, bitWords, List.mem_map] at hw
  obtain ⟨b, _, rfl⟩ := hw
  cases b <;> decide

/-- A numeric edge array is decoded by testing each cell for the word
one. Malformed nonbinary words are handled by the later validity guard. -/
def thresholdGraphOfEdgeWords (n : ℕ) (edges : List ℕ) :
    ThresholdGraph n :=
  ⟨fun u v =>
    decide (edges.getD (finProdFinEquiv (u, v)).val 0 = 1)⟩

theorem bitWord_eq_one (b : Bool) :
    bitWord b = 1 ↔ b = true := by
  cases b <;> decide

/-- The numeric array of a canonical graph word reconstructs exactly
the source graph. -/
theorem thresholdGraphOfEdgeWords_encode {n : ℕ}
    (G : ThresholdGraph n) :
    thresholdGraphOfEdgeWords n (graphEdgeWords G) = G := by
  cases G with
  | mk edge =>
      change (⟨fun u v =>
        decide ((graphEdgeWords
          (⟨edge⟩ : ThresholdGraph n)).getD
            (finProdFinEquiv (u, v)).val 0 = 1)⟩ :
          ThresholdGraph n) = ⟨edge⟩
      congr 1
      funext u v
      have hidx : (finProdFinEquiv (u, v)).val < n * n :=
        (finProdFinEquiv (u, v)).isLt
      rw [List.getD_eq_getElem _ _
        (by simpa [graphEdgeWords_length] using hidx)]
      rw [graphEdgeWords_at]
      change decide (bitWord (edge u v) = 1) = edge u v
      cases edge u v <;> rfl

/-- The Boolean graph word and machine input word differ only by the
fixed, injective Boolean-to-natural representation. -/
theorem graphInputWord_eq_header_append_edges {n : ℕ}
    (G : ThresholdGraph n) :
    bitWords (thresholdGraphBits G) =
      bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
        graphEdgeWords G := by
  simp [thresholdGraphBits, graphEdgeWords,
    bitWords, List.map_append]

end FairDivision.FE.Hardness
