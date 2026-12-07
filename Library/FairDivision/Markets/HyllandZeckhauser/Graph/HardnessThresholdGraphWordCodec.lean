import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdRationalCheck
import ArithmeticPrograms.Rational.RationalDimensionStream

/-!
# Dense Boolean word encoding of threshold graphs

A graph is encoded by a framed vertex count followed by exactly n² directed
edge bits in row-major order. A prefix decoder returns the remaining suffix.
The dense format represents self-loops and has no duplicate-edge ambiguity.
It is the finite source-input format for the FE threshold search problem.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Edge bits indexed by Mathlib's row-major finite-product equivalence. -/
def thresholdGraphEdgeBits {n : ℕ} (G : ThresholdGraph n) : List Bool :=
  List.ofFn fun k : Fin (n * n) =>
    G.edge (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- There is exactly one bit for each ordered pair of vertices. -/
theorem thresholdGraphEdgeBits_length {n : ℕ} (G : ThresholdGraph n) :
    (thresholdGraphEdgeBits G).length = n * n := by
  simp [thresholdGraphEdgeBits]

/-- Recover the typed graph from the dense edge field. The default is read
only on malformed short input; canonical encodings always have n² bits. -/
def thresholdGraphOfEdgeBits (n : ℕ) (edges : List Bool) :
    ThresholdGraph n :=
  ⟨fun i j => edges.getD (finProdFinEquiv (i, j)).val false⟩

/-- Reconstructing the canonical dense field gives the original graph. -/
theorem thresholdGraphOfEdgeBits_encode {n : ℕ}
    (G : ThresholdGraph n) :
    thresholdGraphOfEdgeBits n (thresholdGraphEdgeBits G) = G := by
  cases G with
  | mk edge =>
      change (⟨fun i j =>
        (thresholdGraphEdgeBits (⟨edge⟩ : ThresholdGraph n)).getD
          (finProdFinEquiv (i, j)).val false⟩ : ThresholdGraph n) = ⟨edge⟩
      congr 1
      funext i j
      have hidx : (finProdFinEquiv (i, j)).val < n * n :=
        (finProdFinEquiv (i, j)).isLt
      rw [List.getD_eq_getElem _ _ (by simpa [thresholdGraphEdgeBits] using hidx)]
      simp only [thresholdGraphEdgeBits, List.getElem_ofFn, Fin.eta,
        Equiv.symm_apply_apply]

/-- The full graph instance word. -/
def thresholdGraphBits {n : ℕ} (G : ThresholdGraph n) : List Bool :=
  FairDivision.FE.lengthPrefixedNatBits n ++ thresholdGraphEdgeBits G

/-- Decode one graph and leave any following word untouched. -/
def decodeThresholdGraphPrefix (bits : List Bool) :
    Option (Σ n : ℕ, ThresholdGraph n × List Bool) := do
  let (n, rest) ← FairDivision.FE.decodeLengthPrefixedNatPrefix bits
  if n * n ≤ rest.length then
    pure ⟨n, (thresholdGraphOfEdgeBits n (rest.take (n * n)),
      rest.drop (n * n))⟩
  else
    none

/-- A graph followed by arbitrary data decodes exactly to that graph and
leaves the following data. -/
theorem decodeThresholdGraphPrefix_append {n : ℕ}
    (G : ThresholdGraph n) (tail : List Bool) :
    decodeThresholdGraphPrefix (thresholdGraphBits G ++ tail) =
      some ⟨n, (G, tail)⟩ := by
  have hlen := thresholdGraphEdgeBits_length G
  unfold decodeThresholdGraphPrefix thresholdGraphBits
  rw [List.append_assoc,
    FairDivision.FE.decodeLengthPrefixedNatPrefix_append]
  have hle : n * n ≤ (thresholdGraphEdgeBits G ++ tail).length := by
    simp [hlen]
  have hTake : (thresholdGraphEdgeBits G).take (n*n)=thresholdGraphEdgeBits G := by
    simpa only [hlen] using List.take_length (l := thresholdGraphEdgeBits G)
  have hDrop : (thresholdGraphEdgeBits G).drop (n*n)=[] := by
    simpa only [hlen] using List.drop_length (l := thresholdGraphEdgeBits G)
  simp [hle,hTake,hDrop, List.take_append_of_le_length (le_of_eq hlen.symm),
    List.drop_append_of_le_length (le_of_eq hlen.symm), hlen,
    thresholdGraphOfEdgeBits_encode]

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- Exact bit count for the graph's framed dimension and dense edge field. -/
theorem thresholdGraphBits_length {v : ℕ} (G : ThresholdGraph v) :
    (thresholdGraphBits G).length =
      2 * Nat.size v + 1 + v * v := by
  simp only [thresholdGraphBits, List.length_append,
    FairDivision.FE.lengthPrefixedNatBits_length,
    thresholdGraphEdgeBits_length]

/-- Every canonical dense graph word has at least as many bits as vertices.
This permits a uniform raw-word guard in later total market encoders. -/
theorem thresholdGraphBits_vertex_le_length {n : ℕ}
    (G : ThresholdGraph n) :
    n ≤ (thresholdGraphBits G).length := by
  rw [thresholdGraphBits_length]
  have hsq : n ≤ n * n := n.le_mul_self
  omega

end FairDivision.FE.Hardness
