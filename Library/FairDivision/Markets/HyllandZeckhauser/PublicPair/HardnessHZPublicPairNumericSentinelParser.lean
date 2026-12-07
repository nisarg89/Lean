import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairTripleSentinelSplice
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthAllWordSelector
import Mathlib.Tactic

/-!
# Exact total numeric parser for the two public pair sentinels

The graph product's public output is an ordinary natural-word list
`source bits ++ [2] ++ graph bits ++ [2] ++ answer bits`. All three
payload segments are Boolean numeric words, so numeric 2 is absent
inside them. This module gives a total pure parser and proves exact
round-trip splitting, including empty and malformed source words.
It supplies the behavioral target for a fixed RAM implementation;
it does not itself claim a machine-time bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairNumericSentinelParser

open LiteralBitEmitterRAM
open HZPublicPairTripleSentinelSplice
open HZDimensionGraphLengthAllWordSelector
open CircuitTotalGraphRAMExecution

/-- No Boolean numeric word contains the numeric sentinel 2. -/
theorem two_not_mem_bitWords (bits : List Bool) :
    2 ∉ bitWords bits := by
  intro h
  obtain ⟨b, _, hb⟩ := List.mem_map.mp h
  cases b <;> simp [bitWord] at hb

def beforeTwo (xs : List ℕ) : List ℕ :=
  xs.takeWhile (· != 2)

def afterTwo (xs : List ℕ) : List ℕ :=
  (xs.dropWhile (· != 2)).drop 1

private theorem beforeTwo_append
    («prefix» tail : List ℕ) (h : 2 ∉ «prefix») :
    beforeTwo («prefix» ++ 2 :: tail) = «prefix» := by
  induction «prefix» with
  | nil => simp [beforeTwo]
  | cons a rest ih =>
      have ha : a ≠ 2 := by
        intro heq
        apply h
        simp [heq]
      have hrest : 2 ∉ rest := by
        intro hm
        apply h
        simp [hm]
      simpa [beforeTwo, List.takeWhile, ha]
        using ih hrest

private theorem afterTwo_append
    («prefix» tail : List ℕ) (h : 2 ∉ «prefix») :
    afterTwo («prefix» ++ 2 :: tail) = tail := by
  induction «prefix» with
  | nil => simp [afterTwo]
  | cons a rest ih =>
      have ha : a ≠ 2 := by
        intro heq
        apply h
        simp [heq]
      have hrest : 2 ∉ rest := by
        intro hm
        apply h
        simp [hm]
      simpa [afterTwo, List.dropWhile, ha]
        using ih hrest

/-- Both unique numeric sentinels are recovered exactly. -/
theorem split_three_bitWords
    (source graph answer : List Bool) :
    let xs := bitWords source ++ 2 ::
      bitWords graph ++ 2 :: bitWords answer
    beforeTwo xs = bitWords source ∧
    beforeTwo (afterTwo xs) = bitWords graph ∧
    afterTwo (afterTwo xs) = bitWords answer := by
  have hsource := two_not_mem_bitWords source
  have hgraph := two_not_mem_bitWords graph
  constructor
  · simpa [List.append_assoc] using
      beforeTwo_append (bitWords source)
        (bitWords graph ++ 2 :: bitWords answer)
        hsource
  constructor
  · rw [show afterTwo
      (bitWords source ++ 2 ::
        bitWords graph ++ 2 :: bitWords answer) =
      bitWords graph ++ 2 :: bitWords answer by
        simpa [List.append_assoc] using
          afterTwo_append (bitWords source)
            (bitWords graph ++ 2 :: bitWords answer)
            hsource]
    exact beforeTwo_append (bitWords graph)
      (bitWords answer) hgraph
  · rw [show afterTwo
      (bitWords source ++ 2 ::
        bitWords graph ++ 2 :: bitWords answer) =
      bitWords graph ++ 2 :: bitWords answer by
        simpa [List.append_assoc] using
          afterTwo_append (bitWords source)
            (bitWords graph ++ 2 :: bitWords answer)
            hsource]
    exact afterTwo_append (bitWords graph)
      (bitWords answer) hgraph

/-- Decode a Boolean numeric cell by the same zero/one convention as
`bitWords`. Values outside zero/one are mapped to false; this keeps
the function total on every natural word. -/
def boolsOfWords (xs : List ℕ) : List Bool :=
  xs.map (fun x => decide (x = 1))

theorem boolsOfWords_bitWords
    (bits : List Bool) :
    boolsOfWords (bitWords bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
      change decide (bitWord b = 1) :: boolsOfWords (bitWords rest) = b :: rest
      rw [ih]
      cases b <;> rfl

/-- A total decoded triple, using the first two numeric 2 cells if
they exist. A malformed arbitrary natural word is still assigned some
output; only the public Boolean-pair image is used for correctness. -/
def parseNumericTriple (xs : List ℕ) :
    List Bool × List ℕ × List Bool :=
  let sourceWords := beforeTwo xs
  let rest := afterTwo xs
  let graphWords := beforeTwo rest
  let answerWords := afterTwo rest
  (boolsOfWords sourceWords,
    graphWords, boolsOfWords answerWords)

/-- The pure numeric parser recovers all three actual graph-product
segments exactly, even when the source word is not a valid circuit. -/
theorem parseNumericTriple_graphProduct
    (source answer : List Bool) :
    parseNumericTriple
      (bitWords source ++ 2 ::
        totalGraphOutputWords source ++
          2 :: bitWords answer) =
      (source, totalGraphOutputWords source, answer) := by
  obtain ⟨graphBits, hgraph⟩ :=
    graphOutput_is_bitWords source
  rw [hgraph]
  have hsplit := split_three_bitWords
    source graphBits answer
  simp only [List.append_assoc, List.cons_append] at hsplit
  rcases hsplit with ⟨hsource, hgraphSplit, hanswer⟩
  simp only [parseNumericTriple, List.append_assoc, List.cons_append, hsource,
    hgraphSplit, hanswer, boolsOfWords_bitWords]

/-- Reproduce the all-word HZ decoder's exact numeric input from a
parsed triple. The graph itself determines whether dimensions default
to zero; rejected source words therefore have a total output. -/
noncomputable def packParsedTriple
    (triple : List Bool × List ℕ × List Bool) :
    List ℕ :=
  let source := triple.1
  let graph := triple.2.1
  let answer := triple.2.2
  let d :=
    if graph = [] then (0, 0)
    else
      match decodePureCircuitWord source with
      | some ⟨n, gates, _⟩ =>
          (n, n + gates * 4)
      | none => (0, 0)
  d.1 :: d.2 :: graph.length :: graph ++
    (answer.length :: bitWords answer)

/-- The two-sentinel parser and packer have exactly the numeric output
expected by the already source-written all-word HZ answer machine. -/
theorem packParsedTriple_graphProduct
    (source answer : List Bool) :
    packParsedTriple
      (parseNumericTriple
        (bitWords source ++ 2 ::
          totalGraphOutputWords source ++
          2 :: bitWords answer)) =
      allWordDimensionGraphLengthPayload
        source answer := by
  rw [parseNumericTriple_graphProduct]
  rfl

end HZPublicPairNumericSentinelParser
end FairDivision.FE.Hardness
