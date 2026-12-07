import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairNumericSentinelParser
import Mathlib.Tactic

/-!
# Exact two-sentinel split with two dimensions and a fixed guard

The first delimiter follows only Boolean source cells. The next two
cells are unrestricted naturals, so they may themselves equal 2. The
fixed zero guard lies after them. The second delimiter is therefore
searched only in the Boolean graph suffix after the guard. This is the
exact public input consumed by the physical postprocessor.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionGuardCodec

open LiteralBitEmitterRAM
open HZPublicPairNumericSentinelParser

private theorem beforeTwo_marker
    («prefix» tail : List ℕ)
    (h : 2 ∉ «prefix») :
    beforeTwo («prefix» ++ 2 :: tail) = «prefix» := by
  induction «prefix» with
  | nil => simp [beforeTwo]
  | cons a rest ih =>
      have ha : a ≠ 2 := by
        intro heq
        apply h
        simp [heq]
      have hr : 2 ∉ rest := by
        intro hm
        apply h
        simp [hm]
      simpa [beforeTwo, List.takeWhile, ha]
        using ih hr

private theorem afterTwo_marker
    («prefix» tail : List ℕ)
    (h : 2 ∉ «prefix») :
    afterTwo («prefix» ++ 2 :: tail) = tail := by
  induction «prefix» with
  | nil => simp [afterTwo]
  | cons a rest ih =>
      have ha : a ≠ 2 := by
        intro heq
        apply h
        simp [heq]
      have hr : 2 ∉ rest := by
        intro hm
        apply h
        simp [hm]
      simpa [afterTwo, List.dropWhile, ha]
        using ih hr

/-- Exact numeric word delivered by the phase-aware finite symbol
expander, including the guard cell after the two unrestricted natural
dimensions. -/
def guardedTripleWords
    (source graph answer : List Bool)
    (n N : ℕ) : List ℕ :=
  bitWords source ++
    2 :: n :: N :: 0 :: bitWords graph ++
      2 :: bitWords answer

/-- The full semantic fields recovered by the fixed physical scan. -/
def guardedTripleFields (xs : List ℕ) :
    List Bool × ℕ × ℕ × List ℕ × List Bool :=
  let source := boolsOfWords (beforeTwo xs)
  let afterSource := afterTwo xs
  let n := afterSource.headD 0
  let N := (afterSource.drop 1).headD 0
  let graphAndAnswer := afterSource.drop 3
  let graph := beforeTwo graphAndAnswer
  let answer := boolsOfWords (afterTwo graphAndAnswer)
  (source, n, N, graph, answer)

/-- The two markers remain unambiguous even when either dimension
happens to be the numeric value 2. The guard is discarded exactly. -/
theorem guardedTripleFields_roundTrip
    (source graph answer : List Bool)
    (n N : ℕ) :
    guardedTripleFields
      (guardedTripleWords source graph answer n N) =
      (source, n, N, bitWords graph, answer) := by
  have hs := two_not_mem_bitWords source
  have hg := two_not_mem_bitWords graph
  have hsource : beforeTwo
      (guardedTripleWords source graph answer n N) =
        bitWords source := by
    simpa [guardedTripleWords,
      List.append_assoc] using
      beforeTwo_marker (bitWords source)
        (n :: N :: 0 ::
          bitWords graph ++ 2 :: bitWords answer) hs
  have hafter : afterTwo
      (guardedTripleWords source graph answer n N) =
        n :: N :: 0 ::
          bitWords graph ++ 2 :: bitWords answer := by
    simpa [guardedTripleWords,
      List.append_assoc] using
      afterTwo_marker (bitWords source)
        (n :: N :: 0 ::
          bitWords graph ++ 2 :: bitWords answer) hs
  have hgraph : beforeTwo
      (bitWords graph ++ 2 :: bitWords answer) =
        bitWords graph :=
    beforeTwo_marker (bitWords graph)
      (bitWords answer) hg
  have hanswer : afterTwo
      (bitWords graph ++ 2 :: bitWords answer) =
        bitWords answer :=
    afterTwo_marker (bitWords graph)
      (bitWords answer) hg
  simp [guardedTripleFields,
    hsource, hafter, hgraph, hanswer,
    boolsOfWords_bitWords]

/-- Discarding the guard and source copy yields the exact numeric
payload of the all-word HZ graph/answer machine. -/
def guardedToHZPayload (xs : List ℕ) : List ℕ :=
  let fields := guardedTripleFields xs
  fields.2.1 :: fields.2.2.1 ::
    fields.2.2.2.1.length ::
    fields.2.2.2.1 ++
      (fields.2.2.2.2.length ::
        bitWords fields.2.2.2.2)

theorem guardedToHZPayload_roundTrip
    (source graph answer : List Bool)
    (n N : ℕ) :
    guardedToHZPayload
      (guardedTripleWords source graph answer n N) =
      n :: N :: graph.length :: bitWords graph ++
        (answer.length :: bitWords answer) := by
  rw [guardedToHZPayload,
    guardedTripleFields_roundTrip]
  simp [bitWords]

end HZPublicPairDimensionGuardCodec
end FairDivision.FE.Hardness
