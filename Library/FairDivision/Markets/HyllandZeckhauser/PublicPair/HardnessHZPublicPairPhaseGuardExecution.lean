import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionGuardCodec
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairPhaseGuardTraversal
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairSentinelSymbols
import Mathlib.Tactic

/-! Exact all-segment execution of the fixed phase-aware pass.
 -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairPhaseGuardProgram

open Lax759944.BinaryWordEncoding
open Lax218471.Subroutine
open Lax218471.Programs
open LiteralBitEmitterRAM
open HZBooleanPairProductProgram
open HZBooleanPairSymbolDelimiter
open HZPublicPairDimensionGuardCodec

private theorem copyNatCell_beforeNext
    (R : Unit → List Symbol → List Symbol → Prop)
    (size n m : ℕ) (st : Control)
    (tail scratch output : List Symbol) :
    Executes R size copyNatCell
      (frameStore st
        (encodeNat n ++ encodeNat m ++ tail)
        scratch output)
      (frameStore (some .separator)
        (encodeNat m ++ tail)
        ((encodeNat n).reverse ++ scratch) output)
      (4 * (encodeNat n).length + 1) := by
  simpa [encodeNat, List.append_assoc] using
    copyNatCell_exec R size n st
      (m.bits.map
        (fun b => if b then Symbol.one else .zero) ++ tail)
      scratch output

/-- The guarded numeric payload encodes the two expanded markers and the unchanged segments. -/
theorem expanded_word_eq
    (source graph answer : List Bool)
    (n N : ℕ) :
    encode (guardedTripleWords source graph answer n N) =
      encode (bitWords source) ++ encodeNat 2 ++
        encodeNat n ++ encodeNat N ++ encodeNat 0 ++
          encode (bitWords graph) ++ encodeNat 2 ++
            encode (bitWords answer) := by
  simp [guardedTripleWords, encode,
    List.flatMap_append, List.flatMap_cons,
    List.append_assoc]

/-- The dimension cells may contain arbitrary zero binary digits.
The fixed pass reads their separator boundaries before it resumes
searching for the second segment marker. -/
theorem phaseAwareGuardPass_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (source graph answer : List Bool)
    (n N : ℕ) :
    let a := encode (bitWords source)
    let g := encode (bitWords graph)
    let b := encode (bitWords answer)
    let p := encode (guardedTripleWords
      source graph answer n N)
    Executes R size phaseAwareGuardPass
      (frameStore none
        (tripleSymbols source
          (n :: N :: 0 :: bitWords graph) answer)
        [] [])
      (frameStore none [] [] p)
      (4 * a.length + 4 * (encodeNat n).length +
        4 * (encodeNat N).length + 4 * g.length +
        4 * b.length + 4 * p.length + 22) := by
  let a := encode (bitWords source)
  let g := encode (bitWords graph)
  let b := encode (bitWords answer)
  let m := encodeNat 2
  let p₁ := a ++ m
  let p₂ := p₁ ++ encodeNat n
  let p₃ := p₂ ++ encodeNat N
  let p₄ := p₃ ++ encodeNat 0
  let p₅ := p₄ ++ g
  let p₆ := p₅ ++ m
  let p₇ := p₆ ++ b
  let p := encode (guardedTripleWords
    source graph answer n N)
  have hp : p₇ = p := by
    simpa [p₁, p₂, p₃, p₄, p₅, p₆, p₇,
      p, m, List.append_assoc] using
      (expanded_word_eq source graph answer n N).symm
  have hsourceZero := zero_not_mem_encode_bitWords source
  have hgraphZero := zero_not_mem_encode_bitWords graph
  have hmark : m.reverse =
      [.one, .zero, .separator] := by
    simpa [m] using congrArg List.reverse
      (HZBooleanPairSentinelSymbols.encodeNat_two)
  have hinput :
      tripleSymbols source
        (n :: N :: 0 :: bitWords graph) answer =
      a ++ .zero ::
        (encodeNat n ++ encodeNat N ++
          encodeNat 0 ++ g ++ .zero :: b) := by
    simp [tripleSymbols, a, b, g, encode,
      List.flatMap_cons, List.flatMap_append,
      List.append_assoc]
  let t₀ := encodeNat n ++ encodeNat N ++
    encodeNat 0 ++ g ++ .zero :: b
  let t₁ := encodeNat N ++
    encodeNat 0 ++ g ++ .zero :: b
  let t₂ := encodeNat 0 ++ g ++ .zero :: b
  let t₃ := g ++ .zero :: b
  have h₁ : Executes R size copyUntilZero
      (frameStore none
        (tripleSymbols source
          (n :: N :: 0 :: bitWords graph) answer)
        [] [])
      (frameStore (some .zero) (.zero :: t₀)
        a.reverse [])
      (4 * a.length + 2) := by
    simpa [hinput, t₀, a, List.append_assoc]
      using copyUntilZero_exec R size none
        a t₀ [] [] hsourceZero
  have h₂ : Executes R size expandMarker
      (frameStore (some .zero) (.zero :: t₀)
        a.reverse [])
      (frameStore none t₀ p₁.reverse []) 4 := by
    simpa [p₁, hmark,
      List.reverse_append] using
      expandMarker_exec R size t₀ a.reverse []
  have h₃ : Executes R size copyNatCell
      (frameStore none t₀ p₁.reverse [])
      (frameStore (some .separator)
        t₁ p₂.reverse [])
      (4 * (encodeNat n).length + 1) := by
    simpa [t₀, t₁, p₂, p₁,
      List.reverse_append, List.append_assoc] using
      copyNatCell_beforeNext R size n N none
        (encodeNat 0 ++ g ++ .zero :: b)
        p₁.reverse []
  have h₄ : Executes R size copyNatCell
      (frameStore (some .separator)
        t₁ p₂.reverse [])
      (frameStore (some .separator)
        t₂ p₃.reverse [])
      (4 * (encodeNat N).length + 1) := by
    simpa [t₁, t₂, p₃, p₂,
      List.reverse_append, List.append_assoc] using
      copyNatCell_beforeNext R size N 0
        (some .separator) (g ++ .zero :: b)
        p₂.reverse []
  have h₅ : Executes R size copyGuardZero
      (frameStore (some .separator)
        t₂ p₃.reverse [])
      (frameStore t₃.head? t₃ p₄.reverse []) 4 := by
    simpa [t₂, t₃, p₄, encodeNat,
      List.reverse_append, List.append_assoc] using
      copyGuardZero_exec R size (some .separator)
        t₃ p₃.reverse []
  have h₆ : Executes R size copyUntilZero
      (frameStore t₃.head? t₃ p₄.reverse [])
      (frameStore (some .zero) (.zero :: b)
        p₅.reverse [])
      (4 * g.length + 2) := by
    simpa [t₃, p₅, List.reverse_append]
      using copyUntilZero_exec R size
        t₃.head? g b p₄.reverse [] hgraphZero
  have h₇ : Executes R size expandMarker
      (frameStore (some .zero) (.zero :: b)
        p₅.reverse [])
      (frameStore none b p₆.reverse []) 4 := by
    simpa [p₆, hmark,
      List.reverse_append] using
      expandMarker_exec R size b p₅.reverse []
  have h₈ : Executes R size copyToEnd
      (frameStore none b p₆.reverse [])
      (frameStore none [] p₇.reverse [])
      (4 * b.length + 2) := by
    simpa [p₇, List.reverse_append] using
      copyToEnd_exec R size none b p₆.reverse []
  have h₉ : Executes R size
      (reverseTransfer .scratch .output)
      (frameStore none [] p₇.reverse [])
      (frameStore none [] [] p₇)
      (4 * p₇.length + 2) := by
    have h := reverseTransfer_exec R size
      (fun _ => []) .scratch .output
      (by decide) none p₇.reverse []
    have hin : transferStore (fun _ => []) .scratch .output none p₇.reverse [] =
        frameStore none [] p₇.reverse [] := by
      simp only [frameStore, store, transferStore]
      congr 1
      funext port
      cases port <;> rfl
    have hout : transferStore (fun _ => []) .scratch .output none [] (p₇.reverse.reverse ++ []) =
        frameStore none [] [] p₇ := by
      simp only [frameStore, store, transferStore, List.reverse_reverse, List.append_nil]
      congr 1
      funext port
      cases port <;> rfl
    simpa only [hin, hout, List.length_reverse] using h
  have hchain := h₁.seq (h₂.seq
    (h₃.seq (h₄.seq (h₅.seq
      (h₆.seq (h₇.seq (h₈.seq h₉)))))))
  have hClock :
      (4 * a.length + 2) + (4 + ((4 * (encodeNat n).length + 1) +
        ((4 * (encodeNat N).length + 1) + (4 + ((4 * g.length + 2) +
          (4 + ((4 * b.length + 2) + (4 * p₇.length + 2)))))))) =
      4 * a.length + 4 * (encodeNat n).length + 4 * (encodeNat N).length +
        4 * g.length + 4 * b.length + 4 * p₇.length + 22 := by omega
  rw [hClock] at hchain
  simpa only [phaseAwareGuardPass, hp] using hchain

end HZPublicPairPhaseGuardProgram
end FairDivision.FE.Hardness
