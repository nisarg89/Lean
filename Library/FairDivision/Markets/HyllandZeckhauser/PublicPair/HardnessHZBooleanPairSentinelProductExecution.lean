import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairSentinelProductProgram
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairProductAssemble
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairProductRestore
import Mathlib.Tactic

/-!
# Exact stack trace for the numeric-sentinel graph product

The source scan, three fixed marker trims, answer scan, two source
restorations, one existing total graph call, and final assembler are
all accounted for in one execution theorem. This holds for every pair
of Boolean words, including malformed source circuits and HZ answers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairSentinelProductProgram

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open Lax218471.Subroutine
open Lax218471.Programs
open HZBooleanPairProductProgram
open HZBooleanPairSentinelSymbols
open HZBooleanPairSymbolDelimiter
open CircuitTotalGraphRAMExecution

/-- Exactly three atoms remove the rest of the numeric sentinel. -/
theorem trimSentinel_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (a b : List Symbol) :
    Executes R size trimSentinel
      (store none (.one :: b)
        (.separator :: a.reverse)
        (.separator :: a.reverse)
        [] [] [] [] [] [])
      (store none b a.reverse a.reverse
        [] [] [] [] [] []) 3 := by
  let s₀ := store none (.one :: b)
    (.separator :: a.reverse)
    (.separator :: a.reverse) [] [] [] [] [] []
  let s₁ := store none b
    (.separator :: a.reverse)
    (.separator :: a.reverse) [] [] [] [] [] []
  let s₂ := store none b a.reverse
    (.separator :: a.reverse) [] [] [] [] [] []
  let s₃ := store none b a.reverse a.reverse
    [] [] [] [] [] []
  have h₁ : Executes R size
      (.atom (.pop .input (fun _ _ => none)))
      s₀ s₁ 1 := by
    have hstep : (Op.pop Port.input (fun _ _ => none)).apply s₀ = s₁ := by
      simp only [s₀, s₁, store, Op.apply]
      congr 1
      funext port
      cases port <;> rfl
    rw [← hstep]
    exact Executes.atom _ _
  have h₂ : Executes R size
      (.atom (.pop .sourceReverse (fun _ _ => none)))
      s₁ s₂ 1 := by
    have hstep : (Op.pop Port.sourceReverse (fun _ _ => none)).apply s₁ = s₂ := by
      simp only [s₁, s₂, store, Op.apply]
      congr 1
      funext port
      cases port <;> rfl
    rw [← hstep]
    exact Executes.atom _ _
  have h₃ : Executes R size
      (.atom (.pop .sourceCopyReverse
        (fun _ _ => none))) s₂ s₃ 1 := by
    have hstep : (Op.pop Port.sourceCopyReverse (fun _ _ => none)).apply s₂ = s₃ := by
      simp only [s₂, s₃, store, Op.apply]
      congr 1
      funext port
      cases port <;> rfl
    rw [← hstep]
    exact Executes.atom _ _
  simpa [trimSentinel, s₀, s₃,
    Nat.add_assoc] using h₁.seq (h₂.seq h₃)

/-- After fixed splitting and restoration, both source copies equal
`encode (bitWords source)` and the answer copy is its exact reverse. -/
theorem splitSentinelAndRestore_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (source answer : List Bool) :
    let a := encode (bitWords source)
    let b := encode (bitWords answer)
    Executes R size splitSentinelAndRestore
      (store none
        (encode (bitWords source ++ 2 :: bitWords answer))
        [] [] [] [] [] [] [] [])
      (store none [] [] [] a a b.reverse [] [] [])
      (13 * a.length + 4 * b.length + 17) := by
  let a := encode (bitWords source)
  let b := encode (bitWords answer)
  let σ := store none
    (encode (bitWords source ++ 2 :: bitWords answer))
    [] [] [] [] [] [] [] []
  let s₁ := store none (.one :: b)
    (.separator :: a.reverse)
    (.separator :: a.reverse)
    [] [] [] [] [] []
  let s₂ := store none b a.reverse a.reverse
    [] [] [] [] [] []
  let s₃ := store none [] a.reverse a.reverse
    [] [] b.reverse [] [] []
  let s₄ := store none [] [] a.reverse
    a [] b.reverse [] [] []
  let τ := store none [] [] [] a a
    b.reverse [] [] []
  have hscan : Executes R size splitSource σ s₁
      (5 * (a.length + 1) + 3) := by
    have h := splitSource_exec R size
      (a ++ [.separator]) (.one :: b)
      [] [] [] [] [] [] [] []
      (no_zero_before_sentinel source)
    simpa [σ, s₁, a, b,
      encode_sentinel_pair, List.reverse_append,
      List.append_assoc] using h
  have htrim : Executes R size trimSentinel s₁ s₂ 3 := by
    simpa [s₁, s₂, a, b] using
      trimSentinel_exec R size a b
  have hanswer : Executes R size splitAnswer s₂ s₃
      (4 * b.length + 2) := by
    simpa [s₂, s₃, a, b] using
      splitAnswer_exec R size b
        a.reverse a.reverse [] [] [] [] [] []
  have hrestore₁ : Executes R size
      (reverseTransfer .sourceReverse .source)
      s₃ s₄ (4 * a.length + 2) := by
    have h := reverseTransfer_exec R size s₃.stk
      .sourceReverse .source (by decide)
      none a.reverse []
    convert h using 1 <;>
      simp only [s₃, s₄, store, transferStore, List.reverse_reverse,
        List.append_nil, List.length_reverse] <;>
      (congr 1; funext port; cases port <;> rfl)
  have hrestore₂ : Executes R size
      (reverseTransfer .sourceCopyReverse .sourceCopy)
      s₄ τ (4 * a.length + 2) := by
    have h := reverseTransfer_exec R size s₄.stk
      .sourceCopyReverse .sourceCopy (by decide)
      none a.reverse []
    convert h using 1 <;>
      simp only [s₄, τ, store, transferStore, List.reverse_reverse,
        List.append_nil, List.length_reverse] <;>
      (congr 1; funext port; cases port <;> rfl)
  have hrun := hscan.seq (htrim.seq (hanswer.seq (hrestore₁.seq hrestore₂)))
  have hclock : (5 * (a.length + 1) + 3) + (3 + ((4 * b.length + 2) +
      ((4 * a.length + 2) + (4 * a.length + 2)))) =
        13 * a.length + 4 * b.length + 17 := by omega
  rw [hclock] at hrun
  exact hrun

/-- One actual source-level stack execution of the fixed graph call
on the public pair sentinel tape. -/
theorem sourceGraphAnswerSentinelProduct_exec
    (source answer : List Bool)
    (size : ℕ)
    (hsource : (encode (bitWords source)).length ≤ size)
    (hgraph :
      (encode (totalGraphOutputWords source)).length ≤ size) :
    let a := encode (bitWords source)
    let b := encode (bitWords answer)
    let g := encode (totalGraphOutputWords source)
    Executes graphCallRelation size
      sourceGraphAnswerSentinelProduct
      (store none
        (encode (bitWords source ++ 2 :: bitWords answer))
        [] [] [] [] [] [] [] [])
      (store none [] [] [] [] [] [] [] []
        (tripleSymbols source
          (totalGraphOutputWords source) answer))
      (21 * a.length + 16 * b.length +
        8 * g.length + 38) := by
  let a := encode (bitWords source)
  let b := encode (bitWords answer)
  let g := encode (totalGraphOutputWords source)
  let σ := store none
    (encode (bitWords source ++ 2 :: bitWords answer))
    [] [] [] [] [] [] [] []
  let υ := store none [] [] [] a a b.reverse [] [] []
  let θ := store none [] [] [] g a b.reverse [] [] []
  let τ := store none [] [] [] [] [] [] [] []
    (tripleSymbols source
      (totalGraphOutputWords source) answer)
  have hsplit : Executes graphCallRelation size
      splitSentinelAndRestore σ υ
      (13 * a.length + 4 * b.length + 17) := by
    simpa [σ, υ, a, b] using
      splitSentinelAndRestore_exec
        graphCallRelation size source answer
  have hcall : Executes graphCallRelation size
      (.call () .source) υ θ 1 := by
    have hrel : graphCallRelation () a g :=
      ⟨source, rfl, rfl⟩
    have h := Executes.call (R := graphCallRelation) (size := size) () Port.source υ g
      hrel hsource hgraph
    convert h using 1
    simp only [υ, θ, store]
    congr 1
    funext port
    cases port <;> rfl
  have hassemble : Executes graphCallRelation size
      assembleTriple θ τ
      (8 * a.length + 12 * b.length +
        8 * g.length + 20) := by
    simpa [θ, τ, a, b, g,
      tripleSymbols, List.append_assoc] using
      assembleTriple_exec graphCallRelation size a g b
  have hrun := hsplit.seq (hcall.seq hassemble)
  have hclock : (13 * a.length + 4 * b.length + 17) +
      (1 + (8 * a.length + 12 * b.length + 8 * g.length + 20)) =
        21 * a.length + 16 * b.length + 8 * g.length + 38 := by omega
  rw [hclock] at hrun
  exact hrun

end HZBooleanPairSentinelProductProgram
end FairDivision.FE.Hardness
