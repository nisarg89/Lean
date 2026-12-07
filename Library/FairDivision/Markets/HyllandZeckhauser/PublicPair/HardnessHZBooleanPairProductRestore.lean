import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairProductTransfer
import Mathlib.Tactic

/-!
# Restore both source copies before the graph subroutine

The delimiter scan leaves two reversed source copies. Two executions
of the same fixed reversal loop restore one copy for the total graph
machine and retain the other for later dimension/header processing.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairProductProgram

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open Lax218471.Subroutine
open Lax218471.Programs
open HZBooleanPairSymbolDelimiter

/-- The fixed splitter ends with two forward source copies and one
reversed but untouched HZ answer copy. -/
theorem splitAndRestore_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ)
    (source answer : List Bool) :
    let a := encode (bitWords source)
    let b := encode (bitWords answer)
    Executes R size splitAndRestore
      (store none (pairSymbols source answer)
        [] [] [] [] [] [] [] [])
      (store none [] [] [] a a b.reverse [] [] [])
      (13 * a.length + 4 * b.length + 9) := by
  let a := encode (bitWords source)
  let b := encode (bitWords answer)
  let σ := store none (pairSymbols source answer)
    [] [] [] [] [] [] [] []
  let υ := store none [] a.reverse a.reverse
    [] [] b.reverse [] [] []
  let θ := store none [] [] a.reverse
    a [] b.reverse [] [] []
  let τ := store none [] [] []
    a a b.reverse [] [] []
  let φ := store none b a.reverse a.reverse [] [] [] [] [] []
  have hsource : Executes R size splitSource σ φ (5 * a.length + 3) := by
    simpa [σ, φ, pairSymbols, a, b, List.append_assoc] using
      splitSource_exec R size a b [] [] [] [] [] [] [] []
        (zero_not_mem_encode_bitWords source)
  have hanswer : Executes R size splitAnswer φ υ (4 * b.length + 2) := by
    simpa [φ, υ] using
      splitAnswer_exec R size b a.reverse a.reverse [] [] [] [] [] []
  have hfirst : Executes R size
      (reverseTransfer .sourceReverse .source)
      υ θ (4 * a.length + 2) := by
    have h := reverseTransfer_exec R size υ.stk
      .sourceReverse .source (by decide)
      none a.reverse []
    have hIn : transferStore υ.stk .sourceReverse .source none a.reverse [] = υ := by
      simp only [transferStore, store, υ]
      congr 1
      funext port
      cases port <;> rfl
    have hOut : transferStore υ.stk .sourceReverse .source none [] a = θ := by
      simp only [transferStore, store, υ, θ]
      congr 1
      funext port
      cases port <;> rfl
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse, hIn, hOut] using h
  have hsecond : Executes R size
      (reverseTransfer .sourceCopyReverse .sourceCopy)
      θ τ (4 * a.length + 2) := by
    have h := reverseTransfer_exec R size θ.stk
      .sourceCopyReverse .sourceCopy (by decide)
      none a.reverse []
    have hIn : transferStore θ.stk .sourceCopyReverse .sourceCopy none a.reverse [] = θ := by
      simp only [transferStore, store, θ]
      congr 1
      funext port
      cases port <;> rfl
    have hOut : transferStore θ.stk .sourceCopyReverse .sourceCopy none [] a = τ := by
      simp only [transferStore, store, θ, τ]
      congr 1
      funext port
      cases port <;> rfl
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse, hIn, hOut] using h
  have hrun := hsource.seq (hanswer.seq (hfirst.seq hsecond))
  have hclock : (5 * a.length + 3) + ((4 * b.length + 2) +
      ((4 * a.length + 2) + (4 * a.length + 2))) =
        13 * a.length + 4 * b.length + 9 := by omega
  rw [hclock] at hrun
  exact hrun

end HZBooleanPairProductProgram
end FairDivision.FE.Hardness
