import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairProductTransfer
import Mathlib.Tactic

/-!
# Exact source/graph/answer assembly after the graph subroutine

The finite stack program reverses the retained source, selected graph,
and HZ answer into one scratch stack, inserting the two unique `zero`
cells. A final reversal yields the exact ordered triple output.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairProductProgram

open Lax759944.BinaryWordEncoding
open Lax218471.Subroutine
open Lax218471.Programs

/-- Two source copies and the answer survive the call. This theorem
charges every assembly loop by the length of the stack it scans. -/
theorem assembleTriple_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (a g b : List Symbol) :
    Executes R size assembleTriple
      (store none [] [] [] g a b.reverse [] [] [])
      (store none [] [] [] [] [] [] [] []
        (a ++ .zero :: g ++ .zero :: b))
      (8 * a.length + 12 * b.length +
        8 * g.length + 20) := by
  let σ := store none [] [] [] g a b.reverse [] [] []
  let s₁ := store none [] [] [] g [] b.reverse []
    a.reverse []
  let s₂ := store none [] [] [] g [] b.reverse []
    (.zero :: a.reverse) []
  let s₃ := store none [] [] [] [] [] b.reverse []
    (g.reverse ++ .zero :: a.reverse) []
  let s₄ := store none [] [] [] [] [] b.reverse []
    (.zero :: g.reverse ++ .zero :: a.reverse) []
  let s₅ := store none [] [] [] [] [] [] b
    (.zero :: g.reverse ++ .zero :: a.reverse) []
  let s₆ := store none [] [] [] [] [] [] []
    (b.reverse ++ .zero :: g.reverse ++
      .zero :: a.reverse) []
  let τ := store none [] [] [] [] [] [] [] []
    (a ++ .zero :: g ++ .zero :: b)
  have h₁ : Executes R size
      (reverseTransfer .sourceCopy .scratch)
      σ s₁ (4 * a.length + 2) := by
    have h := reverseTransfer_exec R size σ.stk
      .sourceCopy .scratch (by decide) none a []
    convert h using 1 <;>
      simp only [σ, s₁, store, transferStore, List.reverse_append,
        List.reverse_reverse, List.reverse_cons, List.append_nil, List.append_assoc,
        List.length_reverse, List.length_append, List.length_cons] <;>
      first | (congr 1; funext port; cases port <;> rfl) | omega
  have h₂ : Executes R size
      (.atom (.push .scratch (fun _ => .zero)))
      s₁ s₂ 1 := by
    have hstep : (Op.push Port.scratch (fun _ : Control => Symbol.zero)).apply s₁ = s₂ := by
      simp only [s₁, s₂, store, Op.apply]
      congr 1
      funext port
      cases port <;> rfl
    rw [← hstep]
    exact Executes.atom _ _
  have h₃ : Executes R size
      (reverseTransfer .source .scratch)
      s₂ s₃ (4 * g.length + 2) := by
    have h := reverseTransfer_exec R size s₂.stk
      .source .scratch (by decide) none g
      (.zero :: a.reverse)
    convert h using 1 <;>
      simp only [s₂, s₃, store, transferStore, List.reverse_append,
        List.reverse_reverse, List.reverse_cons, List.append_nil, List.append_assoc,
        List.length_reverse, List.length_append, List.length_cons] <;>
      first | (congr 1; funext port; cases port <;> rfl) | omega
  have h₄ : Executes R size
      (.atom (.push .scratch (fun _ => .zero)))
      s₃ s₄ 1 := by
    have hstep : (Op.push Port.scratch (fun _ : Control => Symbol.zero)).apply s₃ = s₄ := by
      simp only [s₃, s₄, store, Op.apply]
      congr 1
      funext port
      cases port <;> rfl
    rw [← hstep]
    exact Executes.atom _ _
  have h₅ : Executes R size
      (reverseTransfer .answerReverse .answer)
      s₄ s₅ (4 * b.length + 2) := by
    have h := reverseTransfer_exec R size s₄.stk
      .answerReverse .answer (by decide)
      none b.reverse []
    convert h using 1 <;>
      simp only [s₄, s₅, store, transferStore, List.reverse_append,
        List.reverse_reverse, List.reverse_cons, List.append_nil, List.append_assoc,
        List.length_reverse, List.length_append, List.length_cons] <;>
      first | (congr 1; funext port; cases port <;> rfl) | omega
  have h₆ : Executes R size
      (reverseTransfer .answer .scratch)
      s₅ s₆ (4 * b.length + 2) := by
    have h := reverseTransfer_exec R size s₅.stk
      .answer .scratch (by decide) none b
      (.zero :: g.reverse ++ .zero :: a.reverse)
    convert h using 1 <;>
      simp only [s₅, s₆, store, transferStore, List.reverse_append,
        List.reverse_reverse, List.reverse_cons, List.append_nil, List.append_assoc,
        List.length_reverse, List.length_append, List.length_cons] <;>
      first | (congr 1; funext port; cases port <;> rfl) | omega
  have h₇ : Executes R size
      (reverseTransfer .scratch .output)
      s₆ τ
      (4 * (b.length + 1 + g.length + 1 + a.length) + 2) := by
    have h := reverseTransfer_exec R size s₆.stk
      .scratch .output (by decide) none
      (b.reverse ++ .zero :: g.reverse ++
        .zero :: a.reverse) []
    convert h using 1 <;>
      simp only [s₆, τ, store, transferStore, List.reverse_append,
        List.reverse_reverse, List.reverse_cons, List.append_nil, List.append_assoc,
        List.length_reverse, List.length_append, List.length_cons] <;>
      first | (congr 1; funext port; cases port <;> rfl) | omega
  have hrun := h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq h₇)))))
  have hclock : (4 * a.length + 2) + (1 + ((4 * g.length + 2) +
      (1 + ((4 * b.length + 2) + ((4 * b.length + 2) +
        (4 * (b.length + 1 + g.length + 1 + a.length) + 2)))))) =
      8 * a.length + 12 * b.length + 8 * g.length + 20 := by omega
  rw [hclock] at hrun
  exact hrun

end HZBooleanPairProductProgram
end FairDivision.FE.Hardness
