import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairProductSplit
import Mathlib.Tactic

/-!
# Exact fixed-stack reversal routine

A single finite loop transfers every cell from one named stack to
another, reversing the source and preserving every other stack. This
lemma supplies the source restoration and final ordered output passes
of the paired graph machine.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairProductProgram

open Lax759944.BinaryWordEncoding
open Lax218471.Subroutine
open Lax218471.Programs

/-- A source/destination view on an otherwise arbitrary visible stack
family. The two selected ports are distinct. -/
def transferStore
    (base : Port → List Symbol)
    (src dst : Port) (st : Control)
    (xs ys : List Symbol) :
    Store (fun _ : Port => Symbol) Control where
  state := st
  stk k := if k = src then xs else if k = dst then ys else base k

/-- One pop, push, and peek changes exactly the two named stacks. -/
theorem transferStep_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (base : Port → List Symbol)
    (src dst : Port) (hne : src ≠ dst)
    (a : Symbol) (xs ys : List Symbol) :
    Executes R size
      (.seq (.atom (.pop src (fun _ x => x)))
        (.seq (.atom (.push dst
          (fun st => st.getD .separator)))
          (.atom (.peek src (fun _ x => x)))))
      (transferStore base src dst (some a)
        (a :: xs) ys)
      (transferStore base src dst xs.head?
        xs (a :: ys)) 3 := by
  let s₀ := transferStore base src dst (some a) (a :: xs) ys
  let s₁ := transferStore base src dst (some a) xs ys
  let s₂ := transferStore base src dst (some a) xs (a :: ys)
  let s₃ := transferStore base src dst xs.head? xs (a :: ys)
  have hpop : Executes R size
      (.atom (.pop src (fun _ x => x))) s₀ s₁ 1 := by
    have h : (Op.pop src (fun _ x => x)).apply s₀ = s₁ := by
      simp only [s₀, s₁, transferStore, Op.apply, if_pos rfl, List.tail_cons,
        List.head?_cons]
      congr 1
      funext port
      by_cases hport : port = src
      · subst port
        simp
      · simp [Function.update_of_ne hport, hport]
    rw [← h]
    exact Executes.atom _ _
  have hpush : Executes R size
      (.atom (.push dst (fun st => st.getD .separator)))
      s₁ s₂ 1 := by
    have h : (Op.push dst (fun st : Control => st.getD .separator)).apply s₁ = s₂ := by
      simp only [s₁, s₂, transferStore, Op.apply, if_neg hne.symm, if_pos rfl,
        Option.getD_some]
      congr 1
      funext port
      by_cases hport : port = dst
      · subst port
        simp [hne.symm]
      · simp [Function.update_of_ne hport, hport]
    rw [← h]
    exact Executes.atom _ _
  have hpeek : Executes R size
      (.atom (.peek src (fun _ x => x))) s₂ s₃ 1 := by
    simpa [s₂, s₃, transferStore, Op.apply,
      Function.update, hne] using
      (Executes.atom (Op.peek src (fun _ x => x)) s₂)
  simpa [s₀, s₃, Nat.add_assoc] using
    hpop.seq (hpush.seq hpeek)

/-- The body runs once per source cell, then its finite guard detects
an empty source stack. -/
theorem reverseTransferLoop_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (base : Port → List Symbol)
    (src dst : Port) (hne : src ≠ dst)
    (xs ys : List Symbol) :
    Executes R size
      (.loop Option.isSome
        (.seq (.atom (.pop src (fun _ x => x)))
          (.seq (.atom (.push dst
            (fun st => st.getD .separator)))
            (.atom (.peek src (fun _ x => x))))))
      (transferStore base src dst xs.head? xs ys)
      (transferStore base src dst none []
        (xs.reverse ++ ys))
      (4 * xs.length + 1) := by
  induction xs generalizing ys with
  | nil =>
      simpa [transferStore] using
        (Executes.loop_false
          (R := R) (size := size)
          (s := transferStore base src dst none [] ys)
          (p := (.seq (.atom (.pop src (fun _ x => x)))
            (.seq (.atom (.push dst
              (fun st : Control => st.getD .separator)))
              (.atom (.peek src (fun _ x => x))))))
          (b := Option.isSome)
          (by rfl))
  | cons a rest ih =>
      have hstep := transferStep_exec R size base
        src dst hne a rest ys
      have htail := ih (a :: ys)
      have hrun := Executes.loop_true (b := Option.isSome)
        (by rfl) hstep htail
      have hclock : 3 + (4 * rest.length + 1) + 1 =
          4 * (a :: rest).length + 1 := by simp; omega
      rw [hclock] at hrun
      simpa [List.reverse_cons, List.append_assoc] using hrun

/-- Any initial finite control is overwritten by the first peek. The
whole fixed transfer has exactly one setup step and one final guard. -/
theorem reverseTransfer_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (base : Port → List Symbol)
    (src dst : Port) (hne : src ≠ dst)
    (st : Control) (xs ys : List Symbol) :
    Executes R size (reverseTransfer src dst)
      (transferStore base src dst st xs ys)
      (transferStore base src dst none []
        (xs.reverse ++ ys))
      (4 * xs.length + 2) := by
  have hpeek : Executes R size
      (.atom (.peek src (fun _ x => x)))
      (transferStore base src dst st xs ys)
      (transferStore base src dst xs.head? xs ys) 1 := by
    simpa [transferStore, Op.apply, Function.update,
      hne] using
      (Executes.atom
        (Op.peek src (fun _ x => x))
        (transferStore base src dst st xs ys))
  have hloop := reverseTransferLoop_exec
    R size base src dst hne xs ys
  have hrun := hpeek.seq hloop
  have hclock : 1 + (4 * xs.length + 1) = 4 * xs.length + 2 := by omega
  rw [hclock] at hrun
  exact hrun

end HZBooleanPairProductProgram
end FairDivision.FE.Hardness
