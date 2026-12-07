import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairPhaseGuardProgram
import Mathlib.Tactic

/-! Counted finite-stack traversals for the phase-aware marker pass.
 -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairPhaseGuardProgram

open Lax759944.BinaryWordEncoding
open Lax218471.Subroutine
open Lax218471.Programs
open HZBooleanPairProductProgram

/-- Only the input, scratch, and output stacks are touched. -/
def frameStore (st : Control)
    (input scratch output : List Symbol) :
    Store (fun _ : Port => Symbol) Control :=
  store st input [] [] [] [] [] [] scratch output

private theorem popFrameInput_exec
    (R : Unit → List Symbol → List Symbol → Prop) (size : ℕ)
    (st : Control) (front : Symbol) (tail scratch output : List Symbol)
    (update : Control → Option Symbol → Control) :
    Executes R size (.atom (.pop .input update))
      (frameStore st (front :: tail) scratch output)
      (frameStore (update st (some front)) tail scratch output) 1 := by
  have hStep :
      (Op.pop Port.input update).apply (frameStore st (front :: tail) scratch output) =
        frameStore (update st (some front)) tail scratch output := by
    simp only [frameStore, store, Op.apply]
    congr 1
    funext port
    cases port <;> rfl
  rw [← hStep]
  exact Executes.atom _ _

private theorem pushFrameScratch_exec
    (R : Unit → List Symbol → List Symbol → Prop) (size : ℕ)
    (st : Control) (input scratch output : List Symbol) (symbol : Control → Symbol) :
    Executes R size (.atom (.push .scratch symbol))
      (frameStore st input scratch output)
      (frameStore st input (symbol st :: scratch) output) 1 := by
  have hStep :
      (Op.push Port.scratch symbol).apply (frameStore st input scratch output) =
        frameStore st input (symbol st :: scratch) output := by
    simp only [frameStore, store, Op.apply]
    congr 1
    funext port
    cases port <;> rfl
  rw [← hStep]
  exact Executes.atom _ _

theorem copyStep_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (a : Symbol)
    (tail scratch output : List Symbol) :
    Executes R size copyStep
      (frameStore (some a) (a :: tail) scratch output)
      (frameStore tail.head? tail (a :: scratch) output) 3 := by
  let s₀ := frameStore (some a) (a :: tail) scratch output
  let s₁ := frameStore (some a) tail scratch output
  let s₂ := frameStore (some a) tail (a :: scratch) output
  let s₃ := frameStore tail.head? tail (a :: scratch) output
  have hpop : Executes R size
      (.atom (.pop .input (fun _ x => x))) s₀ s₁ 1 := by
    exact popFrameInput_exec R size (some a) a tail scratch output (fun _ x => x)
  have hpush : Executes R size
      (.atom (.push .scratch
        (fun st => st.getD .separator))) s₁ s₂ 1 := by
    exact pushFrameScratch_exec R size (some a) tail scratch output
      (fun st => st.getD .separator)
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x))) s₂ s₃ 1 := by
    simpa [s₂, s₃, frameStore, store, Op.apply,
      Function.update] using
      (Executes.atom
        (Op.peek Port.input (fun _ x => x)) s₂)
  simpa [copyStep, s₀, s₃, Nat.add_assoc]
    using hpop.seq (hpush.seq hpeek)

theorem copyUntilLoop_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (stop : Symbol)
    («prefix» tail scratch output : List Symbol)
    (hstop : stop ∉ «prefix») :
    Executes R size
      (.loop (fun st : Control => st != some stop) copyStep)
      (frameStore («prefix» ++ stop :: tail).head?
        («prefix» ++ stop :: tail) scratch output)
      (frameStore (some stop) (stop :: tail)
        («prefix».reverse ++ scratch) output)
      (4 * «prefix».length + 1) := by
  induction «prefix» generalizing scratch with
  | nil =>
      simpa [frameStore] using
        (Executes.loop_false
          (R := R) (size := size)
          (s := frameStore (some stop) (stop :: tail)
            scratch output)
          (p := copyStep)
          (b := fun st : Control => st != some stop)
          (by simp [frameStore, store]))
  | cons a rest ih =>
      have ha : a ≠ stop := by
        intro h
        apply hstop
        simp [h]
      have hr : stop ∉ rest := by
        intro h
        apply hstop
        simp [h]
      have hstep := copyStep_exec R size a
        (rest ++ stop :: tail) scratch output
      have htail := ih (a :: scratch) hr
      have hRun := Executes.loop_true (b := fun st : Control => st != some stop)
        (by simp [frameStore, store, ha]) hstep htail
      have hClock : 3 + (4 * rest.length + 1) + 1 = 4 * (a :: rest).length + 1 := by
        simp only [List.length_cons]
        omega
      rw [hClock] at hRun
      simpa [List.reverse_cons, List.append_assoc] using hRun

theorem copyUntil_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (stop : Symbol) (st : Control)
    («prefix» tail scratch output : List Symbol)
    (hstop : stop ∉ «prefix») :
    Executes R size
      (.seq (.atom (.peek .input (fun _ x => x)))
        (.loop (fun st : Control => st != some stop)
          copyStep))
      (frameStore st («prefix» ++ stop :: tail)
        scratch output)
      (frameStore (some stop) (stop :: tail)
        («prefix».reverse ++ scratch) output)
      (4 * «prefix».length + 2) := by
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x)))
      (frameStore st («prefix» ++ stop :: tail)
        scratch output)
      (frameStore («prefix» ++ stop :: tail).head?
        («prefix» ++ stop :: tail) scratch output) 1 := by
    simpa [frameStore, store, Op.apply] using
      (Executes.atom
        (Op.peek Port.input (fun _ x => x))
          (frameStore st («prefix» ++ stop :: tail)
            scratch output))
  have hloop := copyUntilLoop_exec R size
    stop «prefix» tail scratch output hstop
  have hClock : 1 + (4 * «prefix».length + 1) = 4 * «prefix».length + 2 := by omega
  rw [← hClock]
  exact hpeek.seq hloop

theorem copyUntilZero_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (st : Control)
    («prefix» tail scratch output : List Symbol)
    (hzero : Symbol.zero ∉ «prefix») :
    Executes R size copyUntilZero
      (frameStore st («prefix» ++ .zero :: tail)
        scratch output)
      (frameStore (some .zero) (.zero :: tail)
        («prefix».reverse ++ scratch) output)
      (4 * «prefix».length + 2) := by
  exact copyUntil_exec R size .zero st «prefix» tail
    scratch output hzero

/-- Binary digits cannot contain the leading-cell separator. -/
theorem separator_not_mem_digits (n : ℕ) :
    Symbol.separator ∉
      n.bits.map (fun b => if b then .one else .zero) := by
  intro h
  obtain ⟨b, _, hb⟩ := List.mem_map.mp h
  cases b <;> cases hb

/-- Copy one unrestricted numeric cell, including zero and numbers
whose binary expansion has `.zero` digits. -/
theorem copyNatCell_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size n : ℕ) (st : Control)
    (tail scratch output : List Symbol) :
    Executes R size copyNatCell
      (frameStore st
        (encodeNat n ++ .separator :: tail) scratch output)
      (frameStore (some .separator)
        (.separator :: tail)
        ((encodeNat n).reverse ++ scratch) output)
      (4 * (encodeNat n).length + 1) := by
  let digits := n.bits.map
    (fun b => if b then Symbol.one else .zero)
  have hform : encodeNat n = .separator :: digits := rfl
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x)))
      (frameStore st
        (encodeNat n ++ .separator :: tail) scratch output)
      (frameStore (some .separator)
        (encodeNat n ++ .separator :: tail) scratch output) 1 := by
    simpa [frameStore, store, hform, Op.apply]
      using (Executes.atom
        (Op.peek Port.input (fun _ x => x))
          (frameStore st
            (encodeNat n ++ .separator :: tail)
            scratch output))
  have hfirst : Executes R size copyStep
      (frameStore (some .separator)
        (encodeNat n ++ .separator :: tail) scratch output)
      (frameStore
        (digits ++ .separator :: tail).head?
        (digits ++ .separator :: tail)
        (.separator :: scratch) output) 3 := by
    simpa [hform] using
      copyStep_exec R size .separator
        (digits ++ .separator :: tail) scratch output
  have hloop := copyUntilLoop_exec R size .separator
    digits tail (.separator :: scratch) output
    (separator_not_mem_digits n)
  have hClock : 1 + (3 + (4 * digits.length + 1)) = 4 * (encodeNat n).length + 1 := by
    simp only [hform, List.length_cons]
    omega
  have hRun := hpeek.seq (hfirst.seq hloop)
  rw [hClock] at hRun
  simpa [copyNatCell, hform, List.reverse_cons, List.append_assoc] using hRun

theorem copyGuardZero_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (st : Control) (tail scratch output : List Symbol) :
    Executes R size copyGuardZero
      (frameStore st (.separator :: tail) scratch output)
      (frameStore tail.head? tail
        (.separator :: scratch) output) 4 := by
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x)))
      (frameStore st (.separator :: tail) scratch output)
      (frameStore (some .separator)
        (.separator :: tail) scratch output) 1 := by
    simpa [frameStore, store, Op.apply] using
      (Executes.atom
        (Op.peek Port.input (fun _ x => x))
          (frameStore st (.separator :: tail)
            scratch output))
  simpa [copyGuardZero] using
    hpeek.seq
      (copyStep_exec R size .separator tail scratch output)

theorem copyToEndLoop_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (xs scratch output : List Symbol) :
    Executes R size
      (.loop Option.isSome copyStep)
      (frameStore xs.head? xs scratch output)
      (frameStore none []
        (xs.reverse ++ scratch) output)
      (4 * xs.length + 1) := by
  induction xs generalizing scratch with
  | nil =>
      simpa [frameStore] using
        (Executes.loop_false
          (R := R) (size := size)
          (s := frameStore none [] scratch output)
          (p := copyStep)
          (b := Option.isSome) (by rfl))
  | cons a rest ih =>
      have hstep := copyStep_exec R size a rest scratch output
      have htail := ih (a :: scratch)
      have hRun := Executes.loop_true (b := Option.isSome) (by rfl) hstep htail
      have hClock : 3 + (4 * rest.length + 1) + 1 = 4 * (a :: rest).length + 1 := by
        simp only [List.length_cons]
        omega
      rw [hClock] at hRun
      simpa [List.reverse_cons, List.append_assoc] using hRun

theorem copyToEnd_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (st : Control) (xs scratch output : List Symbol) :
    Executes R size copyToEnd
      (frameStore st xs scratch output)
      (frameStore none [] (xs.reverse ++ scratch) output)
      (4 * xs.length + 2) := by
  have hpeek : Executes R size
      (.atom (.peek .input (fun _ x => x)))
      (frameStore st xs scratch output)
      (frameStore xs.head? xs scratch output) 1 := by
    simpa [frameStore, store, Op.apply] using
      (Executes.atom
        (Op.peek Port.input (fun _ x => x))
          (frameStore st xs scratch output))
  have hloop := copyToEndLoop_exec R size xs scratch output
  have hClock : 1 + (4 * xs.length + 1) = 4 * xs.length + 2 := by omega
  rw [← hClock]
  exact hpeek.seq hloop

theorem expandMarker_exec
    (R : Unit → List Symbol → List Symbol → Prop)
    (size : ℕ) (tail scratch output : List Symbol) :
    Executes R size expandMarker
      (frameStore (some .zero) (.zero :: tail)
        scratch output)
      (frameStore none tail
        (.one :: .zero :: .separator :: scratch) output) 4 := by
  let s₀ := frameStore (some .zero) (.zero :: tail)
    scratch output
  let s₁ := frameStore none tail scratch output
  let s₂ := frameStore none tail (.separator :: scratch) output
  let s₃ := frameStore none tail (.zero :: .separator :: scratch) output
  let s₄ := frameStore none tail
    (.one :: .zero :: .separator :: scratch) output
  have h₁ : Executes R size
      (.atom (.pop .input (fun _ _ => none))) s₀ s₁ 1 := by
    exact popFrameInput_exec R size (some .zero) .zero tail scratch output (fun _ _ => none)
  have h₂ : Executes R size
      (.atom (.push .scratch (fun _ => .separator))) s₁ s₂ 1 :=
    pushFrameScratch_exec R size none tail scratch output (fun _ => .separator)
  have h₃ : Executes R size
      (.atom (.push .scratch (fun _ => .zero))) s₂ s₃ 1 :=
    pushFrameScratch_exec R size none tail (.separator :: scratch) output (fun _ => .zero)
  have h₄ : Executes R size
      (.atom (.push .scratch (fun _ => .one))) s₃ s₄ 1 :=
    pushFrameScratch_exec R size none tail (.zero :: .separator :: scratch) output (fun _ => .one)
  simpa [expandMarker, s₀, s₄,
    Nat.add_assoc] using
    h₁.seq (h₂.seq (h₃.seq h₄))

end HZPublicPairPhaseGuardProgram
end FairDivision.FE.Hardness
