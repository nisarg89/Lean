import ArithmeticPrograms.Machines.FiniteTM2Polytime
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZPublicAlphabetCoreCodec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-!
# Finite TM2 for the pinned numeric-symbol to Boolean output bridge

On a canonical tape of natural zero/one words, each cell begins with a
separator and has either no binary digit or the single digit `one`.
The fixed machine consumes these cells, writes Boolean bits in reverse
on a scratch stack, and reverses them onto the output stack. Its
behavior outside that canonical image is total but is not used by the
endpoint correctness theorem.


-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace HZNumericToBooleanTM2

open Turing TM2 Polynomial
open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open HZPublicAlphabetCodec

inductive Port | input | output | scratch
  deriving DecidableEq, Fintype

inductive Label | scan | reverse
  deriving DecidableEq, Fintype

/-- Input cells are the pinned symbols; output and scratch cells are
public Boolean bits. -/
def Alphabet : Port → Type
  | .input => Symbol
  | .output => Bool
  | .scratch => Bool

instance alphabetFintype (k : Port) : Fintype (Alphabet k) := by
  cases k with
  | input => exact inferInstanceAs (Fintype Symbol)
  | output => exact inferInstanceAs (Fintype Bool)
  | scratch => exact inferInstanceAs (Fintype Bool)

abbrev Control := Option Symbol × Option Bool

def reset : Control := (none, none)

/-- A scan transition consumes one canonical zero/one numeric cell.
The finite control distinguishes one binary digit from the next cell's
separator. -/
def scanStatement : TM2.Stmt Alphabet Label Control :=
  .peek .input (fun _ a => (a, none))
    (.branch (fun st => st.1.isSome)
      (.pop .input (fun st _ => st)
        (.peek .input (fun st a => (a, st.2))
          (.branch (fun st => decide (st.1 = some .one))
            (.pop .input (fun st _ => st)
              (.push .scratch (fun _ => true)
                (.load (fun _ => reset)
                  (.goto (fun _ => .scan)))))
            (.push .scratch (fun _ => false)
              (.load (fun _ => reset)
                (.goto (fun _ => .scan)))))))
      (.load (fun _ => reset)
        (.goto (fun _ => .reverse))))

def reverseStatement : TM2.Stmt Alphabet Label Control :=
  .peek .scratch (fun _ b => (none, b))
    (.branch (fun st => st.2.isSome)
      (.pop .scratch (fun st _ => st)
        (.push .output (fun st => st.2.getD false)
          (.load (fun _ => reset)
            (.goto (fun _ => .reverse)))))
      (.load (fun _ => reset) .halt))

def machine : FinTM2 where
  K := Port
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .scan
  σ := Control
  initialState := reset
  m
    | .scan => scanStatement
    | .reverse => reverseStatement

private def «stacks»
    (input : List Symbol) (output scratch : List Bool) :
    ∀ k : Port, List (Alphabet k)
  | .input => input
  | .output => output
  | .scratch => scratch

private def cfg (label : Option Label)
    (input : List Symbol) (output scratch : List Bool) :
    machine.Cfg where
  l := label
  var := reset
  stk := «stacks» input output scratch

private theorem scan_step_cell
    (b : Bool) (rest : List Bool)
    (output scratch : List Bool) :
    machine.step
      (cfg (some .scan)
        (encode (bitWords (b :: rest)))
        output scratch) =
      some (cfg (some .scan)
        (encode (bitWords rest))
        output (b :: scratch)) := by
  cases b <;> cases rest with
  | nil =>
      simp [machine, cfg, «stacks»,
        scanStatement, reset,
        encode_bitWords,
        encodeBooleanCell, TM2.step,
        TM2.stepAux, Function.update]
      all_goals
        congr 2
        funext k
        cases k <;> rfl
  | cons x xs =>
      cases x
      all_goals simp [machine, cfg, «stacks»,
        scanStatement, reset,
        encode_bitWords,
        encodeBooleanCell, TM2.step,
        TM2.stepAux, Function.update]
      all_goals
        congr 2
        funext k
        cases k <;> rfl

private theorem scan_step_nil
    (output scratch : List Bool) :
    machine.step (cfg (some .scan) [] output scratch) =
      some (cfg (some .reverse) [] output scratch) := by
  simp [machine, cfg, «stacks»,
    scanStatement, reset,
    TM2.step, TM2.stepAux,
    Function.update]

private theorem reverse_step_cons
    (b : Bool) (rest output : List Bool) :
    machine.step
      (cfg (some .reverse) [] output (b :: rest)) =
      some (cfg (some .reverse) []
        (b :: output) rest) := by
  simp [machine, cfg, «stacks»,
    reverseStatement, reset,
    TM2.step, TM2.stepAux,
    Function.update]
  all_goals
    congr 2
    funext k
    cases k <;> rfl

private theorem reverse_step_nil
    (output : List Bool) :
    machine.step
      (cfg (some .reverse) [] output []) =
      some (cfg none [] output []) := by
  simp [machine, cfg, «stacks»,
    reverseStatement, reset,
    TM2.step, TM2.stepAux,
    Function.update]

private theorem scan_iterate
    (bits : List Bool)
    (output scratch : List Bool) :
    ((fun o : Option machine.Cfg =>
      o.bind machine.step)^[bits.length])
        (some (cfg (some .scan)
          (encode (bitWords bits))
          output scratch)) =
      some (cfg (some .scan) [] output
        (bits.reverse ++ scratch)) := by
  induction bits generalizing scratch with
  | nil => rfl
  | cons b rest ih =>
      rw [List.length_cons,
        Function.iterate_succ_apply]
      simp only [Option.bind_some,
        scan_step_cell]
      rw [ih]
      simp [List.reverse_cons,
        List.append_assoc]

private theorem reverse_iterate
    (scratch output : List Bool) :
    ((fun o : Option machine.Cfg =>
      o.bind machine.step)^[scratch.length])
        (some (cfg (some .reverse)
          [] output scratch)) =
      some (cfg (some .reverse) []
        (scratch.reverse ++ output) []) := by
  induction scratch generalizing output with
  | nil => rfl
  | cons b rest ih =>
      rw [List.length_cons,
        Function.iterate_succ_apply]
      simp only [Option.bind_some,
        reverse_step_cons]
      rw [ih]
      simp [List.reverse_cons,
        List.append_assoc]

private theorem reaches_halt
    (bits : List Bool) :
    ((fun o : Option machine.Cfg =>
      o.bind machine.step)^[2 * bits.length + 2])
        (some (cfg (some .scan)
          (encode (bitWords bits)) [] [])) =
      some (cfg none [] bits []) := by
  have hs :
      ((fun o : Option machine.Cfg =>
        o.bind machine.step)^[bits.length])
          (some (cfg (some .scan)
            (encode (bitWords bits)) [] [])) =
        some (cfg (some .scan) [] []
          bits.reverse) := by
    simpa using scan_iterate bits [] []
  have hr := reverse_iterate bits.reverse []
  have hrev : bits.reverse.length = bits.length := by simp
  have hrr :
      ((fun o : Option machine.Cfg =>
        o.bind machine.step)^[bits.length])
          (some (cfg (some .reverse)
            [] [] bits.reverse)) =
        some (cfg (some .reverse) [] bits []) := by
    simpa using hr
  rw [show 2 * bits.length + 2 =
      (bits.length + 2) + bits.length by omega]
  rw [Function.iterate_add_apply, hs]
  rw [show bits.length + 2 = (bits.length + 1) + 1 by omega,
    Function.iterate_add_apply]
  simp only [Function.iterate_one,
    Option.bind_some, scan_step_nil]
  rw [show bits.length + 1 = 1 + bits.length by omega,
    Function.iterate_add_apply, hrr]
  simp only [Function.iterate_one,
    Option.bind_some, reverse_step_nil]

/-- The output alphabet transfer has a fixed finite TM2 and time
linear in the input symbol count. -/
noncomputable def numericToBooleanTM2 :
    Turing.TM2ComputableInPolyTime
      (fun bits : List Bool =>
        encode (bitWords bits))
      (id : List Bool → List Bool)
      (id : List Bool → List Bool) where
  tm := machine
  inputAlphabet := Equiv.refl Symbol
  outputAlphabet := Equiv.refl Bool
  time := C 2 * X + C 2
  outputsFun := by
    intro bits
    refine ⟨⟨2 * bits.length + 2, ?_⟩, ?_⟩
    · have hInit : Turing.initList machine (encode (bitWords bits)) =
          cfg (some .scan) (encode (bitWords bits)) [] [] := by
        simp [Turing.initList, machine, cfg]
        congr 1
        funext k
        cases k <;> simp [«stacks»]
      have hHalt : Turing.haltList machine bits =
          cfg none [] bits [] := by
        simp [Turing.haltList, machine, cfg]
        congr 1
        funext k
        cases k <;> simp [«stacks»]
      change ((fun o : Option machine.Cfg => o.bind machine.step)^[
        2 * bits.length + 2])
        (some (Turing.initList machine
          ((encode (bitWords bits)).map (id : Symbol → Symbol)))) =
          some (Turing.haltList machine (bits.map (id : Bool → Bool)))
      rw [List.map_id, List.map_id, hInit, hHalt]
      exact reaches_halt bits
    · have hlen :=
        (encode_bitWords_length_le bits).1
      simp
      omega

/-- Attach the finiteness of every literal converter stack alphabet. -/
noncomputable def numericToBooleanFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun bits : List Bool => encode (bitWords bits)) (id : List Bool → List Bool) (id : List Bool → List Bool) where
  toTM2ComputableInPolyTime := numericToBooleanTM2
  workingAlphabetFinite := by
    intro port
    change Fintype (Alphabet port)
    cases port <;> infer_instance

theorem numericToBoolean_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun bits : List Bool => encode (bitWords bits)) (id : List Bool → List Bool) (id : List Bool → List Bool) := ⟨numericToBooleanFiniteComputer⟩

end HZNumericToBooleanTM2
end FairDivision.FE.Hardness
