import ArithmeticPrograms.Machines.FiniteTM2Polytime
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZPublicAlphabetCoreCodec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-!
# Finite TM2 for the FE Boolean-to-numeric alphabet expansion

One public Boolean bit becomes one separator symbol for natural zero,
or a separator and one symbol for natural one. A fixed three-stack TM2
scans the Boolean input, places reversed cells on a scratch stack, and
reverses that scratch stack onto the output. The finite control and
linear step count are explicit. This converter is the missing input
alphabet half of the public answer machine bridge.


-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.FE.Hardness
namespace HZBooleanToNumericTM2

open Turing TM2 Polynomial
open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open HZPublicAlphabetCodec

inductive Port | input | output | scratch
  deriving DecidableEq, Fintype

inductive Label | scan | reverse
  deriving DecidableEq, Fintype

/-- The input stack has Boolean cells; output and scratch carry the
simulator's three-symbol natural-word alphabet. -/
def Alphabet : Port → Type
  | .input => Bool
  | .output => Symbol
  | .scratch => Symbol

instance alphabetFintype (k : Port) : Fintype (Alphabet k) := by
  cases k with
  | input => exact inferInstanceAs (Fintype Bool)
  | output => exact inferInstanceAs (Fintype Symbol)
  | scratch => exact inferInstanceAs (Fintype Symbol)

abbrev Control := Option Bool × Option Symbol

def reset : Control := (none, none)

/-- One entire input-cell expansion is one TM2 transition; the nested
statement has fixed finite size. -/
def scanStatement :
    TM2.Stmt Alphabet Label Control :=
  .peek .input (fun _ b => (b, none))
    (.branch (fun st => st.1.isSome)
      (.pop .input (fun st _ => st)
        (.push .scratch (fun _ => .separator)
          (.branch (fun st => st.1.getD false)
            (.push .scratch (fun _ => .one)
              (.load (fun _ => reset)
                (.goto (fun _ => .scan))))
            (.load (fun _ => reset)
              (.goto (fun _ => .scan))))))
      (.load (fun _ => reset)
        (.goto (fun _ => .reverse))))

/-- Reverse the generated symbol tape; reset the finite control at
halting so the terminal configuration is Mathlib's canonical one. -/
def reverseStatement :
    TM2.Stmt Alphabet Label Control :=
  .peek .scratch (fun _ a => (none, a))
    (.branch (fun st => st.2.isSome)
      (.pop .scratch (fun st _ => st)
        (.push .output
          (fun st => st.2.getD .separator)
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
    (input : List Bool)
    (output scratch : List Symbol) :
    ∀ k : Port, List (Alphabet k)
  | .input => input
  | .output => output
  | .scratch => scratch

private def cfg (label : Option Label)
    (input : List Bool)
    (output scratch : List Symbol) : machine.Cfg where
  l := label
  var := reset
  stk := «stacks» input output scratch

private theorem scan_step_cons
    (b : Bool) (rest : List Bool)
    (output scratch : List Symbol) :
    machine.step
      (cfg (some .scan) (b :: rest)
        output scratch) =
      some (cfg (some .scan) rest output
        ((encodeBooleanCell b).reverse ++
          scratch)) := by
  cases b <;>
    simp [machine, cfg, «stacks»,
      scanStatement, reset,
      encodeBooleanCell, TM2.step,
      TM2.stepAux, Function.update]
  all_goals
    congr 2
    funext k
    cases k <;> rfl

private theorem scan_step_nil
    (output scratch : List Symbol) :
    machine.step
      (cfg (some .scan) [] output scratch) =
      some (cfg (some .reverse) []
        output scratch) := by
  simp [machine, cfg, «stacks»,
    scanStatement, reset,
    TM2.step, TM2.stepAux,
    Function.update]

private theorem reverse_step_cons
    (a : Symbol) (rest output : List Symbol) :
    machine.step
      (cfg (some .reverse) []
        output (a :: rest)) =
      some (cfg (some .reverse) []
        (a :: output) rest) := by
  simp [machine, cfg, «stacks»,
    reverseStatement, reset,
    TM2.step, TM2.stepAux,
    Function.update]
  all_goals
    congr 2
    funext k
    cases k <;> rfl

private theorem reverse_step_nil
    (output : List Symbol) :
    machine.step
      (cfg (some .reverse) [] output []) =
      some (cfg none [] output []) := by
  simp [machine, cfg, «stacks»,
    reverseStatement, reset,
    TM2.step, TM2.stepAux,
    Function.update]

private theorem scan_iterate
    (bits : List Bool)
    (output scratch : List Symbol) :
    ((fun o : Option machine.Cfg =>
      o.bind machine.step)^[bits.length])
        (some (cfg (some .scan)
          bits output scratch)) =
      some (cfg (some .scan) [] output
        ((encode (bitWords bits)).reverse ++
          scratch)) := by
  induction bits generalizing scratch with
  | nil =>
      simp [encode, bitWords]
  | cons b rest ih =>
      rw [List.length_cons,
        Function.iterate_succ_apply]
      simp only [Option.bind_some,
        scan_step_cons]
      rw [ih]
      simp [encode_bitWords,
        List.reverse_append,
        List.append_assoc]

private theorem reverse_iterate
    (scratch output : List Symbol) :
    ((fun o : Option machine.Cfg =>
      o.bind machine.step)^[scratch.length])
        (some (cfg (some .reverse)
          [] output scratch)) =
      some (cfg (some .reverse) []
        (scratch.reverse ++ output) []) := by
  induction scratch generalizing output with
  | nil => rfl
  | cons a rest ih =>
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
      o.bind machine.step)^[
        bits.length +
          (encode (bitWords bits)).length + 2])
        (some (cfg (some .scan)
          bits [] [])) =
      some (cfg none []
        (encode (bitWords bits)) []) := by
  let w := encode (bitWords bits)
  have hscan :
      ((fun o : Option machine.Cfg =>
        o.bind machine.step)^[bits.length])
        (some (cfg (some .scan) bits [] [])) =
      some (cfg (some .scan) [] [] w.reverse) := by
    simpa [w] using scan_iterate bits [] []
  have hreverse :
      ((fun o : Option machine.Cfg =>
        o.bind machine.step)^[w.length])
        (some (cfg (some .reverse)
          [] [] w.reverse)) =
      some (cfg (some .reverse) [] w []) := by
    simpa [w] using reverse_iterate w.reverse []
  change ((fun o : Option machine.Cfg =>
      o.bind machine.step)^[
        bits.length + w.length + 2])
      (some (cfg (some .scan) bits [] [])) =
    some (cfg none [] w [])
  rw [show bits.length + w.length + 2 =
      (w.length + 2) + bits.length by omega]
  rw [Function.iterate_add_apply, hscan]
  rw [show w.length + 2 = (w.length + 1) + 1 by omega,
    Function.iterate_add_apply]
  simp only [Function.iterate_one,
    Option.bind_some, scan_step_nil]
  rw [show w.length + 1 = 1 + w.length by omega,
    Function.iterate_add_apply, hreverse]
  simp only [Function.iterate_one,
    Option.bind_some, reverse_step_nil]

/-- A finite polynomial-time TM2 expands every public Boolean word
into the pinned natural zero/one symbol tape. -/
noncomputable def booleanToNumericTM2 :
    Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool)
      (fun bits : List Bool =>
        encode (bitWords bits))
      (id : List Bool → List Bool) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Symbol
  time := C 3 * X + C 2
  outputsFun := by
    intro bits
    let w := encode (bitWords bits)
    refine ⟨⟨bits.length + w.length + 2, ?_⟩, ?_⟩
    · have hInit : Turing.initList machine bits =
          cfg (some .scan) bits [] [] := by
        simp [Turing.initList, machine, cfg]
        congr 1
        funext k
        cases k <;> simp [«stacks»]
      have hHalt : Turing.haltList machine w =
          cfg none [] w [] := by
        simp [Turing.haltList, machine, cfg]
        congr 1
        funext k
        cases k <;> simp [«stacks»]
      change ((fun o : Option machine.Cfg => o.bind machine.step)^[
        bits.length + w.length + 2])
        (some (Turing.initList machine (bits.map (id : Bool → Bool)))) =
          some (Turing.haltList machine (w.map (id : Symbol → Symbol)))
      rw [List.map_id, List.map_id, hInit, hHalt]
      exact reaches_halt bits
    · have hlen :=
        (encode_bitWords_length_le bits).2
      simp [w]
      omega

/-- Attach the finiteness of every literal converter stack alphabet. -/
noncomputable def booleanToNumericFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (id : List Bool → List Bool) (fun bits : List Bool => encode (bitWords bits)) (id : List Bool → List Bool) where
  toTM2ComputableInPolyTime := booleanToNumericTM2
  workingAlphabetFinite := by
    intro port
    change Fintype (Alphabet port)
    cases port <;> infer_instance

theorem booleanToNumeric_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (id : List Bool → List Bool) (fun bits : List Bool => encode (bitWords bits)) (id : List Bool → List Bool) := ⟨booleanToNumericFiniteComputer⟩

end HZBooleanToNumericTM2
end FairDivision.FE.Hardness
