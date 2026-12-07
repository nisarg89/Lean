import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeBinaryStepRAM
import Mathlib.Tactic

/-!
# Bounded physical binary step for arbitrary public input

The source tape can advertise a binary dimension far larger than a
polynomial-width RAM word. `input.cap` is an input-length-dependent
limit prepared before decoding. The fixed step uses the ordinary safe
bit reader while the binary place is below that cap; otherwise it
sets the invalid flag and advances the counted loop without further
arithmetic. On canonical promised input, the guard is always true.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCappedBinaryStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeBinaryStepRAM
open HZBinaryTrackUpdateRAM LiteralBitEmitterRAM

/-- The arithmetic branch is entered only while its place register
is below the precomputed cap. -/
def readCappedBinaryHeaderBit : Com :=
  .ite
    (.lt (.var "graph.header.place")
      (.var "input.cap"))
    readSafeBinaryHeaderBit
    (.seq (.assign "input.valid" (.lit 0))
      (.assign "graph.header.i"
        (.add (.var "graph.header.i") (.lit 1))))

/-- A canonical bit whose place fits the cap takes exactly the
original safe binary transition. -/
theorem readCappedBinaryHeaderBit_canonical
    (B i cap : ℕ) (st : BinaryScanState)
    (b : Bool) (tail : List ℕ) (σ : Env)
    (hB : 2 < B)
    (hinputLength : (bitWord b :: tail).length < B)
    (hindex : i + 1 < B)
    (hplace : 2 * st.place < B)
    (hvalue : st.value + bitWord b * st.place < B)
    (hcapB : cap < B)
    (hplaceCap : st.place < cap)
    (hi : σ.vars "graph.header.i" = i)
    (hcap : σ.vars "input.cap" = cap)
    (htrack : RepresentsTrack "graph.header" st σ)
    (hin : σ.inp = bitWord b :: tail)
    (hremaining :
      σ.vars "input.remaining" =
        (bitWord b :: tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readCappedBinaryHeaderBit σ τ 60 ∧
      RepresentsTrack "graph.header"
        (binaryScanStep st b) τ ∧
      τ.vars "graph.header.i" = i + 1 ∧
      τ.vars "input.cap" = cap ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  have hplaceVar :
      σ.vars "graph.header.place" = st.place :=
    htrack.2.1
  have hcond :
      (Cond.lt (.var "graph.header.place")
        (.var "input.cap")).evalB B σ =
          some true := by
    simpa [hplaceVar, hcap, hplaceCap] using
      (evalB_condLt
        (evalB_var (B := B) (σ := σ)
          (x := "graph.header.place")
          (by simpa only [hplaceVar] using
            (show st.place < B by omega)))
        (evalB_var (B := B) (σ := σ)
          (x := "input.cap")
          (by simpa only [hcap] using hcapB)))
  obtain ⟨τ, hrStep, htrackτ, hiτ,
    hinτ, hremainingτ, hvalidτ,
    hboundedτ, houtτ⟩ :=
    readSafeBinaryHeaderBit_canonical
      B i st b tail σ hB hinputLength
      hindex hplace hvalue hi htrack hin
      hremaining hvalid hbounded
  have hcapτ : τ.vars "input.cap" = cap := by
    rw [hrStep.frame_var "input.cap" (by decide)]
    exact hcap
  refine ⟨τ, ?_, htrackτ, hiτ, hcapτ,
    hinτ, hremainingτ, hvalidτ,
    hboundedτ, houtτ⟩
  exact (Run.ite_true
    (d := (.seq
      (.assign "input.valid" (.lit 0))
      (.assign "graph.header.i"
        (.add (.var "graph.header.i")
          (.lit 1)))))
    hcond hrStep).mono (by norm_num [Cond.size, Expr.size])

/-- When the place reaches the cap, this step performs no binary
arithmetic, records failure, and still advances the loop cursor. -/
theorem readCappedBinaryHeaderBit_over_cap
    (B i cap place : ℕ) (σ : Env)
    (hB : 2 < B)
    (hindex : i + 1 < B)
    (hcapB : cap < B)
    (hplaceB : place < B)
    (hover : cap ≤ place)
    (hi : σ.vars "graph.header.i" = i)
    (hcap : σ.vars "input.cap" = cap)
    (hplace :
      σ.vars "graph.header.place" = place)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readCappedBinaryHeaderBit σ τ 40 ∧
      τ.vars "graph.header.i" = i + 1 ∧
      τ.vars "input.cap" = cap ∧
      τ.vars "graph.header.place" = place ∧
      τ.vars "input.valid" = 0 ∧
      τ.inp = σ.inp ∧
      τ.vars "input.remaining" =
        σ.vars "input.remaining" ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  have hcond :
      (Cond.lt (.var "graph.header.place")
        (.var "input.cap")).evalB B σ =
          some false := by
    simpa [hplace, hcap, show ¬ place < cap by omega] using
      (evalB_condLt
        (evalB_var (B := B) (σ := σ)
          (x := "graph.header.place")
          (by simpa only [hplace] using hplaceB))
        (evalB_var (B := B) (σ := σ)
          (x := "input.cap")
          (by simpa only [hcap] using hcapB)))
  let υ := σ.setVar "input.valid" 0
  have hrInvalid : Run B
      (.assign "input.valid" (.lit 0))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit
        (by omega : 0 < B)))
  have hiυ : υ.vars "graph.header.i" = i := by
    simpa [υ, Env.setVar] using hi
  have hidxEval :
      (Expr.add (.var "graph.header.i")
        (.lit 1)).evalB B υ =
          some (i + 1) := by
    simpa only [hiυ, Bop.apply_add] using
      (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := υ)
          (x := "graph.header.i")
          (by simpa only [hiυ] using
            (show i < B by omega)))
        (evalB_lit (by omega : 1 < B))
        (by simpa only [hiυ, Bop.apply_add] using hindex))
  let τ := υ.setVar "graph.header.i" (i + 1)
  have hrIndex : Run B
      (.assign "graph.header.i"
        (.add (.var "graph.header.i")
          (.lit 1))) υ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign hidxEval
  have hrBranch : Run B
      (.seq (.assign "input.valid" (.lit 0))
        (.assign "graph.header.i"
          (.add (.var "graph.header.i")
            (.lit 1)))) σ τ 6 := by
    exact hrInvalid.seq hrIndex
  have hr : Run B readCappedBinaryHeaderBit
      σ τ 40 :=
    (Run.ite_false
      (c := readSafeBinaryHeaderBit)
      hcond hrBranch).mono (by norm_num [Cond.size, Expr.size])
  refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_,
    ?_, hr.inpBounded hbounded, ?_⟩
  · simp [τ, Env.setVar]
  · simpa [τ, υ, Env.setVar] using hcap
  · simpa [τ, υ, Env.setVar] using hplace
  · simp [τ, υ, Env.setVar]
  · simp [τ, υ, Env.setVar]
  · simp [τ, υ, Env.setVar]
  · rw [hrIndex.out_eq (by decide),
      hrInvalid.out_eq (by decide)]

end CircuitCappedBinaryStepRAM
end FairDivision.FE.Hardness
