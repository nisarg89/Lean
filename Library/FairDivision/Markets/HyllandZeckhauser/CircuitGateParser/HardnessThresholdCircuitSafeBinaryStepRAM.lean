import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeUnaryRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderStepRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Safe binary bit step of a public circuit dimension

A guarded read updates the low-endian track only for numeric zero/one
symbols. A different numeric symbol sets `input.valid` to zero. The
cursor still advances, so the counted loop has a physical input-length
bound on every tape.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeBinaryStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open HZBinaryTrackUpdateRAM LiteralBitEmitterRAM

def readSafeBinaryHeaderBit : Com :=
  .seq (safeRead "entry.bit")
    (.seq
      (.ite (.lt (.var "entry.bit") (.lit 2))
        (updateTrack "graph.header")
        (.assign "input.valid" (.lit 0)))
      (.assign "graph.header.i"
        (.add (.var "graph.header.i") (.lit 1))))

/-- On a genuine bit, the safe step has exactly the same binary-track
transition as the original canonical graph-header reader. -/
theorem readSafeBinaryHeaderBit_canonical
    (B i : ℕ) (st : BinaryScanState)
    (b : Bool) (tail : List ℕ) (σ : Env)
    (hB : 2 < B)
    (hinputLength : (bitWord b :: tail).length < B)
    (hindex : i + 1 < B)
    (hplace : 2 * st.place < B)
    (hvalue : st.value + bitWord b * st.place < B)
    (hi : σ.vars "graph.header.i" = i)
    (htrack : RepresentsTrack "graph.header" st σ)
    (hin : σ.inp = bitWord b :: tail)
    (hremaining :
      σ.vars "input.remaining" =
        (bitWord b :: tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readSafeBinaryHeaderBit σ τ 40 ∧
      RepresentsTrack "graph.header"
        (binaryScanStep st b) τ ∧
      τ.vars "graph.header.i" = i + 1 ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  obtain ⟨υ, hrRead, hbitυ, hinυ,
    hremainingυ, hvalidυ⟩ :=
    (safeRead_spec B "entry.bit"
      (bitWord b :: tail) 1
      (by omega) hinputLength (by decide)
      (by decide) (by decide))
      σ ⟨hin, hremaining, hvalid, hbounded⟩
  have htrackυ : RepresentsTrack
      "graph.header" st υ := by
    rcases htrack with ⟨hv, hp, hz, hs⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrRead.frame_var ("graph.header" ++ ".value")
        (by decide)]
      exact hv
    · rw [hrRead.frame_var ("graph.header" ++ ".place")
        (by decide)]
      exact hp
    · rw [hrRead.frame_var ("graph.header" ++ ".lastZero")
        (by decide)]
      exact hz
    · rw [hrRead.frame_var ("graph.header" ++ ".seen")
        (by decide)]
      exact hs
  have htrue :
      (Cond.lt (.var "entry.bit") (.lit 2)).evalB B υ =
        some true := by
    have hb : bitWord b < 2 := by
      cases b <;> decide
    simpa [hbitυ, hb] using
      (evalB_condLt
        (evalB_var (B := B) (σ := υ)
          (x := "entry.bit") (by
            simpa [hbitυ] using (hb.trans hB)))
        (evalB_lit (by omega : 2 < B)))
  obtain ⟨θ, hrUpdate, htrackθ, _⟩ :=
    (updateTrack_spec B "graph.header" st b
      hB hplace hvalue
      ⟨by decide, by decide, by decide,
        by decide⟩)
      υ ⟨htrackυ, hbitυ⟩
  have hiθ : θ.vars "graph.header.i" = i := by
    rw [hrUpdate.frame_var "graph.header.i"
      (by decide),
      hrRead.frame_var "graph.header.i"
        (by decide)]
    exact hi
  have hiEvalθ : (Expr.var "graph.header.i").evalB B θ = some i := by
    simpa only [hiθ] using
      (evalB_var (B := B) (σ := θ) (x := "graph.header.i")
        (by simpa only [hiθ] using (show i < B by omega)))
  have hidxEval :
      (Expr.add (.var "graph.header.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEvalθ
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hindex))
  let τ := θ.setVar "graph.header.i" (i + 1)
  have hrIndex : Run B
      (.assign "graph.header.i"
        (.add (.var "graph.header.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hidxEval
  have hrBranch : Run B
      (.ite (.lt (.var "entry.bit") (.lit 2))
        (updateTrack "graph.header")
        (.assign "input.valid" (.lit 0)))
      υ θ 20 := by
    simpa using
      (Run.ite_true
        (d := (.assign "input.valid" (.lit 0)))
        htrue hrUpdate).mono
          (by simp only [Cond.size, Expr.size]; omega)
  have hr : Run B readSafeBinaryHeaderBit
      σ τ 40 := by
    simpa [readSafeBinaryHeaderBit] using
      (hrRead.seq (hrBranch.seq hrIndex)).mono
        (by omega)
  refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_,
    hr.inpBounded hbounded, ?_⟩
  · rcases htrackθ with ⟨hv, hp, hz, hs⟩
    exact ⟨by simpa [τ, Env.setVar] using hv,
      by simpa [τ, Env.setVar] using hp,
      by simpa [τ, Env.setVar] using hz,
      by simpa [τ, Env.setVar] using hs⟩
  · simp [τ, Env.setVar]
  · rw [hrIndex.frame_inp (by decide),
      hrUpdate.frame_inp (by decide)]
    exact hinυ
  · rw [hrIndex.frame_var "input.remaining"
        (by decide),
      hrUpdate.frame_var "input.remaining"
        (by decide)]
    exact hremainingυ
  · rw [hrIndex.frame_var "input.valid"
        (by decide),
      hrUpdate.frame_var "input.valid"
        (by decide)]
    exact hvalidυ
  · rw [hrIndex.out_eq (by decide),
      hrUpdate.out_eq (by decide),
      hrRead.out_eq (by decide)]

end CircuitSafeBinaryStepRAM
end FairDivision.FE.Hardness
