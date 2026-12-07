import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketUnaryGraphHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBinaryTrackUpdateRAM
import Mathlib.Tactic

/-!
# One costed binary dimension bit

The dimension body uses the same low-endian Mathlib natural codec as
FE rational entries. This step reuses the already written four-register
binary-track update, then advances a separate header cursor.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphBinaryHeaderStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM HZBinaryTrackUpdateRAM

def readBinaryHeaderBit : Com :=
  .seq (.read "entry.bit")
    (.seq (updateTrack "graph.header")
      (.assign "graph.header.i"
        (.add (.var "graph.header.i") (.lit 1))))

theorem readBinaryHeaderBit_run
    (B i : ℕ) (st : BinaryScanState) (b : Bool)
    (tail : List ℕ) (σ : Env)
    (hB : 2 < B)
    (hindex : i + 1 < B)
    (hplace : 2 * st.place < B)
    (hvalue : st.value + bitWord b * st.place < B)
    (hi : σ.vars "graph.header.i" = i)
    (htrack : RepresentsTrack "graph.header" st σ)
    (hin : σ.inp = bitWord b :: tail) :
    ∃ τ, Run B readBinaryHeaderBit σ τ 21 ∧
      RepresentsTrack "graph.header" (binaryScanStep st b) τ ∧
      τ.vars "graph.header.i" = i + 1 ∧
      τ.inp = tail ∧ τ.out = σ.out := by
  let υ : Env :=
    { σ.setVar "entry.bit" (bitWord b) with inp := tail }
  have hrRead : Run B (.read "entry.bit") σ υ 1 := by
    simpa [υ] using (Run.read hin)
  have htrackυ : RepresentsTrack "graph.header" st υ := by
    rcases htrack with ⟨hv, hp, hz, hs⟩
    exact ⟨by simpa [υ, Env.setVar] using hv,
      by simpa [υ, Env.setVar] using hp,
      by simpa [υ, Env.setVar] using hz,
      by simpa [υ, Env.setVar] using hs⟩
  have hbitυ : υ.vars "entry.bit" = bitWord b := by
    simp [υ, Env.setVar]
  obtain ⟨θ, hrUpdate, htrackθ, _⟩ :=
    (updateTrack_spec B "graph.header" st b
      hB hplace hvalue
      ⟨by decide, by decide, by decide, by decide⟩)
      υ ⟨htrackυ, hbitυ⟩
  have hiθ : θ.vars "graph.header.i" = i := by
    rw [hrUpdate.frame_var "graph.header.i" (by decide)]
    simpa [υ, Env.setVar] using hi
  have hidxEval :
      (Expr.add (.var "graph.header.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    have hiEval : (Expr.var "graph.header.i").evalB B θ = some i := by
      simpa only [hiθ] using
        (evalB_var (B := B) (σ := θ) (x := "graph.header.i")
          (by simpa only [hiθ] using (show i < B by omega)))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEval
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hindex))
  let τ := θ.setVar "graph.header.i" (i + 1)
  have hrIndex : Run B
      (.assign "graph.header.i"
        (.add (.var "graph.header.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hidxEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [readBinaryHeaderBit]
      using hrRead.seq (hrUpdate.seq hrIndex)
  · rcases htrackθ with ⟨hv, hp, hz, hs⟩
    exact ⟨by simpa [τ, Env.setVar] using hv,
      by simpa [τ, Env.setVar] using hp,
      by simpa [τ, Env.setVar] using hz,
      by simpa [τ, Env.setVar] using hs⟩
  · simp [τ, Env.setVar]
  · rw [hrIndex.frame_inp (by decide),
      hrUpdate.frame_inp (by decide)]
  · rw [hrIndex.out_eq (by decide),
      hrUpdate.out_eq (by decide)]
    rfl

end GraphBinaryHeaderStepRAM
end FairDivision.FE.Hardness
