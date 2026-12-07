import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphLengthAnswerFrame
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWordTotalRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Fixed graph-length guard before public HZ answer decoding

The total source producer prepends the number of graph cells. Zero
returns the empty default before reading the answer frame as graph
header. Positive length enters the shared degree-guarded graph/HZ
answer decoder. The command is independent of all source and graph
literals.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGraphLengthGuardRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open HZGuardedGraphBackendRAM LiteralBitEmitterRAM

/-- Physical answer stage with an outer tape-length cell and a graph
only-length cell. -/
def graphLengthGuardedAnswerRAM
    (s : ThresholdMarketScale) : Com :=
  .seq startInput
    (.seq (.read "graph.word.length")
      (.ite (.lt (.lit 0)
          (.var "graph.word.length"))
        (guardedGraphWordHZAnswerRAM s)
        .skip))

/-- On a zero graph length, the fixed program returns immediately and
leaves the entire framed HZ answer suffix unread. -/
theorem graphLengthGuardedAnswer_zero_spec
    (s : ThresholdMarketScale)
    (B : ℕ) (tail : List ℕ)
    (hB : 1 < B)
    (hlen : (0 :: tail).length < B) :
    Spec B
      (fun σ =>
        σ.inp = (0 :: tail).length :: 0 :: tail ∧
        σ.InpBounded B)
      (graphLengthGuardedAnswerRAM s)
      (fun σ τ =>
        τ.out = σ.out ∧
        τ.inp = tail)
      9 := by
  intro σ ⟨hinp, hbounded⟩
  obtain ⟨υ, hrStart, hinυ, _, _, _, _⟩ :=
    startInput_spec B (0 :: tail) hB σ
      ⟨hinp, hbounded⟩
  let θ : Env :=
    { υ.setVar "graph.word.length" 0 with
      inp := tail }
  have hrRead : Run B
      (.read "graph.word.length") υ θ 1 := by
    simpa [θ] using Run.read hinυ
  have hflag : θ.vars "graph.word.length" = 0 := by
    simp [θ, Env.setVar]
  have hcond :
      (Cond.lt (.lit 0)
        (.var "graph.word.length")).evalB B θ =
          some false := by
    simpa [hflag] using
      (evalB_condLt
        (evalB_lit (by omega : 0 < B))
        (evalB_var (B := B) (σ := θ)
          (x := "graph.word.length")
          (by simpa [hflag] using
            (show 0 < B by omega))))
  have hrSkip : Run B
      (.ite (.lt (.lit 0)
          (.var "graph.word.length"))
        (guardedGraphWordHZAnswerRAM s)
        .skip) θ θ 5 := by
    simpa [Cond.size, Expr.size] using
      (Run.ite_false
        (c := guardedGraphWordHZAnswerRAM s)
        hcond (Run.skip (B := B) (σ := θ)))
  refine ⟨θ, ?_, ?_, ?_⟩
  · simpa [graphLengthGuardedAnswerRAM,
      Nat.add_assoc] using
      hrStart.seq (hrRead.seq hrSkip)
  · rw [hrRead.out_eq (by decide), hrStart.out_eq (by decide)]
  · rfl

/-- Every canonical public graph word includes its natural header. -/
theorem canonicalGraphWord_positive {n : ℕ} (G : ThresholdGraph n) :
    0 < (bitWords (thresholdGraphBits G)).length := by
  simp only [bitWords, List.length_map, thresholdGraphBits_length]
  omega

end HZGraphLengthGuardRAM
end FairDivision.FE.Hardness
