import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordArray
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput

/-!
# One costed dense-edge input step for the FE source graph

After the framed vertex count, the source word contains one zero/one
edge word per ordered vertex pair. This fixed IMP+ body reads one word,
stores it at the current row-major array position, and advances the
cursor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphEdgeReadStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def readEdgeStep : Com :=
  .seq (.read "graph.bit")
    (.seq (.store "graph.edges"
      (.var "graph.i") (.var "graph.bit"))
      (.assign "graph.i"
        (.add (.var "graph.i") (.lit 1))))

theorem readEdgeStep_run
    (B i w : ℕ) (rest : List ℕ) (σ : Env)
    (hB : 1 < B) (hiB : i + 1 < B)
    (hwB : w < B)
    (hi : σ.vars "graph.i" = i)
    (harr : i < (σ.arrs "graph.edges").length)
    (hin : σ.inp = w :: rest) :
    ∃ τ, Run B readEdgeStep σ τ 8 ∧
      τ.arrs "graph.edges" =
        (σ.arrs "graph.edges").set i w ∧
      τ.vars "graph.i" = i + 1 ∧
      τ.inp = rest ∧ τ.out = σ.out := by
  let υ : Env := { σ.setVar "graph.bit" w with inp := rest }
  have hrRead : Run B (.read "graph.bit") σ υ 1 := by
    simpa [υ] using (Run.read hin)
  have hiυ : υ.vars "graph.i" = i := by
    simpa [υ, Env.setVar] using hi
  have hidxυ : (Expr.var "graph.i").evalB B υ = some i := by
    have hib : υ.vars "graph.i" < B := by
      rw [hiυ]
      omega
    simpa only [hiυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.i") hib)
  have hvalυ : (Expr.var "graph.bit").evalB B υ = some w := by
    have hb : υ.vars "graph.bit" < B := by
      simpa [υ, Env.setVar] using hwB
    simpa [υ, Env.setVar] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.bit") hb)
  have hiArrυ : i < (υ.arrs "graph.edges").length := by
    simpa [υ] using harr
  let θ := υ.setArr "graph.edges" i w
  have hrStore : Run B
      (.store "graph.edges" (.var "graph.i") (.var "graph.bit"))
      υ θ 3 := by
    simpa [θ, Expr.size] using
      (Run.store hidxυ hvalυ hiArrυ)
  have hiθ : θ.vars "graph.i" = i := by
    simpa [θ] using hiυ
  have hiθB : θ.vars "graph.i" < B := by
    rw [hiθ]
    omega
  have hidxθ : (Expr.var "graph.i").evalB B θ = some i := by
    simpa only [hiθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "graph.i") hiθB)
  have hone : (Expr.lit 1).evalB B θ = some 1 :=
    evalB_lit (by omega)
  have hnext :
      (Expr.add (.var "graph.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Expr.add_def, Bop.apply_add] using
      (evalB_bin (op := .add) hidxθ hone
        (by simpa only [Bop.apply_add] using hiB))
  let τ := θ.setVar "graph.i" (i + 1)
  have hrInc : Run B
      (.assign "graph.i"
        (.add (.var "graph.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnext)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [readEdgeStep, Nat.add_assoc] using
      (hrRead.seq (hrStore.seq hrInc))
  · simp [τ, θ, υ, Env.setArr]
  · simp [τ, Env.setVar]
  · rfl
  · rfl

end GraphEdgeReadStepRAM
end FairDivision.FE.Hardness
