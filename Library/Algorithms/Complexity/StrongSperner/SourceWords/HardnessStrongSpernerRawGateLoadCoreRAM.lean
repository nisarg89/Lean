import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolGateMemoryCore
import Lax808846Proofs.Reasoning

/-! Generic raw-bank command and indexed field evaluation. The parser-specific
certificate remains in RawGateLoadRAM; each declaration has one source owner. -/

set_option autoImplicit false
namespace FairDivision.FE.Hardness
namespace StrongSpernerRawGateLoadRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM

def loadRawBooleanGate : Com :=
  .seq
    (.assign "source.kind"
      (.get "raw.kind" (.var "raw.gate.i")))
    (.seq
      (.assign "source.arg0"
        (.get "raw.arg0" (.var "raw.gate.i")))
      (.assign "source.arg1"
        (.get "raw.arg1" (.var "raw.gate.i"))))

theorem evalRawField
    {gates B : ℕ}
    (i : Fin gates) (σ : Env)
    (a : String) (f : Fin gates → ℕ)
    (hGB : gates < B)
    (harr : σ.arrs a = List.ofFn f)
    (hcursor : σ.vars "raw.gate.i" = i.val)
    (hvalue : f i < B) :
    (Expr.get a (.var "raw.gate.i")).evalB B σ =
      some (f i) := by
  have hidx : (Expr.var "raw.gate.i").evalB B σ =
      some i.val := by
    simpa [hcursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "raw.gate.i")
        (by simpa [hcursor] using
          i.isLt.trans hGB))
  have hcell : (σ.arrs a)[i.val]? = some (f i) := by
    rw [harr]
    simp [List.getElem?_ofFn, i.isLt]
  exact evalB_get hidx hcell hvalue

end StrongSpernerRawGateLoadRAM
end FairDivision.FE.Hardness
