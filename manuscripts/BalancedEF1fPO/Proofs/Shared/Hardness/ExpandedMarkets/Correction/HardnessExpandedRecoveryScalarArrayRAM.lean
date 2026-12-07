import Lax109476Proofs.RamRationalScalars
import Lax109476Proofs.RamRationalArrays
import Lax808846Proofs.Tactic
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Store a computed recovery scalar in a one-cell rational array

The LP source banks use rational arrays; intermediate budget arithmetic
uses named canonical scalar triples.  This fixed bridge copies the
three fields and stores the exact scalar in an allocated one-cell
array.  It performs no new arithmetic.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryScalarArrayRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds

/-- Copy one named scalar triple to the common arithmetic result. -/
def scalarToResult (name : String) : Com :=
  .seq (.assign "rat.s" (.var (name ++ ".s")))
    (.seq (.assign "rat.n" (.var (name ++ ".n")))
      (.assign "rat.d" (.var (name ++ ".d"))))

theorem scalarToResult_spec
    (name : String) (q : ℚ) (B H : ℕ)
    (hB : 1 < B) (hHB : H < B) (hq : Height q H)
    (hName : Lax109476Proofs.RamCopy.Disjoint name "rat") :
    Spec B (Value name q) (scalarToResult name)
      (fun _ τ => FractionOutput q τ) 6 := by
  have hsn : name ++ ".n" ≠ "rat.s" :=
    hName ".n" (by simp [Lax109476Proofs.RamCopy.suffixes])
      ".s" (by simp [Lax109476Proofs.RamCopy.suffixes])
  have hsd : name ++ ".d" ≠ "rat.s" :=
    hName ".d" (by simp [Lax109476Proofs.RamCopy.suffixes])
      ".s" (by simp [Lax109476Proofs.RamCopy.suffixes])
  have hnd : name ++ ".d" ≠ "rat.n" :=
    hName ".d" (by simp [Lax109476Proofs.RamCopy.suffixes])
      ".n" (by simp [Lax109476Proofs.RamCopy.suffixes])
  intro σ hσ
  have hsB := hσ.2.2.2.trans_lt hB
  have hnB : σ.vars (name ++ ".n") < B := by
    rw [hσ.2.1]
    exact hq.1.trans_lt hHB
  have hdB : σ.vars (name ++ ".d") < B := by
    rw [hσ.2.2.1]
    exact hq.2.trans_lt hHB
  have hCanonical : fractionValue (σ.vars (name ++ ".s")) q.num.natAbs q.den=q := by
    simpa only [hσ.2.1,hσ.2.2.1] using hσ.1
  run_vcg
  all_goals simp_all [scalarToResult, Value, FractionOutput,
    Ne.symm hsn, Ne.symm hsd, Ne.symm hnd]

/-- No dimension-dependent literal appears in the command. -/
def storeSingleton (name target : String) : Com :=
  .seq (scalarToResult name)
    (.seq (.assign "vec.i" (.lit 0)) (storeReduced target))

/-- A computed budget becomes the exact one-cell source-bank input. -/
theorem storeSingleton_spec
    (name target : String) (q : ℚ) (B H : ℕ)
    (hB : 1 < B) (hHB : H < B) (hq : Height q H)
    (hName : Lax109476Proofs.RamCopy.Disjoint name "rat") :
    Spec B
      (fun σ => Value name q σ ∧ Represents target [0] σ)
      (storeSingleton name target)
      (fun _ τ => Represents target [q] τ) 21 := by
  intro σ ⟨hScalar, hTarget⟩
  obtain ⟨υ, hResult, hFraction⟩ :=
    (scalarToResult_spec name q B H hB hHB hq hName) σ hScalar
  have hTargetυ : Represents target [0] υ := by
    rcases hTarget with ⟨hs, hn, hd⟩
    exact ⟨(hResult.frame_arr _ (by simp [scalarToResult,Com.warrs])).trans hs,
      (hResult.frame_arr _ (by simp [scalarToResult,Com.warrs])).trans hn,
      (hResult.frame_arr _ (by simp [scalarToResult,Com.warrs])).trans hd⟩
  let θ := υ.setVar "vec.i" 0
  have hIndex : Run B (.assign "vec.i" (.lit 0)) υ θ 2 := by
    simpa [θ, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  obtain ⟨τ, hStore, hStored⟩ :=
    (storeReduced_spec B target [0] q 0
      (by decide) hB (by omega)
      (hq.1.trans_lt hHB) (hq.2.trans_lt hHB))
      θ ⟨by simpa [θ, Represents] using hTargetυ,
        by simp [θ], by simpa [θ,FractionOutput,Env.setVar] using hFraction⟩
  exact ⟨τ, by simpa [storeSingleton] using hResult.seq (hIndex.seq hStore),
    by simpa using hStored⟩

end RecoveryScalarArrayRAM
end FairDivision.FE.Hardness
