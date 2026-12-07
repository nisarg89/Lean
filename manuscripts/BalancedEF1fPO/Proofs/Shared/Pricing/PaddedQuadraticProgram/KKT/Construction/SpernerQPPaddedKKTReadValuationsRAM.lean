import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadHeaderRAM
import Lax109476Proofs.RamReadMatrix
import Lax808846Proofs.Tactic

/-!
# Costed row-major FE valuation reader

The FE query header supplies `n,m` in registers. This fixed command
sets the imported reader's vector count to `n*m` and reads the exact
row-major rational valuation table into the represented array `fe.v`.
It reuses Lax's verified matrix/vector equivalence, so no second
matrix parser is developed.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTReadValuationsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixStorage
open Lax109476Proofs.WordDecoding

def readValuations : Com :=
  .seq (.assign "vec.n" (.mul (.var "fe.n") (.var "fe.m")))
    (Lax109476Proofs.RamReadArray.readArray "fe.v")

theorem readValuations_spec {n m : ℕ}
    (B M : ℕ) (v : Fin n → Fin m → ℚ)
    (rest : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B) (hnmB : n * m < B)
    (hwordsB : (encodeRows v ++ rest).length < B)
    (hwords : ∀ z ∈ encodeRows v ++ rest, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.v.s").length = n * m ∧
        (σ.arrs "fe.v.n").length = n * m ∧
        (σ.arrs "fe.v.d").length = n * m ∧
        σ.inp = encodeRows v ++ rest ∧
        σ.vars "input.remaining" = (encodeRows v ++ rest).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      readValuations
      (fun _ τ =>
        Represents "fe.v" (flatten v) τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "vec.n" = n * m ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      ((36 * M.size + 115) * (n * m) + 28) := by
  rintro σ ⟨hAs, hAn, hAd, hinp, hrem, hvalid,
    hbound, hn, hm⟩
  have hreadN : (Expr.var "fe.n").evalB B σ = some n := by
    simpa only [hn] using
      (evalB_var (B := B) (σ := σ) (x := "fe.n")
        (by rw [hn]; exact hnB))
  have hreadM : (Expr.var "fe.m").evalB B σ = some m := by
    simpa only [hm] using
      (evalB_var (B := B) (σ := σ) (x := "fe.m")
        (by rw [hm]; exact hmB))
  have hmul :
      (Expr.mul (.var "fe.n") (.var "fe.m")).evalB B σ =
        some (n * m) := by
    apply evalB_bin hreadN hreadM
    simpa only [Bop.apply_mul] using hnmB
  have hassign : Run B
      (.assign "vec.n" (.mul (.var "fe.n") (.var "fe.m"))) σ
      (σ.setVar "vec.n" (n * m)) 4 := by
    simpa only [Expr.size] using Run.assign (x := "vec.n") hmul
  let τ := σ.setVar "vec.n" (n * m)
  have hreader := Lax109476Proofs.RamReadMatrix.readRows_valid_spec
    B M n m "fe.v" v rest
    h2 hMB hM hnmB hwordsB hwords
  have hτbound : τ.InpBounded B := hassign.inpBounded hbound
  obtain ⟨υ, hrun, hrepr, hυinp, hυrem, hυvalid,
    hυbound, hυcount⟩ := hreader τ (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hτbound, ?_⟩
      · simpa [τ, Env.setVar] using hAs
      · simpa [τ, Env.setVar] using hAn
      · simpa [τ, Env.setVar] using hAd
      · simpa only [τ, Env.setVar] using hinp
      · simpa [τ, Env.setVar] using hrem
      · simpa [τ, Env.setVar] using hvalid
      · simp [τ, Env.setVar])
  have hυn : υ.vars "fe.n" = n := by
    have hf := hrun.frame_var "fe.n" (by decide)
    simpa [τ, Env.setVar] using hf.trans (by simpa [τ, Env.setVar] using hn)
  have hυm : υ.vars "fe.m" = m := by
    have hf := hrun.frame_var "fe.m" (by decide)
    simpa [τ, Env.setVar] using hf.trans (by simpa [τ, Env.setVar] using hm)
  refine ⟨υ, ?_, hrepr, hυinp, hυrem,
    hυvalid, hυbound, hυcount, hυn, hυm⟩
  simpa only [readValuations, τ] using
    (hassign.seq hrun).mono
      (K' := (36 * M.size + 115) * (n * m) + 28) (by omega)

end FairDivision.FE.SpernerQPPaddedKKTReadValuationsRAM
