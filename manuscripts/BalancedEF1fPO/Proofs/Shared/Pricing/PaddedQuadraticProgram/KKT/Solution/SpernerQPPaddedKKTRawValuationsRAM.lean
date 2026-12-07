import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadValuationsRAM
import ArithmeticPrograms.LinearProgramming.LaxRawRowsFlat
import Lax109476Proofs.RamReadArray

/-!
# FE valuation reader for any successfully decoded raw row table

The costed array reader normalizes nonreduced rational triples.  The pure
row-major bridge identifies its flat vector with the FE table returned by
`WordDecoding.readRows`, so the canonical spelling of `encodeRows` is not
required for the operational FE decoder.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawValuationsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixStorage
open Lax109476Proofs.WordDecoding

theorem readValuations_raw_valid_spec {n m : ℕ}
    (B M : ℕ) (xs rest : List ℕ)
    (v : Fin n → Fin m → ℚ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B) (hnmB : n * m < B)
    (hxB : xs.length < B) (hwords : ∀ z ∈ xs, z ≤ M)
    (hdecode : readRows m n xs = some (v, rest)) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.v.s").length = n * m ∧
        (σ.arrs "fe.v.n").length = n * m ∧
        (σ.arrs "fe.v.d").length = n * m ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      SpernerQPPaddedKKTReadValuationsRAM.readValuations
      (fun _ τ =>
        Represents "fe.v" (flatten v) τ ∧
        τ.inp = rest ∧
        τ.vars "input.remaining" = rest.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      ((36 * M.size + 115) * (n * m) + 28) := by
  rintro σ ⟨hs, hn, hd, hin, hrem, hvalid,
    hbound, hfeN, hfeM⟩
  have hreadN : (Expr.var "fe.n").evalB B σ = some n := by
    simpa only [hfeN] using
      (evalB_var (B := B) (σ := σ) (x := "fe.n")
        (by rw [hfeN]; exact hnB))
  have hreadM : (Expr.var "fe.m").evalB B σ = some m := by
    simpa only [hfeM] using
      (evalB_var (B := B) (σ := σ) (x := "fe.m")
        (by rw [hfeM]; exact hmB))
  have hmul :
      (Expr.mul (.var "fe.n") (.var "fe.m")).evalB B σ =
        some (n * m) := by
    apply evalB_bin hreadN hreadM
    simpa only [Bop.apply_mul] using hnmB
  let σ₁ := σ.setVar "vec.n" (n * m)
  have hr₁ : Run B
      (.assign "vec.n" (.mul (.var "fe.n") (.var "fe.m")))
      σ σ₁ 4 := by
    simpa only [σ₁, Expr.size] using Run.assign (x := "vec.n") hmul
  have hσ₁bound : σ₁.InpBounded B := hr₁.inpBounded hbound
  obtain ⟨τ, hr₂, hrep, hinp, hremaining,
      hflag, hbounded, _⟩ :=
    (Lax109476Proofs.RamReadArray.readArray_valid_spec
      B M (n * m) "fe.v" xs
      (fun k : Fin (n * m) => v k.divNat k.modNat) rest
      h2 hMB hM hnmB hxB hwords
      (FairDivision.Optimization.readRows_as_flatVector
        m n xs rest v hdecode))
      σ₁
      (by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hσ₁bound, ?_⟩
        · simpa [σ₁, Env.setVar] using hs
        · simpa [σ₁, Env.setVar] using hn
        · simpa [σ₁, Env.setVar] using hd
        · simpa only [σ₁, Env.setVar] using hin
        · simpa [σ₁, Env.setVar] using hrem
        · simpa [σ₁, Env.setVar] using hvalid
        · simp [σ₁, Env.setVar])
  have hfeNτ : τ.vars "fe.n" = n :=
    (hr₂.frame_var "fe.n" (by decide)).trans
      (by simpa [σ₁, Env.setVar] using hfeN)
  have hfeMτ : τ.vars "fe.m" = m :=
    (hr₂.frame_var "fe.m" (by decide)).trans
      (by simpa [σ₁, Env.setVar] using hfeM)
  refine ⟨τ, ?_, by simpa only [flatten] using hrep,
    hinp, hremaining, hflag, hbounded, hfeNτ, hfeMτ⟩
  simpa only [SpernerQPPaddedKKTReadValuationsRAM.readValuations,
    σ₁] using (hr₁.seq hr₂).mono
      (K' := (36 * M.size + 115) * (n * m) + 28) (by omega)

end FairDivision.FE.SpernerQPPaddedKKTRawValuationsRAM
