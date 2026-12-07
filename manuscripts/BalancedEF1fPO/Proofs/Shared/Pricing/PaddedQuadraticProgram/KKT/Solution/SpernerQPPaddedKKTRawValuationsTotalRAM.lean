import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadValuationsRAM
import Lax109476Proofs.RamReadArray

/-!
# Total first FE rational-array reader on arbitrary raw payload

This is the malformed-input companion to the successful raw valuation
lemma. The imported array loop always terminates after `n*m` iterations,
substitutes zero for malformed rational triples, and records failure in
`input.valid`. Later blocks may still run with that flag at zero; none can
restore it to one.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawValuationsTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadArray

/-- The first payload block has no successful-parse premise. -/
theorem readValuations_raw_total_spec
    (B M n m v : ℕ) (xs : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B) (hnmB : n * m < B)
    (hxB : xs.length < B) (hv : v ≤ 1)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.v.s").length = n * m ∧
        (σ.arrs "fe.v.n").length = n * m ∧
        (σ.arrs "fe.v.d").length = n * m ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      SpernerQPPaddedKKTReadValuationsRAM.readValuations
      (fun _ τ =>
        Represents "fe.v" (List.ofFn (values xs v (n * m))) τ ∧
        τ.inp = xs.drop (3 * (n * m)) ∧
        τ.vars "input.remaining" = (xs.drop (3 * (n * m))).length ∧
        τ.vars "input.valid" = flag xs v (n * m) ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = n * m ∧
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
      hflag, hbounded, hcount⟩ :=
    (readArray_spec B M (n * m) v "fe.v" xs
      h2 hMB hM hnmB hxB hv hwords)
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
  refine ⟨τ, ?_, hrep, hinp, hremaining,
    hflag, hbounded, hcount, hfeNτ, hfeMτ⟩
  simpa only [SpernerQPPaddedKKTReadValuationsRAM.readValuations,
    σ₁] using (hr₁.seq hr₂).mono
      (K' := (36 * M.size + 115) * (n * m) + 28) (by omega)

end FairDivision.FE.SpernerQPPaddedKKTRawValuationsTotalRAM
