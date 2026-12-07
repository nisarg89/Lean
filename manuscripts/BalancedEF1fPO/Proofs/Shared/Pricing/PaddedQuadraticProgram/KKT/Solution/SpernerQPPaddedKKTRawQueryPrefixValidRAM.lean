import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawHeaderRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTDimensionGuardRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadExtraction
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadRAM
import Lax109476Proofs.RamEllipsoidStep

/-!
# Successful arbitrary-word FE query-prefix parse on the fixed RAM reader

The pure prefix grammar can accept unreduced rational triples.  Its success
witness supplies all intermediate raw suffixes.  The fixed header and guard
then enter the four costed payload blocks and leave the exact FE data
represented, with the reply suffix untouched.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawQueryPrefixValidRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamEllipsoidStep
open FairDivision.FE

private def payloadCost (M : ℕ)
    (q : SpernerQPPaddedKKTQuery) : ℕ :=
  ((36 * M.size + 115) * (q.n * q.m) + 26) +
    (3 * ((36 * M.size + 115) + 28) +
      (2 * ((36 * M.size + 115) * q.n + 26) +
        ((36 * M.size + 115) * (q.m + q.n) + 52)))

theorem readQueryPrefix_raw_valid_spec
    (B M n m D C : ℕ) (xs reply : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hdecode : readSpernerQPPaddedKKTQueryPrefix
      ([n, m, D, C] ++ xs) = some (q, reply))
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B)
    (hxB : xs.length < B)
    (hSquareB : xs.length * xs.length < B)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ => q.InputExtents σ ∧
        σ.inp = ([n, m, D, C] ++ xs).length ::
          ([n, m, D, C] ++ xs) ∧ σ.InpBounded B)
      SpernerQPPaddedKKTQueryReaderRAM.readQueryPrefix
      (fun _ τ => q.Represented τ ∧
        τ.inp = reply ∧
        τ.vars "input.remaining" = reply.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B)
      (39 + 100 + (payloadCost M q + 10)) := by
  obtain ⟨hnEq, hmEq, hDEq, hCEq, ⟨hPayload⟩⟩ :=
    spernerQPPaddedKKTRawPayloadWitness_of_prefix
      n m D C xs q reply hdecode
  have hdim : n ≤ xs.length ∧ m ≤ xs.length ∧
      n * m ≤ xs.length := by
    by_contra hh
    simp [readSpernerQPPaddedKKTQueryPrefix, hh] at hdecode
  have hnmB : q.n * q.m < B := by
    rw [hnEq, hmEq]
    omega
  intro σ hσ
  rcases hσ with ⟨hExt, hin, hbounded⟩
  obtain ⟨τ₁, hr₁, hn₁, hm₁, hD₁, hC₁,
      hin₁, hrem₁, hvalid₁, hbounded₁⟩ :=
    (SpernerQPPaddedKKTRawHeaderRAM.readHeader_raw_spec
      B ([n, m, D, C] ++ xs) (by omega))
      σ ⟨hin, hbounded⟩
  have hn₁' : τ₁.vars "fe.n" = n := by simpa using hn₁
  have hm₁' : τ₁.vars "fe.m" = m := by simpa using hm₁
  have hD₁' : τ₁.vars "fe.D" = D := by simpa using hD₁
  have hC₁' : τ₁.vars "fe.C" = C := by simpa using hC₁
  have hin₁' : τ₁.inp = xs := by simpa using hin₁
  have hrem₁' : τ₁.vars "input.remaining" = xs.length := by
    simpa using hrem₁
  have hfullHeader : ¬([n, m, D, C] ++ xs).length < 4 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hvalid₁' : τ₁.vars "input.valid" = 1 := by
    simpa only [SpernerQPPaddedKKTRawHeaderRAM.headerValid,
      if_neg hfullHeader] using hvalid₁
  have harr : τ₁.arrs = σ.arrs := by
    funext a
    exact hr₁.frame_arr a (by
      change a ∉ ([] : List String)
      simp)
  have hExt₁ : q.InputExtents τ₁ := by
    simpa [SpernerQPPaddedKKTQuery.InputExtents,
      Extents, harr] using hExt
  obtain ⟨τ₂, hr₂, hsame⟩ :=
    (SpernerQPPaddedKKTDimensionGuardRAM.checkDimensions_valid_spec
      B n m xs.length hxB hnB hmB
      hdim.1 hdim.2.1 hdim.2.2)
      τ₁ ⟨hrem₁', hn₁', hm₁'⟩
  subst τ₂
  obtain ⟨τ₃, hr₃, hQ₃, hin₃,
      hrem₃, hvalid₃, hbounded₃⟩ :=
    (SpernerQPPaddedKKTRawPayloadRAM.readPayload_raw_valid_spec
      B M q xs reply hPayload h2 hMB hM
      (by simpa [hnEq] using hnB)
      (by simpa [hmEq] using hmB) hnmB hxB hwords)
      τ₁ ⟨hExt₁, hin₁', hrem₁', hvalid₁',
        hbounded₁, by simpa [hnEq] using hn₁',
        by simpa [hmEq] using hm₁',
        by simpa [hDEq] using hD₁',
        by simpa [hCEq] using hC₁'⟩
  change Run B SpernerQPPaddedKKTQueryReaderRAM.readPayload τ₁ τ₃
    (((36 * M.size + 115) * (q.n * q.m) + 28) +
      (3 * ((36 * M.size + 115) + 28) +
        (2 * ((36 * M.size + 115) * q.n + 26) +
          ((36 * M.size + 115) * (q.m + q.n) + 52)))) at hr₃
  have hb :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B τ₁ =
        some true := by
    simpa [hvalid₁'] using evalB_condEq
      (evalB_var (B := B) (σ := τ₁) (x := "input.valid")
        (by rw [hvalid₁']; omega))
      (evalB_lit (by omega : 1 < B))
  have hrun := hr₁.seq (hr₂.seq
    (Run.ite_true (d := Com.skip) hb hr₃))
  refine ⟨τ₃, ?_, hQ₃, hin₃,
    hrem₃, hvalid₃, hbounded₃⟩
  simpa only [SpernerQPPaddedKKTQueryReaderRAM.readQueryPrefix] using
    (hrun.mono (K' := 39 + 100 + (payloadCost M q + 10))
      (by simp only [Cond.size, Expr.size, payloadCost]; omega))

end FairDivision.FE.SpernerQPPaddedKKTRawQueryPrefixValidRAM
