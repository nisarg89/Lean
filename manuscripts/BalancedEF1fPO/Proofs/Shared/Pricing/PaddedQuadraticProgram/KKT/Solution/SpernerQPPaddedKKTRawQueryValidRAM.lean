import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawQueryPrefixValidRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawQueryFinishGrammar
import Lax109476Proofs.RamReadBody

/-!
# Costed successful full FE query parse on arbitrary rational spellings

A full pure decode may accept unreduced rational triples. The costed reader
normalizes those triples into its arrays, then the trailing-input check
accepts with an empty physical suffix. This is the precise represented-data
postcondition needed by the LP datum builder.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawQueryValidRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open FairDivision.FE

private def payloadCost (M : ℕ)
    (q : SpernerQPPaddedKKTQuery) : ℕ :=
  ((36 * M.size + 115) * (q.n * q.m) + 26) +
    (3 * ((36 * M.size + 115) + 28) +
      (2 * ((36 * M.size + 115) * q.n + 26) +
        ((36 * M.size + 115) * (q.m + q.n) + 52)))

theorem readQuery_raw_valid_spec
    (B M n m D C : ℕ) (xs : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hdecode : decodeSpernerQPPaddedKKTQuery
      ([n, m, D, C] ++ xs) = some q)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B)
    (hxB : xs.length < B)
    (hSquareB : xs.length * xs.length < B)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ => q.InputExtents σ ∧
        σ.inp = ([n, m, D, C] ++ xs).length ::
          ([n, m, D, C] ++ xs) ∧ σ.InpBounded B)
      SpernerQPPaddedKKTQueryReaderRAM.readQuery
      (fun _ τ => q.Represented τ ∧
        τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B)
      (39 + 100 + (payloadCost M q + 10) + 6) := by
  have hprefix : readSpernerQPPaddedKKTQueryPrefix
      ([n, m, D, C] ++ xs) = some (q, []) :=
    SpernerQPPaddedKKTRawQueryFinishGrammar.decode_some_implies_prefix_nil
      ([n, m, D, C] ++ xs) q hdecode
  intro σ hσ
  obtain ⟨τ₁, hr₁, hq₁, hin₁,
      hrem₁, hvalid₁, hbound₁⟩ :=
    (SpernerQPPaddedKKTRawQueryPrefixValidRAM.readQueryPrefix_raw_valid_spec
      B M n m D C xs [] q hprefix h2 hMB hM
      hnB hmB hxB hSquareB hwords)
      σ hσ
  change Run B SpernerQPPaddedKKTQueryReaderRAM.readQueryPrefix σ τ₁
    (39 + 100 + (payloadCost M q + 10)) at hr₁
  obtain ⟨τ₂, hr₂, hrem₂, hvalid₂⟩ :=
    (Lax109476Proofs.RamReadBody.finishInput_spec B 0 1
      (by omega)) τ₁ ⟨hrem₁, hvalid₁⟩
  have hq₂ : q.Represented τ₂ :=
    q.represented_frame hq₁ hr₂
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha s hs
        change a ++ s ∉ ([] : List String)
        simp)
  refine ⟨τ₂, ?_, hq₂, ?_, ?_, ?_,
    hr₂.inpBounded hbound₁⟩
  · simpa only [SpernerQPPaddedKKTQueryReaderRAM.readQuery] using hr₁.seq hr₂
  · exact (hr₂.frame_inp (by decide)).trans hin₁
  · simpa using hrem₂
  · simpa using hvalid₂

end FairDivision.FE.SpernerQPPaddedKKTRawQueryValidRAM
