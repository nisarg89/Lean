import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadWitness
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawValuationsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawScalarsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawWXiRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPricePositiveRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import Lax109476Proofs.RamEllipsoidStep

/-!
# Full FE payload on any successfully decoded raw query prefix

The four fixed RAM blocks match the eight pure decoder stages, including
unreduced rational triples.  All query fields remain represented, and the
unconsumed suffix is the framed LP solver reply.  The separate total invalid
branch will use the imported flag semantics to return `[]`.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawPayloadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixStorage
open Lax109476Proofs.RamReadBody
open Lax109476Proofs.RamEllipsoidStep
open FairDivision.FE

private def payloadCost (M : ℕ)
    (q : SpernerQPPaddedKKTQuery) : ℕ :=
  ((36 * M.size + 115) * (q.n * q.m) + 28) +
    (3 * ((36 * M.size + 115) + 28) +
      (2 * ((36 * M.size + 115) * q.n + 26) +
        ((36 * M.size + 115) * (q.m + q.n) + 52)))

theorem readPayload_raw_valid_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (xs reply : List ℕ)
    (h : SpernerQPPaddedKKTRawPayloadWitness q xs reply)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : q.n < B) (hmB : q.m < B)
    (hnmB : q.n * q.m < B)
    (hxB : xs.length < B)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ => q.InputExtents σ ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = q.n ∧ σ.vars "fe.m" = q.m ∧
        σ.vars "fe.D" = q.D ∧ σ.vars "fe.C" = q.C)
      SpernerQPPaddedKKTQueryReaderRAM.readPayload
      (fun _ τ => q.Represented τ ∧
        τ.inp = reply ∧
        τ.vars "input.remaining" = reply.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B)
      (payloadCost M q) := by
  obtain ⟨hwordV, hwordRho, hwordM0, hwordLam,
    hwordW, hwordXi, hwordPrice, hwordReply⟩ :=
    h.word_bounds M hwords
  obtain ⟨hlenV, hlenRho, hlenM0, hlenLam,
    hlenW, hlenXi, hlenPrice, hlenReply⟩ :=
    h.length_bounds
  intro σ hσ
  rcases hσ with ⟨hExt, hin, hrem, hvalid,
    hbounded, hn, hm, hD, hC⟩
  rcases hExt with ⟨hvExt, hρExt, hM0Ext, hlamExt,
    hwExt, hxiExt, hpriceExt, hpositiveExt⟩
  obtain ⟨τ₁, hr₁, hV₁, hin₁, hrem₁,
      hvalid₁, hbounded₁, hn₁, hm₁⟩ :=
    (SpernerQPPaddedKKTRawValuationsRAM.readValuations_raw_valid_spec
      B M xs h.afterV q.v h2 hMB hM hnB hmB hnmB
      hxB hwords h.hV)
      σ ⟨hvExt ".s" (by simp), hvExt ".n" (by simp),
        hvExt ".d" (by simp), hin, hrem, hvalid,
        hbounded, hn, hm⟩
  have hρExt₁ := extents_frame hr₁ "fe.rho" 1 hρExt (by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide)
  have hM0Ext₁ := extents_frame hr₁ "fe.M0" 1 hM0Ext (by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide)
  have hlamExt₁ := extents_frame hr₁ "fe.lam" 1 hlamExt (by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₂, hr₂, hρ₂, hM0₂, hlam₂, hV₂,
      hin₂, hrem₂, hvalid₂, hbounded₂, hfields₂⟩ :=
    (SpernerQPPaddedKKTRawScalarsRAM.readScalars_raw_valid_spec
      B M h.afterV h.afterRho h.afterM0 h.afterLam
      q.rho q.M₀ q.lam (flatten q.v) h2 hMB hM
      (by omega) hwordV h.hRho h.hM0 h.hLam)
      τ₁ ⟨hρExt₁ ".s" (by simp), hρExt₁ ".n" (by simp),
        hρExt₁ ".d" (by simp),
        hM0Ext₁ ".s" (by simp), hM0Ext₁ ".n" (by simp),
        hM0Ext₁ ".d" (by simp),
        hlamExt₁ ".s" (by simp), hlamExt₁ ".n" (by simp),
        hlamExt₁ ".d" (by simp),
        hin₁, hrem₁, hvalid₁, hbounded₁, hV₁⟩
  have hn₂ : τ₂.vars "fe.n" = q.n :=
    (hfields₂ "fe.n" (by simp
      [SpernerQPPaddedKKTRawRhoRAM.headerFields])).trans hn₁
  have hm₂ : τ₂.vars "fe.m" = q.m :=
    (hfields₂ "fe.m" (by simp
      [SpernerQPPaddedKKTRawRhoRAM.headerFields])).trans hm₁
  have hwExt₂ := extents_frame (hr₁.seq hr₂)
    "fe.w" q.n hwExt (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hxiExt₂ := extents_frame (hr₁.seq hr₂)
    "fe.xi" q.n hxiExt (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₃, hr₃, hW₃, hXi₃, hin₃,
      hrem₃, hvalid₃, hbounded₃, hn₃, hm₃⟩ :=
    (SpernerQPPaddedKKTRawWXiRAM.readWXi_raw_valid_spec
      B M q.m h.afterLam h.afterW h.afterXi q.w q.x.xi
      h2 hMB hM hnB hmB (by omega) hwordLam
      h.hW h.hXi)
      τ₂ ⟨hwExt₂ ".s" (by simp), hwExt₂ ".n" (by simp),
        hwExt₂ ".d" (by simp),
        hxiExt₂ ".s" (by simp), hxiExt₂ ".n" (by simp),
        hxiExt₂ ".d" (by simp),
        hin₂, hrem₂, hvalid₂, hbounded₂, hn₂, hm₂⟩
  have hpriceExt₃ := extents_frame
    (hr₁.seq (hr₂.seq hr₃)) "fe.price" q.m hpriceExt (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hpositiveExt₃ := extents_frame
    (hr₁.seq (hr₂.seq hr₃)) "fe.positiveXi" q.n hpositiveExt (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₄, hr₄, hPrice₄, hPositive₄, hin₄,
      hrem₄, hvalid₄, hbounded₄, hn₄, hm₄⟩ :=
    (SpernerQPPaddedKKTRawPricePositiveRAM.readPricePositive_raw_valid_spec
      B M h.afterXi h.afterPrice reply
      q.x.price q.x.positiveXi h2 hMB hM hnB hmB
      (by omega) hwordXi h.hPrice h.hPositive)
      τ₃ ⟨hpriceExt₃ ".s" (by simp),
        hpriceExt₃ ".n" (by simp),
        hpriceExt₃ ".d" (by simp),
        hpositiveExt₃ ".s" (by simp),
        hpositiveExt₃ ".n" (by simp),
        hpositiveExt₃ ".d" (by simp),
        hin₃, hrem₃, hvalid₃, hbounded₃, hn₃, hm₃⟩
  have hV₄ : Represents "fe.v" (flatten q.v) τ₄ :=
    represents_frame "fe.v" (flatten q.v) hV₂
      (hr₃.seq hr₄) (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  have hρ₄ : Represents "fe.rho" [q.rho] τ₄ :=
    represents_frame "fe.rho" [q.rho] hρ₂
      (hr₃.seq hr₄) (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  have hM0₄ : Represents "fe.M0" [q.M₀] τ₄ :=
    represents_frame "fe.M0" [q.M₀] hM0₂
      (hr₃.seq hr₄) (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  have hlam₄ : Represents "fe.lam" [q.lam] τ₄ :=
    represents_frame "fe.lam" [q.lam] hlam₂
      (hr₃.seq hr₄) (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  have hW₄ : Represents "fe.w" (List.ofFn q.w) τ₄ :=
    represents_frame "fe.w" (List.ofFn q.w) hW₃ hr₄ (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hXi₄ : Represents "fe.xi" (List.ofFn q.x.xi) τ₄ :=
    represents_frame "fe.xi" (List.ofFn q.x.xi) hXi₃ hr₄ (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hD₄ : τ₄.vars "fe.D" = q.D :=
    ((hr₁.seq (hr₂.seq (hr₃.seq hr₄))).frame_var
      "fe.D" (by decide)).trans hD
  have hC₄ : τ₄.vars "fe.C" = q.C :=
    ((hr₁.seq (hr₂.seq (hr₃.seq hr₄))).frame_var
      "fe.C" (by decide)).trans hC
  refine ⟨τ₄, ?_, ?_, hin₄, hrem₄,
    hvalid₄, hbounded₄⟩
  · simpa only [SpernerQPPaddedKKTQueryReaderRAM.readPayload,
      payloadCost] using
      (hr₁.seq (hr₂.seq (hr₃.seq hr₄))).mono
        (K' := payloadCost M q)
        (by dsimp [payloadCost]; simp only [Nat.mul_add]; omega)
  · exact ⟨hn₄, hm₄, hD₄, hC₄,
      hV₄, hρ₄, hM0₄, hlam₄, hW₄, hXi₄,
      hPrice₄, hPositive₄⟩

end FairDivision.FE.SpernerQPPaddedKKTRawPayloadRAM
