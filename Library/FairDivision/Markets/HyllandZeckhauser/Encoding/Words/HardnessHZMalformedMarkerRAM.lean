import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZMalformedEntryShape

/-!
# Exhausted marker read in the HZ rational-entry machine

After all complete three-bit symbols of a truncated entry, the next
marker read sees an empty tape. `safeRead` writes marker zero and flips the
validity flag to zero; the symbol loop then exits. This is the first of
three terminal malformed-entry leaves.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZMalformedMarkerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open HZTaggedSymbolInputRAM

/-- Read a missing marker and exit the tagged-symbol loop. The result is
invalid even if the input was valid before exhaustion. -/
theorem exhaustedMarker_spec
    (B v : ℕ) (hB : 1 < B) (hv : v ≤ 1) :
    Spec B
      (fun σ =>
        σ.inp = [] ∧
        σ.vars "input.remaining" = 0 ∧
        σ.vars "input.valid" = v ∧
        σ.InpBounded B)
      (.seq (safeRead "entry.marker")
        (.while (.eq (.var "entry.marker") (.lit 1))
          readTaggedSymbolAndNextMarker))
      (fun σ τ =>
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.vars "entry.marker" = 0 ∧
        τ.out = σ.out)
      14 := by
  intro σ ⟨hinp, hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hread, hmarker, hinpυ,
    hremainingυ, hvalidυ⟩ :=
    safeRead_spec B "entry.marker" [] v hB
      (by simp; omega) hv (by decide) (by decide)
      σ ⟨hinp, hremaining, hvalid, hbounded⟩
  simp at hmarker hinpυ hremainingυ hvalidυ
  have hcond :
      (Cond.eq (.var "entry.marker") (.lit 1)).evalB B υ =
        some false := by
    simpa [hmarker] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "entry.marker") (by
            rw [hmarker]
            omega))
        (evalB_lit (B := B) (σ := υ) hB))
  have hloop : Run B
      (.while (.eq (.var "entry.marker") (.lit 1))
        readTaggedSymbolAndNextMarker) υ υ 5 := by
    exact (Run.while_false
      (c := readTaggedSymbolAndNextMarker) hcond).mono (by
        simp [Cond.size, Expr.size])
  refine ⟨υ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hread.seq hloop
  · simpa using hinpυ
  · simpa using hremainingυ
  · simpa using hvalidυ
  · simpa using hmarker
  · exact hread.out_eq (by decide)

end HZMalformedMarkerRAM
end FairDivision.FE.Hardness
