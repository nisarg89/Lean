import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedAllocationRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedPricesRAM

/-!
# Total guarded parser for the complete HZ answer record

This composes the allocation and price traversals. The input-valid flag
detects a malformed entry; a nonzero remaining counter detects trailing
bits. Exactly when the public `decodeHZPriceTrace` accepts, the canonical
price arrays hold the public decoded price list. The command writes no
answer bits.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedRecordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZEntryTrace
open HZPriceTableRAM HZGuardedAllocationRAM
open HZGuardedPricesRAM

/-- Read `A²` allocation entries and, if still valid, the `A` price
entries. The caller checks that no trailing input bits remain. -/
def guardedReadHZPrices (A : ℕ) : Com :=
  .seq (guardedSkipEntries (A * A))
    (.ite (.eq (.var "input.valid") (.lit 1))
      (guardedReadPrices "hz.price" 0 A)
      .skip)

/-- An accepted record has the canonical public price list; every
rejected record has either an invalid flag or leftover input. -/
theorem guardedReadHZPrices_spec
    (B A : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hA : A < B) :
    Spec B
      (fun σ =>
        Represents "hz.price" (List.replicate A 0) σ ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (guardedReadHZPrices A)
      (fun σ τ =>
        (match decodeHZPriceTrace A bits with
          | none =>
              τ.vars "input.valid" = 0 ∨
              (τ.vars "input.valid" = 1 ∧
                0 < τ.vars "input.remaining" ∧
                τ.vars "input.remaining" < B)
          | some trace =>
              τ.vars "input.valid" = 1 ∧
              τ.vars "input.remaining" = 0 ∧
              τ.inp = [] ∧
              Represents "hz.price"
                (trace.priceSymbols.map
                  decodeRationalSymbolsDirect) τ) ∧
        τ.out = σ.out)
      (300 * bits.length +
        300 * (A * A + A) + 20) := by
  intro σ ⟨hrep, hinp, hremaining,
    hvalid, hbounded⟩
  have hTwo : 2 ≤ 2 ^ (bits.length + 1) := by
    have hPositive : 0 < 2 ^ bits.length := by positivity
    rw [pow_succ]
    omega
  have hSmall : 2 < B := hTwo.trans_lt hB
  have hskipWarrs (count : ℕ) :
      (guardedSkipEntries count).warrs = [] := by
    induction count with
    | zero => rfl
    | succ count ih =>
        simp [guardedSkipEntries, Com.warrs, ih,
          HZTaggedSymbolInputRAM.readRationalEntrySymbols,
          HZTaggedSymbolInputRAM.initEntryTracks,
          HZTaggedSymbolInputRAM.readTaggedSymbolAndNextMarker,
          HZTaggedSymbolInputRAM.readTaggedPayload,
          Lax109476Proofs.RamInput.safeRead,
          HZBinaryTrackUpdateRAM.updateTrack]
  obtain ⟨υ, hskip, hskipResult, houtυ⟩ :=
    guardedSkipEntries_spec B (A * A) bits hB
      σ ⟨hinp, hremaining, hvalid, hbounded⟩
  cases halloc : decodeEntryTrace (A * A) bits with
  | none =>
      have hskipCase :
          υ.inp = [] ∧
          υ.vars "input.remaining" = 0 ∧
          υ.vars "input.valid" = 0 := by
        simpa [halloc] using hskipResult
      have hbad : υ.vars "input.valid" = 0 :=
        hskipCase.2.2
      have hcond :
          (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
            some false := by
        simpa [hbad] using
          (evalB_condEq
            (evalB_var (B := B) (σ := υ)
              (x := "input.valid") (by
                rw [hbad]
                omega))
            (evalB_lit (B := B) (σ := υ)
              (by omega : 1 < B)))
      have hbranch := Run.ite_false
        (c := guardedReadPrices "hz.price" 0 A)
        hcond (Run.skip (B := B) (σ := υ))
      have hrun : Run B (guardedReadHZPrices A) σ υ
          (300 * bits.length +
            300 * (A * A + A) + 20) := by
        simpa [guardedReadHZPrices] using
          (hskip.seq hbranch).mono
            (by simp only [Cond.size, Expr.size]; omega)
      refine ⟨υ, hrun, ?_⟩
      simpa [decodeHZPriceTrace, halloc]
        using (show
          (υ.vars "input.valid" = 0 ∨
            (υ.vars "input.valid" = 1 ∧
              0 < υ.vars "input.remaining" ∧
              υ.vars "input.remaining" < B)) ∧
          υ.out = σ.out from
          ⟨Or.inl hbad, houtυ⟩)
  | some alloc =>
      have hskipCase :
          υ.inp = bitWords alloc.rest ∧
          υ.vars "input.remaining" =
            (bitWords alloc.rest).length ∧
          υ.vars "input.valid" = 1 := by
        simpa [halloc] using hskipResult
      have hinpυ := hskipCase.1
      have hremainingυ := hskipCase.2.1
      have hvalidυ := hskipCase.2.2
      have hrepυ : Represents "hz.price"
          (List.replicate A 0) υ := by
        have harr : υ.arrs = σ.arrs :=
          hskip.frame_arrs_eqOn (hskipWarrs (A * A))
        simpa [Represents, harr] using hrep
      have hshape := decodeEntryTrace_shape
        (A * A) bits alloc halloc
      have hrestLen : alloc.rest.length ≤ bits.length := by
        rw [hshape]
        simp [List.length_append]
      have hrestPower :
          2 ^ (alloc.rest.length + 1) < B :=
        (Nat.pow_le_pow_right (by decide)
          (by omega)).trans_lt hB
      obtain ⟨τ, hprices, hpriceResult, houtτ⟩ :=
        guardedReadPrices_spec B 0 A "hz.price"
          (List.replicate A 0) alloc.rest
          hrestPower (by simpa using hA)
          (by simp)
          υ ⟨hrepυ, hinpυ, hremainingυ,
            hvalidυ, hskip.inpBounded hbounded⟩
      have hcond :
          (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
            some true := by
        simpa [hvalidυ] using
          (evalB_condEq
            (evalB_var (B := B) (σ := υ)
              (x := "input.valid") (by
                rw [hvalidυ]
                omega))
            (evalB_lit (B := B) (σ := υ)
              (by omega : 1 < B)))
      have hbranch := Run.ite_true
        (d := (.skip : Com)) hcond hprices
      have hrun : Run B (guardedReadHZPrices A) σ τ
          (300 * bits.length +
            300 * (A * A + A) + 20) := by
        simpa [guardedReadHZPrices] using
          (hskip.seq hbranch).mono
            (by simp only [Cond.size, Expr.size]; omega)
      cases hprice : decodeEntryTrace A alloc.rest with
      | none =>
          have hpriceCase :
              τ.inp = [] ∧
              τ.vars "input.remaining" = 0 ∧
              τ.vars "input.valid" = 0 := by
            simpa [hprice] using hpriceResult
          have hbad : τ.vars "input.valid" = 0 :=
            hpriceCase.2.2
          refine ⟨τ, hrun, ?_⟩
          simpa [decodeHZPriceTrace, halloc, hprice]
            using (show
              (τ.vars "input.valid" = 0 ∨
                (τ.vars "input.valid" = 1 ∧
                  0 < τ.vars "input.remaining" ∧
                  τ.vars "input.remaining" < B)) ∧
              τ.out = σ.out from
              ⟨Or.inl hbad,
                by rw [houtτ, houtυ]⟩)
      | some prices =>
          have hpriceCase :
              Represents "hz.price"
                (overwritePrices
                  (List.replicate A 0) 0
                  (prices.symbols.map
                    decodeRationalSymbolsDirect)) τ ∧
              τ.inp = bitWords prices.rest ∧
              τ.vars "input.remaining" =
                (bitWords prices.rest).length ∧
              τ.vars "input.valid" = 1 := by
            simpa [hprice] using hpriceResult
          have hpricesRep := hpriceCase.1
          have hinpτ := hpriceCase.2.1
          have hremainingτ := hpriceCase.2.2.1
          have hvalidτ := hpriceCase.2.2.2
          cases htail : prices.rest with
          | nil =>
              have hcount := decodeEntryTrace_count
                A alloc.rest prices hprice
              have hdecodedLength :
                  (prices.symbols.map
                    decodeRationalSymbolsDirect).length = A := by
                simpa using hcount
              have hfinalRep : Represents "hz.price"
                  (prices.symbols.map
                    decodeRationalSymbolsDirect) τ := by
                rw [← hdecodedLength, overwritePrices_zeroArray] at hpricesRep
                exact hpricesRep
              refine ⟨τ, hrun, ?_⟩
              simpa [decodeHZPriceTrace, halloc,
                hprice, htail] using
                (show
                  (τ.vars "input.valid" = 1 ∧
                    τ.vars "input.remaining" = 0 ∧
                    τ.inp = [] ∧
                    Represents "hz.price"
                      (prices.symbols.map
                        decodeRationalSymbolsDirect) τ) ∧
                  τ.out = σ.out from
                  ⟨⟨hvalidτ,
                    by simpa [htail, bitWords] using
                      hremainingτ,
                    by simpa [htail, bitWords] using
                      hinpτ,
                    hfinalRep⟩,
                    by rw [houtτ, houtυ]⟩)
          | cons b rest =>
              have hleft :
                  0 < τ.vars "input.remaining" := by
                rw [hremainingτ, htail]
                simp [bitWords]
              have htailShape := decodeEntryTrace_shape
                A alloc.rest prices hprice
              have htailLen : prices.rest.length ≤ bits.length := by
                have hlocal : prices.rest.length ≤
                    alloc.rest.length := by
                  rw [htailShape]
                  simp [List.length_append]
                omega
              have hbitsB : bits.length < B := by
                exact (Nat.lt_two_pow_self (n := _)).trans
                  ((Nat.pow_le_pow_right (by decide)
                    (Nat.le_succ _)).trans_lt hB)
              have hremainingB :
                  τ.vars "input.remaining" < B := by
                rw [hremainingτ]
                simpa [bitWords] using
                  (lt_of_le_of_lt htailLen hbitsB)
              refine ⟨τ, hrun, ?_⟩
              simpa [decodeHZPriceTrace, halloc,
                hprice, htail] using
                (show
                  (τ.vars "input.valid" = 0 ∨
                    (τ.vars "input.valid" = 1 ∧
                      0 < τ.vars "input.remaining" ∧
                      τ.vars "input.remaining" < B)) ∧
                  τ.out = σ.out from
                  ⟨Or.inr ⟨hvalidτ, hleft,
                    hremainingB⟩,
                    by rw [houtτ, houtυ]⟩)

end HZGuardedRecordRAM
end FairDivision.FE.Hardness
