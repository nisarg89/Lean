import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUniformAllocationLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZUniformPriceRAM

/-!
# One fixed HZ allocation-and-price record reader

The market producer provides `A`, `A²`, and price-array extents in machine
registers. The command below has no market-size parameter and agrees with
the public all-word HZ price trace parser, including truncated and trailing
input defaults.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZUniformGuardedRecordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZEntryTrace
open HZPriceTableRAM
open HZUniformAllocationLoopRAM HZUniformPriceRAM

/-- The fixed allocation and price reader. Counts live only in registers. -/
def uniformGuardedReadHZPrices : Com :=
  .seq uniformSkipHZAllocationEntries
    (.ite (.eq (.var "input.valid") (.lit 1))
      uniformGuardedHZPrices .skip)

/-- Source-trace correctness for the fixed record reader on every Boolean
HZ answer word. The graph producer's count registers are explicit inputs. -/
theorem uniformGuardedReadHZPrices_spec
    (B A : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hA : A < B) («hA²» : A * A < B) :
    Spec B
      (fun σ =>
        Represents "hz.price" (List.replicate A 0) σ ∧
        σ.vars "hz.price.count" = A ∧
        σ.vars "hz.alloc.count" = A * A ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformGuardedReadHZPrices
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
      (500 * bits.length + 500 * (A * A + A) + 100) := by
  intro σ ⟨hrep, hpriceCount, hallocCount,
    hinp, hremaining, hvalid, hbounded⟩
  have hTwo : 2 ≤ 2 ^ (bits.length + 1) := by
    have hPositive : 0 < 2 ^ bits.length := by positivity
    rw [pow_succ]
    omega
  have hSmall : 2 < B := hTwo.trans_lt hB
  obtain ⟨υ, hskip, hskipResult, houtυ⟩ :=
    uniformSkipHZAllocationEntries_spec
      B (A * A) bits hB «hA²» σ
      ⟨hallocCount, hinp, hremaining,
        hvalid, hbounded⟩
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
        (c := uniformGuardedHZPrices)
        hcond (Run.skip (B := B) (σ := υ))
      have hrun : Run B uniformGuardedReadHZPrices
          σ υ
          (500 * bits.length +
            500 * (A * A + A) + 100) := by
        exact (hskip.seq hbranch).mono
          (by simp only [Cond.size, Expr.size]; omega)
      refine ⟨υ, hrun, ?_⟩
      simpa [decodeHZPriceTrace, halloc] using
        (show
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
          hskip.frame_arrs_eqOn (by decide)
        simpa [Represents, harr] using hrep
      have hpriceCountυ : υ.vars "hz.price.count" = A := by
        rw [hskip.frame_var "hz.price.count"
          (by decide)]
        exact hpriceCount
      have hshape := decodeEntryTrace_shape
        (A * A) bits alloc halloc
      have hrestLen : alloc.rest.length ≤ bits.length := by
        rw [hshape]
        simp [List.length_append]
      have hrestPower :
          2 ^ (alloc.rest.length + 1) < B :=
        (Nat.pow_le_pow_right (by decide : 0 < 2)
          (by omega)).trans_lt hB
      obtain ⟨τ, hprices, hpriceResult, houtτ⟩ :=
        uniformGuardedHZPrices_spec
          B A alloc.rest hrestPower hA
          υ ⟨hrepυ, hpriceCountυ,
            hinpυ, hremainingυ, hvalidυ,
            hskip.inpBounded hbounded⟩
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
      have hrun : Run B uniformGuardedReadHZPrices
          σ τ
          (500 * bits.length +
            500 * (A * A + A) + 100) := by
        exact (hskip.seq hbranch).mono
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
                (prices.symbols.map
                  decodeRationalSymbolsDirect) τ ∧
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
                    hpricesRep⟩,
                    by rw [houtτ, houtυ]⟩)
          | cons b rest =>
              have hleft :
                  0 < τ.vars "input.remaining" := by
                rw [hremainingτ, htail]
                simp [bitWords]
              have htailShape := decodeEntryTrace_shape
                A alloc.rest prices hprice
              have htailLen : prices.rest.length ≤
                  bits.length := by
                have hlocal : prices.rest.length ≤
                    alloc.rest.length := by
                  rw [htailShape]
                  simp [List.length_append]
                omega
              have hbitsB : bits.length < B := by
                exact (Nat.lt_two_pow_self (n := _)).trans
                  ((Nat.pow_le_pow_right (by decide : 0 < 2)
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

end HZUniformGuardedRecordRAM
end FairDivision.FE.Hardness
