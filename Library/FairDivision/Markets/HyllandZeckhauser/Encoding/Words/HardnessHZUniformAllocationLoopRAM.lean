import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUniformAllocationStepRAM

/-!
# One fixed counted HZ allocation validation pass

The allocation count is a runtime register computed as the square of the
market size. The induction is over the source trace, while the IMP+
command text remains unchanged for every count and input word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZUniformAllocationLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZTaggedEntryLoopRAM HZEntryTrace
open HZPriceTableRAM HZMalformedEntryRAM
open HZUniformAllocationStepRAM

/-- The fixed public allocation-record validator. -/
def uniformSkipHZAllocationEntries : Com :=
  .seq (.assign "hz.alloc.i" (.lit 0))
    (.while (.lt (.var "hz.alloc.i")
      (.var "hz.alloc.count"))
      uniformAllocationEntryStep)

/-- The while body implements the exact recursive trace parser from
any cursor/count split. The cursor is set to the total count after
both success and failure, so there is one termination condition. -/
theorem uniformAllocationLoop_spec
    (B i count : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hcountB : i + count < B) :
    Spec B
      (fun σ =>
        σ.vars "hz.alloc.i" = i ∧
        σ.vars "hz.alloc.count" = i + count ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (.while (.lt (.var "hz.alloc.i")
        (.var "hz.alloc.count"))
        uniformAllocationEntryStep)
      (fun σ τ =>
        (match decodeEntryTrace count bits with
        | none =>
            τ.inp = [] ∧
            τ.vars "input.remaining" = 0 ∧
            τ.vars "input.valid" = 0
        | some trace =>
            τ.inp = bitWords trace.rest ∧
            τ.vars "input.remaining" =
              (bitWords trace.rest).length ∧
            τ.vars "input.valid" = 1) ∧
        τ.vars "hz.alloc.i" = i + count ∧
        τ.vars "hz.alloc.count" = i + count ∧
        τ.out = σ.out)
      (150 * bits.length + 200 * count + 10) := by
  induction count generalizing i bits with
  | zero =>
      intro σ ⟨hi, hcount, hinp,
        hremaining, hvalid, _⟩
      have hcond :
          (Cond.lt (.var "hz.alloc.i")
            (.var "hz.alloc.count")).evalB B σ =
              some false := by
        simpa [hi, hcount] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "hz.alloc.i")
              (by simpa [hi] using hcountB))
            (evalB_var (B := B) (σ := σ) (x := "hz.alloc.count")
              (by simpa [hcount] using hcountB)))
      have hstop : Run B
          (.while (.lt (.var "hz.alloc.i")
            (.var "hz.alloc.count"))
            uniformAllocationEntryStep)
          σ σ 4 := by
        simpa [Cond.size, Expr.size] using
          (Run.while_false
            (c := uniformAllocationEntryStep) hcond)
      refine ⟨σ, hstop.mono (by omega), ?_, ?_, ?_, rfl⟩
      · simpa [decodeEntryTrace] using
          (show σ.inp = bitWords bits ∧
            σ.vars "input.remaining" =
              (bitWords bits).length ∧
            σ.vars "input.valid" = 1 from
            ⟨hinp, hremaining, hvalid⟩)
      · simpa using hi
      · simpa using hcount
  | succ count ih =>
      intro σ ⟨hi, hcount, hinp,
        hremaining, hvalid, hbounded⟩
      have hiB : i < B := by omega
      have htotalB : i + (count + 1) < B := by omega
      have hcond :
          (Cond.lt (.var "hz.alloc.i")
            (.var "hz.alloc.count")).evalB B σ =
              some true := by
        have hlt : i < i + (count + 1) := by omega
        simpa [hi, hcount, hlt] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "hz.alloc.i")
              (by simpa [hi] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "hz.alloc.count")
              (by simpa [hcount] using htotalB)))
      cases hfirst :
          FairDivision.FE.parseRationalEntryPrefix bits with
      | none =>
          obtain ⟨υ, hstep, hiυ, hcountυ,
            hinpυ, hremainingυ, hvalidυ, houtυ⟩ :=
            uniformAllocationEntryStep_rejected
              B i (i + (count + 1)) bits
              hB htotalB hfirst σ
              ⟨hi, hcount, hinp,
                hremaining, hvalid, hbounded⟩
          have hfalse :
              (Cond.lt (.var "hz.alloc.i")
                (.var "hz.alloc.count")).evalB B υ =
                  some false := by
            simpa [hiυ, hcountυ] using
              (evalB_condLt
                (evalB_var (B := B) (σ := υ) (x := "hz.alloc.i")
                  (by simpa [hiυ] using htotalB))
                (evalB_var (B := B) (σ := υ) (x := "hz.alloc.count")
                  (by simpa [hcountυ] using htotalB)))
          have hstop : Run B
              (.while (.lt (.var "hz.alloc.i")
                (.var "hz.alloc.count"))
                uniformAllocationEntryStep)
              υ υ 4 := by
            simpa [Cond.size, Expr.size] using
              (Run.while_false
                (c := uniformAllocationEntryStep)
                hfalse)
          obtain ⟨ks, hks, hbsStep⟩ := hstep
          obtain ⟨kt, hkt, hbsStop⟩ := hstop
          have hwhole : Run B
              (.while (.lt (.var "hz.alloc.i")
                (.var "hz.alloc.count"))
                uniformAllocationEntryStep)
              σ υ
              (150 * bits.length +
                200 * (count + 1) + 10) :=
            ⟨4 + ks + kt, by omega,
              .while_true hcond hbsStep hbsStop⟩
          refine ⟨υ, hwhole, ?_, hiυ,
            hcountυ, houtυ⟩
          simpa [decodeEntryTrace, hfirst] using
            (show υ.inp = [] ∧
              υ.vars "input.remaining" = 0 ∧
              υ.vars "input.valid" = 0 from
              ⟨hinpυ, hremainingυ, hvalidυ⟩)
      | some pair =>
          rcases pair with ⟨symbols, tail⟩
          have hshape :=
            parseRationalEntryPrefix_success_shape
              bits symbols tail hfirst
          have hframed : bits =
              framedEntryBits symbols tail := by
            simpa [framedEntryBits] using hshape
          have hentryPower :
              2 ^ ((framedEntryBits symbols tail).length + 1)
                < B := by
            simpa [hframed] using hB
          obtain ⟨hentryLen, htracks⟩ :=
            entryBoundsOfWholeWord
              B symbols tail hentryPower
          have htwoB : 2 < B := by
            have htwo : 2 ≤ 2 ^ (symbols.length + 1) := by
              have hpositive : 0 < 2 ^ symbols.length := by positivity
              rw [pow_succ]
              omega
            omega
          obtain ⟨υ, hstep, hiυ,
            hinpυ, hremainingυ, hvalidυ, houtυ⟩ :=
            uniformAllocationEntryStep_accepted
              B i symbols tail
              (by omega) htwoB
              hentryLen htracks σ
              ⟨hi,
                by simpa [hframed] using hinp,
                by simpa [hframed] using hremaining,
                hvalid, hbounded⟩
          have hcountυ : υ.vars "hz.alloc.count" =
              (i + 1) + count := by
            rw [hstep.frame_var "hz.alloc.count"
              (by decide)]
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcount
          have htailPower :
              2 ^ (tail.length + 1) < B := by
            have hlen : tail.length ≤ bits.length := by
              rw [hframed, framedEntryBits_length]
              omega
            exact (Nat.pow_le_pow_right
              (by decide) (by omega)).trans_lt hB
          obtain ⟨τ, hrest, hresult,
            hiτ, hcountτ, houtτ⟩ :=
            ih (i + 1) tail htailPower
              (by omega) υ
              ⟨hiυ, hcountυ, hinpυ,
                hremainingυ, hvalidυ,
                hstep.inpBounded hbounded⟩
          obtain ⟨ks, hks, hbsStep⟩ := hstep
          obtain ⟨kr, hkr, hbsRest⟩ := hrest
          have hlen :
              symbols.length + tail.length ≤
                bits.length := by
            rw [hframed, framedEntryBits_length]
            omega
          have hwhole : Run B
              (.while (.lt (.var "hz.alloc.i")
                (.var "hz.alloc.count"))
                uniformAllocationEntryStep)
              σ τ
              (150 * bits.length +
                200 * (count + 1) + 10) :=
            ⟨4 + ks + kr, by omega,
              .while_true hcond hbsStep hbsRest⟩
          refine ⟨τ, hwhole, ?_, ?_, ?_, ?_⟩
          · cases htail : decodeEntryTrace count tail <;>
              simpa [decodeEntryTrace, hfirst, htail] using hresult
          · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hiτ
          · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcountτ
          · exact houtτ.trans houtυ

/-- Full allocation pass from a count register, including the zero-count
case and malformed-entry default. -/
theorem uniformSkipHZAllocationEntries_spec
    (B count : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hcountB : count < B) :
    Spec B
      (fun σ =>
        σ.vars "hz.alloc.count" = count ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      uniformSkipHZAllocationEntries
      (fun σ τ =>
        (match decodeEntryTrace count bits with
        | none =>
            τ.inp = [] ∧
            τ.vars "input.remaining" = 0 ∧
            τ.vars "input.valid" = 0
        | some trace =>
            τ.inp = bitWords trace.rest ∧
            τ.vars "input.remaining" =
              (bitWords trace.rest).length ∧
            τ.vars "input.valid" = 1) ∧
        τ.out = σ.out)
      (150 * bits.length + 200 * count + 12) := by
  intro σ ⟨hcount, hinp,
    hremaining, hvalid, hbounded⟩
  let υ := σ.setVar "hz.alloc.i" 0
  have hassign : Run B
      (.assign "hz.alloc.i" (.lit 0)) σ υ 2 := by
    simpa [υ] using
      (Run.assign
        (evalB_lit (B := B) (σ := σ)
          (by omega : 0 < B)))
  have hiυ : υ.vars "hz.alloc.i" = 0 := by
    simp [υ, Env.setVar]
  have hcountυ : υ.vars "hz.alloc.count" =
      0 + count := by
    rw [hassign.frame_var "hz.alloc.count"
      (by decide)]
    simpa using hcount
  have hinpυ : υ.inp = bitWords bits := by
    rw [hassign.frame_inp (by decide)]
    exact hinp
  have hremainingυ : υ.vars "input.remaining" =
      (bitWords bits).length := by
    rw [hassign.frame_var "input.remaining"
      (by decide)]
    exact hremaining
  have hvalidυ : υ.vars "input.valid" = 1 := by
    rw [hassign.frame_var "input.valid"
      (by decide)]
    exact hvalid
  obtain ⟨τ, hloop, hresult, _, _, houtτ⟩ :=
    uniformAllocationLoop_spec B 0 count bits
      hB (by simpa using hcountB) υ
      ⟨hiυ, hcountυ, hinpυ,
        hremainingυ, hvalidυ,
        hassign.inpBounded hbounded⟩
  refine ⟨τ, ?_, hresult, ?_⟩
  · have hrun : Run B uniformSkipHZAllocationEntries σ τ
        (2 + (150 * bits.length + 200 * count + 10)) := by
      simpa only [uniformSkipHZAllocationEntries] using hassign.seq hloop
    exact hrun.mono (by omega)
  · exact houtτ.trans (hassign.out_eq (by decide))

end HZUniformAllocationLoopRAM
end FairDivision.FE.Hardness
