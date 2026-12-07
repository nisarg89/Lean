import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryLoopRAM
import Mathlib.Tactic

/-!
# Counted binary scan after the physical cap is reached

Once the place register reaches `input.cap`, the fixed loop performs
only cursor increments and keeps the invalid flag at zero. This proves
termination of that malformed-input branch without trying to form an
exponentially large natural. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCappedBinaryOverflowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitCappedBinaryStepRAM
open CircuitCappedBinaryLoopRAM

/-- After invalidation at the cap, every remaining counted iteration
advances only the cursor. The physical input is left untouched. -/
theorem readCappedBinaryHeaderLoop_invalid_over_cap
    (B i r cap place : ℕ)
    (xs : List ℕ) (σ : Env)
    (hB : 2 < B)
    (hcount : i + r < B)
    (hcapB : cap < B)
    (hplaceB : place < B)
    (hover : cap ≤ place)
    (hi : σ.vars "graph.header.i" = i)
    (hlen :
      σ.vars "graph.header.len" = i + r)
    (hcap : σ.vars "input.cap" = cap)
    (hplace :
      σ.vars "graph.header.place" = place)
    (hvalid : σ.vars "input.valid" = 0)
    (hin : σ.inp = xs)
    (hremaining :
      σ.vars "input.remaining" = xs.length)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B readCappedBinaryHeaderLoop
        σ τ (44 * r + 4) ∧
      τ.vars "graph.header.i" = i + r ∧
      τ.vars "graph.header.len" = i + r ∧
      τ.vars "input.cap" = cap ∧
      τ.vars "graph.header.place" = place ∧
      τ.vars "input.valid" = 0 ∧
      τ.inp = xs ∧
      τ.vars "input.remaining" = xs.length ∧
      τ.InpBounded B ∧ τ.out = σ.out := by
  induction r generalizing i σ with
  | zero =>
      have hcond :
          (Cond.lt (.var "graph.header.i")
            (.var "graph.header.len")).evalB B σ =
              some false := by
        simpa [hi, hlen] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.i")
              (by simpa [hi] using hcount))
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.len")
              (by simpa [hlen] using hcount)))
      have hrStop : Run B
          readCappedBinaryHeaderLoop σ σ 4 := by
        simpa [readCappedBinaryHeaderLoop,
          Cond.size, Expr.size] using
          (Run.while_false
            (c := readCappedBinaryHeaderBit)
            hcond)
      exact ⟨σ, by simpa using hrStop,
        by simpa using hi,
        by simpa using hlen, hcap,
        hplace, hvalid, hin, hremaining,
        hbounded, rfl⟩
  | succ r ih =>
      have hcond :
          (Cond.lt (.var "graph.header.i")
            (.var "graph.header.len")).evalB B σ =
              some true := by
        have hiB : i < B := by omega
        have hlt :
            i < i + (r + 1) := by omega
        simpa [hi, hlen, hlt] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.i")
              (by simpa [hi] using hiB))
            (evalB_var (B := B) (σ := σ)
              (x := "graph.header.len")
              (by simpa [hlen] using hcount)))
      obtain ⟨υ, hrStep, hiυ, hcapυ,
        hplaceυ, hvalidυ, hinυ,
        hremainingυ, hboundedυ,
        houtυ⟩ :=
        readCappedBinaryHeaderBit_over_cap
          B i cap place σ hB
          (by omega) hcapB hplaceB hover
          hi hcap hplace hbounded
      have hlenυ :
          υ.vars "graph.header.len" =
            (i + 1) + r := by
        rw [hrStep.frame_var
          "graph.header.len" (by decide)]
        omega
      obtain ⟨τ, hrRest, hiτ, hlenτ,
        hcapτ, hplaceτ, hvalidτ,
        hinτ, hremainingτ, hboundedτ,
        houtτ⟩ :=
        ih (i + 1) υ
          (by omega) hiυ hlenυ
          hcapυ hplaceυ hvalidυ
          (hinυ.trans hin)
          (hremainingυ.trans hremaining)
          hboundedυ
      obtain ⟨kb, hkb, hbsStep⟩ := hrStep
      obtain ⟨kr, hkr, hbsRest⟩ := hrRest
      have hrWhole : Run B
          readCappedBinaryHeaderLoop σ τ
          (44 * (r + 1) + 4) := by
        unfold readCappedBinaryHeaderLoop
          at hbsRest ⊢
        exact ⟨4 + kb + kr, by omega,
          .while_true hcond hbsStep hbsRest⟩
      refine ⟨τ, hrWhole, ?_, ?_,
        hcapτ, hplaceτ, hvalidτ,
        hinτ, hremainingτ, hboundedτ,
        ?_⟩
      · omega
      · omega
      · exact houtτ.trans houtυ

end CircuitCappedBinaryOverflowRAM
end FairDivision.FE.Hardness
