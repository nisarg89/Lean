import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTablePublicRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTableSemanticBounds
import Mathlib.Tactic

/-!
# Complete public gate-table words

A complete source circuit ends immediately after its declared gate
records. The fixed final guard rejects extra input. The accepted
physical array retains the precise sparse index prefix of the
publicly decoded circuit. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitCompleteGateTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateTablePublicRAM
open CircuitSafeGateTableProgram
open CircuitGateTableSemanticBounds
open LiteralBitEmitterRAM

/-- Parse all declared records and reject an unconsumed source suffix. -/
def readCompleteGateTable : Com :=
  .seq safeReadWriteGateTable
    (.ite (.eq (.var "input.valid")
        (.lit 1))
      rejectTrailingSourceBits
      .skip)

/-- On arbitrary Boolean gate-table words, the physical complete
parser either rejects or returns a public circuit with an exact used
index prefix and no unconsumed input. -/
theorem readCompleteGateTable_total
    (n m B cap : ℕ)
    (source : List Bool)
    (initial : List ℕ)
    (hB : 4 < B)
    (hnB : n < B)
    (hmB : m < B)
    (hNB : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) *
        (n + m * 4) < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hsourceB : source.length + 1 < B)
    (hindexB : 7 * m < B)
    (hinitial : 7 * m ≤ initial.length) :
    Spec B
      (fun σ =>
        σ.vars "gate.count" = m ∧
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "edge.write" = 0 ∧
        σ.arrs "edge.indices" = initial ∧
        σ.inp = bitWords source ∧
        σ.vars "input.remaining" =
          source.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readCompleteGateTable
      (fun σ τ =>
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ C : PureCircuit n m,
            decodePureGateTable n m source =
              some (C.gate, []) ∧
            τ.inp = [] ∧
            τ.vars "edge.write" =
              (thresholdCircuitEdgeIndexList C).length ∧
            (τ.arrs "edge.indices").take
              (τ.vars "edge.write") =
                thresholdCircuitEdgeIndexList C ∧
            τ.vars "input.valid" = 1) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (((3000 * (source.length + 1) +
          4104) * m + 6) + 60) := by
  intro σ hσ
  obtain ⟨υ, hrTable, _,
      hremainingυ, hresultυ,
      hboundedυ, houtυ⟩ :=
    (safeReadWriteGateTable_public
      n m B cap source initial
      hB hnB hmB hNB hgraphSquare
      hcapPos hwidth hsourceB
      hindexB hinitial) σ hσ
  rcases hresultυ with hbad | hgood
  · have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some false := by
      simpa [hbad] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hbad]
              using (show 0 < B by omega)))
          (evalB_lit (by omega : 1 < B)))
    have hrSkip : Run B
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          rejectTrailingSourceBits
          .skip) υ υ 60 :=
      (Run.ite_false hcond
        (Run.skip (B := B) (σ := υ))).mono
          (by decide)
    have hr : Run B readCompleteGateTable
        σ υ
        (((3000 * (source.length + 1) +
          4104) * m + 6) + 60) := by
      simpa [readCompleteGateTable] using
        hrTable.seq hrSkip
    exact ⟨υ, hr, hremainingυ,
      Or.inl hbad, hboundedυ,
      houtυ⟩
  · rcases hgood with
      ⟨C, rest, hparse, hinυ,
        hcursorυ, hprefixυ, hvalidυ⟩
    have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some true := by
      simpa [hvalidυ] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hvalidυ]
              using (show 1 < B by omega)))
          (evalB_lit (by omega : 1 < B)))
    cases rest with
    | nil =>
        have hzero :
            υ.vars "input.remaining" = 0 := by
          simpa [hinυ, bitWords] using
            hremainingυ
        have hrGuard : Run B
            rejectTrailingSourceBits
            υ υ 20 :=
          rejectTrailingSourceBits_empty
            B υ (by omega) hzero
        have hrBranch : Run B
            (.ite (.eq (.var "input.valid")
                (.lit 1))
              rejectTrailingSourceBits
              .skip) υ υ 60 :=
          (Run.ite_true (d := (.skip : Com))
            hcond hrGuard).mono (by decide)
        have hr : Run B readCompleteGateTable
            σ υ
            (((3000 * (source.length + 1) +
              4104) * m + 6) + 60) := by
          simpa [readCompleteGateTable] using
            hrTable.seq hrBranch
        exact ⟨υ, hr, hremainingυ,
          Or.inr ⟨C, hparse,
            by simpa [bitWords] using hinυ,
            hcursorυ, hprefixυ,
            hvalidυ⟩,
          hboundedυ, houtυ⟩
    | cons b later =>
        have hrestBound :
            (b :: later).length + m ≤
              source.length :=
          gateTable_suffix_bound
            n m source C.gate
            (b :: later) hparse
        have hremainingPos :
            0 < υ.vars "input.remaining" := by
          rw [hremainingυ, hinυ]
          simp [bitWords]
        have hremainingB :
            υ.vars "input.remaining" < B := by
          rw [hremainingυ, hinυ]
          simpa [bitWords] using
            (show (b :: later).length < B by
              omega)
        obtain ⟨τ, hrGuard, hinvalid,
          hinτ, houtτ⟩ :=
          rejectTrailingSourceBits_nonempty
            B υ (by omega)
            hremainingPos hremainingB
        have hrBranch : Run B
            (.ite (.eq (.var "input.valid")
                (.lit 1))
              rejectTrailingSourceBits
              .skip) υ τ 60 :=
          (Run.ite_true (d := (.skip : Com))
            hcond hrGuard).mono (by decide)
        have hr : Run B readCompleteGateTable
            σ τ
            (((3000 * (source.length + 1) +
              4104) * m + 6) + 60) := by
          simpa [readCompleteGateTable] using
            hrTable.seq hrBranch
        refine ⟨τ, hr, ?_,
          Or.inl hinvalid,
          hrBranch.inpBounded hboundedυ,
          ?_⟩
        · rw [hrBranch.frame_var
            "input.remaining" (by decide),
            hremainingυ, hinτ]
        · exact houtτ.trans houtυ

end CircuitCompleteGateTableRAM
end FairDivision.FE.Hardness
