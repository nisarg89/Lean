import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordBranchesRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordCodecBridge
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTagTotalRAM
import Mathlib.Tactic

/-!
# Total guarded Pure-Circuit gate-record parser

Every Boolean source suffix either rejects or yields exactly the
public finite gate record and remaining suffix. The physical source
registers then identify that gate. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateRecordTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateRecordProgram
open CircuitSafeGateRecordBranchesRAM
open CircuitSafeGateRecordCodecBridge
open CircuitSafeGateTagTotalRAM
open CircuitSafeTwoWireTotalRAM
open CircuitSafeThreeWireTotalRAM
open CircuitSafeGateTagRAM
open LiteralBitEmitterRAM

/-- Exact decoded field values, without the persistent circuit size
and gate cursor that the record reader frames. -/
def GateFieldRegisters {n : ℕ} :
    PureGate n → Env → Prop
  | .neg u v, τ =>
      τ.vars "gate.kind" = 0 ∧
      τ.vars "gate.u" = u.val ∧
      τ.vars "gate.v" = v.val
  | .nor u v w, τ =>
      τ.vars "gate.kind" = 1 ∧
      τ.vars "gate.u" = u.val ∧
      τ.vars "gate.v" = v.val ∧
      τ.vars "gate.w" = w.val
  | .purify u v w, τ =>
      τ.vars "gate.kind" = 2 ∧
      τ.vars "gate.u" = u.val ∧
      τ.vars "gate.v" = v.val ∧
      τ.vars "gate.w" = w.val

/-- A successful physical record read contains a public gate and
exactly the suffix returned by the public parser. -/
def ParsedGateRecord
    (n : ℕ) (bits : List Bool)
    (τ : Env) : Prop :=
  ∃ gate : PureGate n,
    ∃ tail : List Bool,
      decodePureGatePrefix n bits =
        some (gate, tail) ∧
      GateFieldRegisters gate τ ∧
      τ.inp = bitWords tail

/-- The fixed guarded reader terminates on every Boolean source
suffix. A successful validity flag certifies the exact public
`decodePureGatePrefix` result. -/
theorem readSafeGateRecord_total
    (B n cap : ℕ) (bits : List Bool)
    (hB : 3 < B)
    (hnB : n < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hinputB : bits.length + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeGateRecord
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          (τ.vars "input.valid" = 1 ∧
            ParsedGateRecord n bits τ)) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (3000 * (bits.length + 1) + 3000) := by
  intro σ ⟨hn, hin, hremaining,
    hcap, hvalid, hbounded⟩
  obtain ⟨υ, hrTag, hremainingυ,
    hresultυ, hboundedυ, houtυ⟩ :=
    readSafeGateTag_boolean_total
      B bits σ hB (by omega)
      hin hremaining hvalid
      hbounded
  have hnυ : υ.vars "circuit.n" = n := by
    rw [hrTag.frame_var "circuit.n"
      (by decide)]
    exact hn
  have hcapυ : υ.vars "input.cap" = cap := by
    rw [hrTag.frame_var "input.cap"
      (by decide)]
    exact hcap
  rcases hresultυ with hbadTag | hgoodTag
  · have hcond :
        (Cond.eq (.var "input.valid")
          (.lit 1)).evalB B υ =
            some false := by
      simpa [hbadTag] using
        (evalB_condEq
          (evalB_var (B := B) (σ := υ)
            (x := "input.valid")
            (by simpa only [hbadTag]
              using (show 0 < B by omega)))
          (evalB_lit
            (by omega : 1 < B)))
    have hrSkip : Run B
        safeFieldDispatch υ υ 40 := by
      simpa [safeFieldDispatch] using
        (Run.ite_false hcond
          (Run.skip (B := B) (σ := υ))).mono
            (by norm_num [Cond.size, Expr.size])
    refine ⟨υ, ?_, hnυ, hcapυ,
      hremainingυ, Or.inl hbadTag,
      hboundedυ, houtυ⟩
    simpa [readSafeGateRecord,
      safeFieldDispatch] using
      (hrTag.seq hrSkip).mono
        (by omega)
  · rcases hgoodTag with
      ⟨a, b, rest, hbits,
        htagValid, hkindυ,
        hvalidυ, hinυ⟩
    have hrestB : rest.length + 1 < B := by
      rw [hbits] at hinputB
      simp at hinputB
      omega
    have hremainingRest :
        υ.vars "input.remaining" =
          rest.length := by
      simpa [hinυ, bitWords] using
        hremainingυ
    cases a with
    | false =>
        cases b with
        | false =>
          have hkind0 :
              υ.vars "gate.kind" = 0 := by
            simpa [bitWord] using hkindυ
          obtain ⟨τ, hrFields, hnτ,
            hkindτ, hcapτ,
            hremainingτ, hresultτ,
            hboundedτ, houtτ⟩ :=
            (safeFieldDispatch_zero_total
              B n cap rest (by omega)
              hnB hcapPos hwidth hrestB) υ
              ⟨hnυ, hkind0, hinυ,
               hremainingRest, hcapυ,
               hvalidυ, hboundedυ⟩
          have hrun : Run B
              readSafeGateRecord σ τ
              (3000 * (bits.length + 1) +
                3000) := by
            have hbudget :
                60 + (1000 * (rest.length + 1) + 1280) ≤
                  3000 * (bits.length + 1) +
                    3000 := by
              rw [hbits]
              simp
              omega
            simpa [readSafeGateRecord,
              safeFieldDispatch] using
              (hrTag.seq hrFields).mono
                hbudget
          rcases hresultτ with hbadFields | hgoodFields
          · exact ⟨τ, hrun, hnτ,
              hcapτ, hremainingτ,
              Or.inl hbadFields,
              hboundedτ, houtτ.trans houtυ⟩
          · rcases hgoodFields with
              ⟨u, v, tail, hparse,
                  hvalidτ, huτ, hvτ, hinτ⟩
            have hdecoded :
                decodePureGatePrefix n bits =
                  some (.neg u v, tail) := by
              rw [hbits]
              exact decode_neg_of_two_fields
                n rest tail u v hparse
            have hregs :
                GateFieldRegisters
                  (.neg u v) τ := by
              exact ⟨by simpa [bitWord]
                  using hkindτ,
                huτ, hvτ⟩
            exact ⟨τ, hrun, hnτ,
              hcapτ, hremainingτ,
              Or.inr ⟨hvalidτ,
                ⟨.neg u v, tail,
                  hdecoded, hregs,
                  hinτ⟩⟩,
              hboundedτ, houtτ.trans houtυ⟩
        | true =>
          have hkind1 :
              υ.vars "gate.kind" = 1 := by
            simpa [bitWord] using hkindυ
          obtain ⟨τ, hrFields, hnτ,
            hkindτ, hcapτ,
            hremainingτ, hresultτ,
            hboundedτ, houtτ⟩ :=
            (safeFieldDispatch_nonzero_total
              B n cap 1 rest (by omega)
              hnB hcapPos hwidth
              (by omega) (by decide)
              hrestB) υ
              ⟨hnυ, hkind1, hinυ,
               hremainingRest, hcapυ,
               hvalidυ, hboundedυ⟩
          have hrun : Run B
              readSafeGateRecord σ τ
              (3000 * (bits.length + 1) +
                3000) := by
            have hbudget :
                60 + (2000 * (rest.length + 1) + 2080) ≤
                  3000 * (bits.length + 1) +
                    3000 := by
              rw [hbits]
              simp
              omega
            simpa [readSafeGateRecord,
              safeFieldDispatch] using
              (hrTag.seq hrFields).mono
                hbudget
          rcases hresultτ with hbadFields | hgoodFields
          · exact ⟨τ, hrun, hnτ,
              hcapτ, hremainingτ,
              Or.inl hbadFields,
              hboundedτ, houtτ.trans houtυ⟩
          · rcases hgoodFields with
              ⟨u, v, w, tail, hparse,
                  hvalidτ, huτ, hvτ,
                  hwτ, hinτ⟩
            have hdecoded :
                decodePureGatePrefix n bits =
                  some (.nor u v w, tail) := by
              rw [hbits]
              exact decode_nor_of_three_fields
                n rest tail u v w hparse
            have hregs :
                GateFieldRegisters
                  (.nor u v w) τ := by
              exact ⟨by simpa [bitWord]
                  using hkindτ,
                huτ, hvτ, hwτ⟩
            exact ⟨τ, hrun, hnτ,
              hcapτ, hremainingτ,
              Or.inr ⟨hvalidτ,
                ⟨.nor u v w, tail,
                  hdecoded, hregs,
                  hinτ⟩⟩,
              hboundedτ, houtτ.trans houtυ⟩
    | true =>
        cases b with
        | false =>
          have hkind2 :
              υ.vars "gate.kind" = 2 := by
            simpa [bitWord] using hkindυ
          obtain ⟨τ, hrFields, hnτ,
            hkindτ, hcapτ,
            hremainingτ, hresultτ,
            hboundedτ, houtτ⟩ :=
            (safeFieldDispatch_nonzero_total
              B n cap 2 rest (by omega)
              hnB hcapPos hwidth
              (by omega) (by decide)
              hrestB) υ
              ⟨hnυ, hkind2, hinυ,
               hremainingRest, hcapυ,
               hvalidυ, hboundedυ⟩
          have hrun : Run B
              readSafeGateRecord σ τ
              (3000 * (bits.length + 1) +
                3000) := by
            have hbudget :
                60 + (2000 * (rest.length + 1) + 2080) ≤
                  3000 * (bits.length + 1) +
                    3000 := by
              rw [hbits]
              simp
              omega
            simpa [readSafeGateRecord,
              safeFieldDispatch] using
              (hrTag.seq hrFields).mono
                hbudget
          rcases hresultτ with hbadFields | hgoodFields
          · exact ⟨τ, hrun, hnτ,
              hcapτ, hremainingτ,
              Or.inl hbadFields,
              hboundedτ, houtτ.trans houtυ⟩
          · rcases hgoodFields with
              ⟨u, v, w, tail, hparse,
                  hvalidτ, huτ, hvτ,
                  hwτ, hinτ⟩
            have hdecoded :
                decodePureGatePrefix n bits =
                  some (.purify u v w, tail) := by
              rw [hbits]
              exact decode_purify_of_three_fields
                n rest tail u v w hparse
            have hregs :
                GateFieldRegisters
                  (.purify u v w) τ := by
              exact ⟨by simpa [bitWord]
                  using hkindτ,
                huτ, hvτ, hwτ⟩
            exact ⟨τ, hrun, hnτ,
              hcapτ, hremainingτ,
              Or.inr ⟨hvalidτ,
                ⟨.purify u v w, tail,
                  hdecoded, hregs,
                  hinτ⟩⟩,
              hboundedτ, houtτ.trans houtυ⟩
        | true =>
            norm_num [bitWord] at htagValid

/-- Add persistent circuit dimensions and the gate cursor to the exact
field registers returned by the total reader. -/
theorem gateFieldRegisters_to_writerRegisters
    {n m : ℕ} (g : Fin m)
    (gate : PureGate n) (τ : Env)
    (hn : τ.vars "circuit.n" = n)
    (hsize : τ.vars "graph.size" =
      n + m * 4)
    (hg : τ.vars "gate.g" = g.val)
    (hfields : GateFieldRegisters gate τ) :
    CircuitGateScheduleRAM.GateRegisters
      g gate τ := by
  cases gate with
  | neg u v =>
      rcases hfields with
        ⟨hkind, hu, hv⟩
      exact ⟨hn, hsize, hg,
        hkind, hu, hv⟩
  | nor u v w =>
      rcases hfields with
        ⟨hkind, hu, hv, hw⟩
      exact ⟨hn, hsize, hg,
        hkind, hu, hv, hw⟩
  | purify u v w =>
      rcases hfields with
        ⟨hkind, hu, hv, hw⟩
      exact ⟨hn, hsize, hg,
        hkind, hu, hv, hw⟩

/-- A successful record also satisfies the shared exact writer
register invariant after framing the graph size and gate cursor. -/
theorem readSafeGateRecord_total_with_frame
    {n m : ℕ} (g : Fin m)
    (B cap : ℕ) (bits : List Bool)
    (hB : 3 < B)
    (hnB : n < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hinputB : bits.length + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "gate.g" = g.val ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeGateRecord
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "graph.size" = n + m * 4 ∧
        τ.vars "gate.g" = g.val ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ gate tail,
            decodePureGatePrefix n bits =
              some (gate, tail) ∧
            τ.vars "input.valid" = 1 ∧
            CircuitGateScheduleRAM.GateRegisters
              g gate τ ∧
            τ.inp = bitWords tail) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (3000 * (bits.length + 1) + 3000) := by
  intro σ ⟨hn, hsize, hg,
    hin, hremaining, hcap,
    hvalid, hbounded⟩
  obtain ⟨τ, hr, hnτ, hcapτ,
    hremainingτ, hresultτ,
    hboundedτ, houtτ⟩ :=
    (readSafeGateRecord_total B n cap
      bits hB hnB hcapPos
      hwidth hinputB) σ
      ⟨hn, hin, hremaining,
       hcap, hvalid, hbounded⟩
  have hsizeτ :
      τ.vars "graph.size" =
        n + m * 4 := by
    rw [hr.frame_var "graph.size"
      (by decide)]
    exact hsize
  have hgτ :
      τ.vars "gate.g" = g.val := by
    rw [hr.frame_var "gate.g"
      (by decide)]
    exact hg
  rcases hresultτ with hbad | hgood
  · exact ⟨τ, hr, hnτ,
      hsizeτ, hgτ, hcapτ,
      hremainingτ, Or.inl hbad,
      hboundedτ, houtτ⟩
  · rcases hgood with
      ⟨hvalidτ, gate, tail,
        hdecode, hfields, hinτ⟩
    exact ⟨τ, hr, hnτ,
      hsizeτ, hgτ, hcapτ,
      hremainingτ,
      Or.inr ⟨gate, tail,
        hdecode, hvalidτ,
        gateFieldRegisters_to_writerRegisters
          g gate τ hnτ hsizeτ hgτ
          hfields,
        hinτ⟩,
      hboundedτ, houtτ⟩

end CircuitSafeGateRecordTotalRAM
end FairDivision.FE.Hardness
