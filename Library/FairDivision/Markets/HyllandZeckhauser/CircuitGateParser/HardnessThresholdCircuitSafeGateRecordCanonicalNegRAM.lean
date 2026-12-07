import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeThreeWireCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordProgram
import Mathlib.Tactic

/-!
# Canonical guarded NEG gate record

The two-bit `00` tag selects the bounded two-wire reader. Its output
registers satisfy the shared gadget writer invariant, with the next
source record untouched. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateRecordCanonicalNegRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateTagRAM
open CircuitSafeGateRecordProgram
open CircuitSafeTwoWireCanonicalRAM
open CircuitCappedBinaryLoopRAM
open CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- The fixed guarded parser decodes a genuine NEG record exactly. -/
theorem readSafeGateRecord_neg
    {n m B cap : ℕ} (g : Fin m)
    (u v : Fin n) (tail : List ℕ)
    (hB : 3 < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hBu : 2 ^ (Nat.size u.val + 1) < B)
    (hBv : 2 ^ (Nat.size v.val + 1) < B)
    (hfitU : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat u.val))
    (hfitV : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat v.val))
    (hinputB :
      (bitWords (pureGateBits (.neg u v)) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "gate.g" = g.val ∧
        σ.inp =
          bitWords (pureGateBits (.neg u v)) ++
            tail ∧
        σ.vars "input.remaining" =
          (bitWords (pureGateBits (.neg u v)) ++
            tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeGateRecord
      (fun σ τ =>
        GateRegisters g (.neg u v) τ ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (60 + canonicalWireCost u.val +
        canonicalWireCost v.val + 140) := by
  intro σ ⟨hn, hsize, hg,
    hin, hremaining, hcap,
    hvalid, hbounded⟩
  let fields :=
    bitWords (pureWireIndexBits u) ++
      bitWords (pureWireIndexBits v) ++ tail
  have htagInput :
      σ.inp = 0 :: 0 :: fields := by
    simpa [fields, pureGateBits,
      bitWords, bitWord,
      List.map_append,
      List.append_assoc] using hin
  have htagRemaining :
      σ.vars "input.remaining" =
        (0 :: 0 :: fields).length := by
    rw [hremaining]
    simpa [fields, pureGateBits,
      bitWords, bitWord,
      List.map_append,
      List.append_assoc]
  have htagBound :
      (0 :: 0 :: fields).length < B := by
    simpa [fields, pureGateBits,
      bitWords, bitWord,
      List.map_append,
      List.append_assoc] using hinputB
  obtain ⟨υ, hrTag, hkindυ,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    readSafeGateTag_complete B false false
      fields σ hB htagBound
      (by simpa [bitWord] using
        htagInput)
      (by simpa [bitWord] using
        htagRemaining)
      hvalid hbounded
  have hkind0 : υ.vars "gate.kind" = 0 := by
    simpa [bitWord] using hkindυ
  have hvalid1 : υ.vars "input.valid" = 1 := by
    simpa [bitWord] using hvalidυ
  have hnυ : υ.vars "circuit.n" = n := by
    rw [hrTag.frame_var "circuit.n"
      (by decide)]
    exact hn
  have hsizeυ : υ.vars "graph.size" =
      n + m * 4 := by
    rw [hrTag.frame_var "graph.size"
      (by decide)]
    exact hsize
  have hgυ : υ.vars "gate.g" = g.val := by
    rw [hrTag.frame_var "gate.g"
      (by decide)]
    exact hg
  have hcapυ : υ.vars "input.cap" = cap := by
    rw [hrTag.frame_var "input.cap"
      (by decide)]
    exact hcap
  have hfieldsBound : fields.length < B := by
    simp only [List.length_cons] at htagBound
    omega
  obtain ⟨τ, hrFields, hnτ,
    huτ, hvτ, hcapτ, hvalidτ,
    hinτ, hremainingτ, hboundedτ,
    houtτ⟩ :=
    (readSafeTwoWireFields_canonical
      u v tail hBu hBv hnB
      hcapB hfitU hfitV
      (by simpa [fields] using
        hfieldsBound)) υ
      ⟨hnυ,
       by simpa [fields] using hinυ,
       by simpa [fields] using
         hremainingυ,
       hcapυ, hvalid1, hboundedυ⟩
  have hkindτ : τ.vars "gate.kind" = 0 := by
    rw [hrFields.frame_var "gate.kind"
      (by decide)]
    exact hkind0
  have hsizeτ : τ.vars "graph.size" =
      n + m * 4 := by
    rw [hrFields.frame_var "graph.size"
      (by decide)]
    exact hsizeυ
  have hgτ : τ.vars "gate.g" = g.val := by
    rw [hrFields.frame_var "gate.g"
      (by decide)]
    exact hgυ
  have hvalidCond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ = some true := by
    simpa [hvalid1] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalid1]
            using (show 1 < B by omega)))
        (evalB_lit
          (by omega : 1 < B)))
  have hkindCond :
      (Cond.eq (.var "gate.kind")
        (.lit 0)).evalB B υ = some true := by
    simpa [hkind0] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "gate.kind")
          (by simpa only [hkind0]
            using (show 0 < B by omega)))
        (evalB_lit
          (by omega : 0 < B)))
  have hrKindBranch : Run B
      (.ite (.eq (.var "gate.kind")
          (.lit 0))
        readSafeTwoWireFields
        readSafeThreeWireFields)
      υ τ
      (canonicalWireCost u.val +
        canonicalWireCost v.val + 120) :=
    (Run.ite_true
      (d := readSafeThreeWireFields)
      hkindCond hrFields).mono
        (by dsimp [canonicalWireCost]; omega)
  have hrValidBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.ite (.eq (.var "gate.kind")
            (.lit 0))
          readSafeTwoWireFields
          readSafeThreeWireFields)
        .skip) υ τ
      (canonicalWireCost u.val +
        canonicalWireCost v.val + 140) :=
    (Run.ite_true (d := (.skip : Com))
      hvalidCond hrKindBranch).mono
        (by dsimp [canonicalWireCost]; omega)
  refine ⟨τ, ?_, ?_, hcapτ,
    hvalidτ, hinτ, hremainingτ,
    hboundedτ, ?_⟩
  · simpa [readSafeGateRecord,
      Nat.add_assoc] using
        hrTag.seq hrValidBranch
  · exact ⟨hnτ, hsizeτ, hgτ,
      hkindτ, huτ, hvτ⟩
  · rw [houtτ, houtυ]

end CircuitSafeGateRecordCanonicalNegRAM
end FairDivision.FE.Hardness
