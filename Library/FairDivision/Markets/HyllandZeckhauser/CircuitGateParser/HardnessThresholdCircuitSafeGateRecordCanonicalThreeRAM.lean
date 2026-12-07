import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordCanonicalNegRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeThreeWireCanonicalRAM
import Mathlib.Tactic

/-!
# Canonical guarded three-wire gate records

The same fixed parser handles NOR's `01` tag and PURIFY's `10` tag.
Both use three bounded wire fields; the tag selects the same physical
field reader. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateRecordCanonicalThreeRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateTagRAM
open CircuitSafeGateRecordProgram
open CircuitSafeTwoWireCanonicalRAM
open CircuitSafeThreeWireCanonicalRAM
open CircuitCappedBinaryLoopRAM
open CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- One common physical proof for the two nonzero public gate tags. -/
theorem readSafeGateRecord_three
    {n B cap : ℕ} (a b : Bool)
    (u v w : Fin n) (tail : List ℕ)
    (hB : 3 < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hBu : 2 ^ (Nat.size u.val + 1) < B)
    (hBv : 2 ^ (Nat.size v.val + 1) < B)
    (hBw : 2 ^ (Nat.size w.val + 1) < B)
    (hfitU : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat u.val))
    (hfitV : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat v.val))
    (hfitW : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat w.val))
    (htag : 0 < 2 * bitWord a + bitWord b ∧
      2 * bitWord a + bitWord b < 3)
    (hinputB :
      (bitWord a :: bitWord b ::
        bitWords (pureWireIndexBits u) ++
          bitWords (pureWireIndexBits v) ++
            bitWords (pureWireIndexBits w) ++
              tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.inp = bitWord a :: bitWord b ::
          bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++
                tail ∧
        σ.vars "input.remaining" =
          (bitWord a :: bitWord b ::
            bitWords (pureWireIndexBits u) ++
              bitWords (pureWireIndexBits v) ++
                bitWords (pureWireIndexBits w) ++
                  tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeGateRecord
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.kind" =
          2 * bitWord a + bitWord b ∧
        τ.vars "gate.u" = u.val ∧
        τ.vars "gate.v" = v.val ∧
        τ.vars "gate.w" = w.val ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (60 + canonicalWireCost u.val +
        canonicalWireCost v.val +
        canonicalWireCost w.val + 340) := by
  intro σ ⟨hn, hin, hremaining,
    hcap, hvalid, hbounded⟩
  let fields :=
    bitWords (pureWireIndexBits u) ++
      bitWords (pureWireIndexBits v) ++
        bitWords (pureWireIndexBits w) ++ tail
  have htagInput :
      σ.inp = bitWord a ::
        bitWord b :: fields := by
    simpa [fields, List.append_assoc]
      using hin
  have htagRemaining :
      σ.vars "input.remaining" =
        (bitWord a ::
          bitWord b :: fields).length := by
    simpa [fields, List.append_assoc]
      using hremaining
  have htagBound :
      (bitWord a ::
        bitWord b :: fields).length < B := by
    simpa [fields, List.append_assoc]
      using hinputB
  obtain ⟨υ, hrTag, hkindυ,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    readSafeGateTag_complete B a b
      fields σ hB htagBound
      htagInput htagRemaining
      hvalid hbounded
  have hvalid1 :
      υ.vars "input.valid" = 1 := by
    simpa [htag.2] using hvalidυ
  have hnυ : υ.vars "circuit.n" = n := by
    rw [hrTag.frame_var "circuit.n"
      (by decide)]
    exact hn
  have hcapυ : υ.vars "input.cap" = cap := by
    rw [hrTag.frame_var "input.cap"
      (by decide)]
    exact hcap
  have hfieldsBound : fields.length < B := by
    simp only [List.length_cons] at htagBound
    omega
  obtain ⟨τ, hrFields, hnτ,
    huτ, hvτ, hwτ,
    hcapτ, hvalidτ, hinτ,
    hremainingτ, hboundedτ,
    houtτ⟩ :=
    (readSafeThreeWireFields_canonical
      u v w tail hBu hBv hBw
      hnB hcapB hfitU hfitV
      hfitW
      (by simpa [fields] using
        hfieldsBound)) υ
      ⟨hnυ,
       by simpa [fields] using hinυ,
       by simpa [fields] using
         hremainingυ,
       hcapυ, hvalid1, hboundedυ⟩
  have hkindτ :
      τ.vars "gate.kind" =
        2 * bitWord a + bitWord b := by
    rw [hrFields.frame_var "gate.kind"
      (by decide)]
    exact hkindυ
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
        (.lit 0)).evalB B υ = some false := by
    have hkindPositive :
        υ.vars "gate.kind" ≠ 0 := by
      rw [hkindυ]
      omega
    have hkindB :
        υ.vars "gate.kind" < B := by
      rw [hkindυ]
      omega
    simpa [hkindPositive] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "gate.kind") hkindB)
        (evalB_lit
          (by omega : 0 < B)))
  have hrKindBranch : Run B
      (.ite (.eq (.var "gate.kind")
          (.lit 0))
        readSafeTwoWireFields
        readSafeThreeWireFields)
      υ τ
      (canonicalWireCost u.val +
        canonicalWireCost v.val +
        canonicalWireCost w.val + 300) :=
    (Run.ite_false
      (c := readSafeTwoWireFields)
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
        canonicalWireCost v.val +
        canonicalWireCost w.val + 340) :=
    (Run.ite_true (d := (.skip : Com))
      hvalidCond hrKindBranch).mono
        (by dsimp [canonicalWireCost]; omega)
  refine ⟨τ, ?_, hnτ, hkindτ,
    huτ, hvτ, hwτ,
    hcapτ, hvalidτ, hinτ,
    hremainingτ, hboundedτ, ?_⟩
  · simpa [readSafeGateRecord,
      Nat.add_assoc] using
        hrTag.seq hrValidBranch
  · rw [houtτ, houtυ]

/-- The guarded parser leaves the exact writer registers for a genuine
NOR gate record. -/
theorem readSafeGateRecord_nor
    {n m B cap : ℕ} (g : Fin m)
    (u v w : Fin n) (tail : List ℕ)
    (hB : 3 < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hBu : 2 ^ (Nat.size u.val + 1) < B)
    (hBv : 2 ^ (Nat.size v.val + 1) < B)
    (hBw : 2 ^ (Nat.size w.val + 1) < B)
    (hfitU : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat u.val))
    (hfitV : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat v.val))
    (hfitW : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat w.val))
    (hinputB :
      (bitWords (pureGateBits (.nor u v w)) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "gate.g" = g.val ∧
        σ.inp =
          bitWords (pureGateBits (.nor u v w)) ++
            tail ∧
        σ.vars "input.remaining" =
          (bitWords (pureGateBits (.nor u v w)) ++
            tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeGateRecord
      (fun σ τ =>
        GateRegisters g (.nor u v w) τ ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (60 + canonicalWireCost u.val +
        canonicalWireCost v.val +
        canonicalWireCost w.val + 340) := by
  intro σ ⟨hn, hsize, hg,
    hin, hremaining, hcap,
    hvalid, hbounded⟩
  have hrawInput :
      σ.inp = bitWord false ::
        bitWord true ::
          bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++
                tail := by
    simpa [pureGateBits, bitWords,
      List.map_append,
      List.append_assoc] using hin
  have hrawRemaining :
      σ.vars "input.remaining" =
        (bitWord false :: bitWord true ::
          bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++
                tail).length := by
    simpa [pureGateBits, bitWords,
      List.map_append,
      List.append_assoc] using hremaining
  have hrawBound :
      (bitWord false :: bitWord true ::
        bitWords (pureWireIndexBits u) ++
          bitWords (pureWireIndexBits v) ++
            bitWords (pureWireIndexBits w) ++
              tail).length < B := by
    simpa [pureGateBits, bitWords,
      List.map_append,
      List.append_assoc] using hinputB
  obtain ⟨τ, hr, hnτ, hkindτ,
    huτ, hvτ, hwτ, hcapτ,
    hvalidτ, hinτ, hremainingτ,
    hboundedτ, houtτ⟩ :=
    (readSafeGateRecord_three false true
      u v w tail hB hnB hcapB
      hBu hBv hBw hfitU hfitV
      hfitW (by decide) hrawBound)
      σ ⟨hn, hrawInput,
        hrawRemaining, hcap,
        hvalid, hbounded⟩
  have hsizeτ :
      τ.vars "graph.size" = n + m * 4 := by
    rw [hr.frame_var "graph.size"
      (by decide)]
    exact hsize
  have hgτ : τ.vars "gate.g" = g.val := by
    rw [hr.frame_var "gate.g"
      (by decide)]
    exact hg
  refine ⟨τ, hr, ?_, hcapτ,
    hvalidτ, hinτ, hremainingτ,
    hboundedτ, houtτ⟩
  exact ⟨hnτ, hsizeτ, hgτ,
    by simpa [bitWord] using hkindτ,
    huτ, hvτ, hwτ⟩


/-- The guarded parser leaves the exact writer registers for a genuine
PURIFY gate record. -/
theorem readSafeGateRecord_purify
    {n m B cap : ℕ} (g : Fin m)
    (u v w : Fin n) (tail : List ℕ)
    (hB : 3 < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hBu : 2 ^ (Nat.size u.val + 1) < B)
    (hBv : 2 ^ (Nat.size v.val + 1) < B)
    (hBw : 2 ^ (Nat.size w.val + 1) < B)
    (hfitU : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat u.val))
    (hfitV : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat v.val))
    (hfitW : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat w.val))
    (hinputB :
      (bitWords (pureGateBits (.purify u v w)) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "gate.g" = g.val ∧
        σ.inp =
          bitWords (pureGateBits (.purify u v w)) ++
            tail ∧
        σ.vars "input.remaining" =
          (bitWords (pureGateBits (.purify u v w)) ++
            tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeGateRecord
      (fun σ τ =>
        GateRegisters g (.purify u v w) τ ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (60 + canonicalWireCost u.val +
        canonicalWireCost v.val +
        canonicalWireCost w.val + 340) := by
  intro σ ⟨hn, hsize, hg,
    hin, hremaining, hcap,
    hvalid, hbounded⟩
  have hrawInput :
      σ.inp = bitWord true ::
        bitWord false ::
          bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++
                tail := by
    simpa [pureGateBits, bitWords,
      List.map_append,
      List.append_assoc] using hin
  have hrawRemaining :
      σ.vars "input.remaining" =
        (bitWord true :: bitWord false ::
          bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++
                tail).length := by
    simpa [pureGateBits, bitWords,
      List.map_append,
      List.append_assoc] using hremaining
  have hrawBound :
      (bitWord true :: bitWord false ::
        bitWords (pureWireIndexBits u) ++
          bitWords (pureWireIndexBits v) ++
            bitWords (pureWireIndexBits w) ++
              tail).length < B := by
    simpa [pureGateBits, bitWords,
      List.map_append,
      List.append_assoc] using hinputB
  obtain ⟨τ, hr, hnτ, hkindτ,
    huτ, hvτ, hwτ, hcapτ,
    hvalidτ, hinτ, hremainingτ,
    hboundedτ, houtτ⟩ :=
    (readSafeGateRecord_three true false
      u v w tail hB hnB hcapB
      hBu hBv hBw hfitU hfitV
      hfitW (by decide) hrawBound)
      σ ⟨hn, hrawInput,
        hrawRemaining, hcap,
        hvalid, hbounded⟩
  have hsizeτ :
      τ.vars "graph.size" = n + m * 4 := by
    rw [hr.frame_var "graph.size"
      (by decide)]
    exact hsize
  have hgτ : τ.vars "gate.g" = g.val := by
    rw [hr.frame_var "gate.g"
      (by decide)]
    exact hg
  refine ⟨τ, hr, ?_, hcapτ,
    hvalidτ, hinτ, hremainingτ,
    hboundedτ, houtτ⟩
  exact ⟨hnτ, hsizeτ, hgτ,
    by simpa [bitWord] using hkindτ,
    huτ, hvτ, hwτ⟩

end CircuitSafeGateRecordCanonicalThreeRAM
end FairDivision.FE.Hardness
