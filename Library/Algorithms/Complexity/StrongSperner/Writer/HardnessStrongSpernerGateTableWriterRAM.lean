import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTableLists
import Mathlib.Tactic

/-!
# Uniform restricted Pure-Circuit gate-table writer

The six descriptor arrays carry the gate table. One fixed RAM loop loads
and serializes every row in index order. This module proves the exact
public bitstream and a cost linear in the gate count times the address
bit length. It does not yet construct the descriptor arrays from an
encoded StrongSperner source.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGateTableWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerGateWordWriterRAM
open StrongSpernerGateDescriptorRAM
open CircuitGateTableLists

/-- The serialized prefix of the typed gate table. -/
def gatePrefixWords {n G : ℕ}
    (C : PureCircuit n G) (i : ℕ) : List ℕ :=
  ((gateRecordWords C).take i).flatten

/-- A writer state whose first `i` records have been emitted. -/
def GateTableInvariant {n G : ℕ}
    (C : PureCircuit n G) (O : List ℕ) (σ : Env) : Prop :=
  GateDescriptorArrays C σ ∧
  σ.vars "source.gate.i" ≤ G ∧
  σ.vars "source.gate.count" = G ∧
  σ.out = O ++ gatePrefixWords C (σ.vars "source.gate.i")

/-- One uniform gate-table step: six reads, one fixed record writer,
and one cursor increment. -/
def emitGateStep : Com :=
  .seq loadGateDescriptor
    (.seq emitPreparedGate
      (.assign "source.gate.i"
        (.add (.var "source.gate.i") (.lit 1))))

/-- The step emits precisely one indexed public gate record. -/
theorem emitGateStep_spec
    {n G B : ℕ} (C : PureCircuit n G)
    (O : List ℕ) (hB : 3 < B)
    (hnB : n < B) (hGB : G < B) :
    Spec B
      (fun σ => GateTableInvariant C O σ ∧
        σ.vars "source.gate.i" < G)
      emitGateStep
      (fun σ τ =>
        GateTableInvariant C O τ ∧
        τ.vars "source.gate.i" =
          σ.vars "source.gate.i" + 1)
      (22 + gateWriterBudget n) := by
  intro σ ⟨⟨harr, hle, hcount, hout⟩, hlt⟩
  let i := σ.vars "source.gate.i"
  let j : Fin G := ⟨i, hlt⟩
  obtain ⟨υ, hrLoad, hready, harrυ, hiυ, hinυ, houtυ⟩ :=
    (loadGateDescriptor_spec C j hB hnB hGB) σ
      ⟨harr, rfl⟩
  obtain ⟨θ, hrGate, houtGate⟩ :=
    (emitPreparedGate_spec (C.gate j) hB hnB) υ hready
  have harrθ : GateDescriptorArrays C θ := by
    have heq : θ.arrs = υ.arrs :=
      hrGate.frame_arrs_eqOn (by decide)
    simpa [GateDescriptorArrays, heq] using harrυ
  have hiθ : θ.vars "source.gate.i" = i := by
    rw [hrGate.frame_var "source.gate.i" (by decide)]
    exact hiυ
  have hcountθ : θ.vars "source.gate.count" = G := by
    rw [hrGate.frame_var "source.gate.count" (by decide),
      hrLoad.frame_var "source.gate.count" (by decide)]
    exact hcount
  have hiB : i < B := hlt.trans hGB
  have hi1B : i + 1 < B := by omega
  have eidx : (Expr.var "source.gate.i").evalB B θ = some i := by
    simpa [hiθ] using
      (evalB_var (B := B) (σ := θ) (x := "source.gate.i")
        (by simpa [hiθ] using hiB))
  have eone : (Expr.lit 1).evalB B θ = some 1 :=
    evalB_lit (by omega)
  have enext :
      (Expr.add (.var "source.gate.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eidx eone hi1B)
  let τ := θ.setVar "source.gate.i" (i + 1)
  have hrInc : Run B
      (.assign "source.gate.i"
        (.add (.var "source.gate.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign enext
  have hiList : i < (gateRecordWords C).length := by
    rw [gateRecordWords_length]
    exact hlt
  have hrecord :
      (gateRecordWords C)[i]'hiList =
        bitWords (pureGateBits (C.gate j)) := by
    exact (gateRecords_at C j).1
  have houtτ : τ.out =
      O ++ gatePrefixWords C (i + 1) := by
    change θ.out = _
    rw [houtGate, houtυ, hout]
    unfold gatePrefixWords
    rw [List.take_succ_eq_append_getElem hiList, List.flatten_append, hrecord]
    simp [List.append_assoc, i]
  refine ⟨τ, ?_, ?_, ?_⟩
  · have hclock : 18 + (gateWriterBudget n + 4) = 22 + gateWriterBudget n := by omega
    simpa only [emitGateStep, hclock] using hrLoad.seq (hrGate.seq hrInc)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [GateDescriptorArrays, τ] using harrθ
    · simp [τ]
      omega
    · simpa [τ] using hcountθ
    · simpa [τ] using houtτ
  · simp [τ, i]

/-- The gate table traversal is one fixed IMP+ command. -/
def emitGateTable : Com :=
  .seq (.assign "source.gate.i" (.lit 0))
    (.while
      (.lt (.var "source.gate.i")
        (.var "source.gate.count"))
      emitGateStep)

/-- Exact record order and a uniform linear-times-bit-width RAM bound. -/
theorem emitGateTable_spec
    {n G B : ℕ} (C : PureCircuit n G)
    (hB : 3 < B) (hnB : n < B) (hGB : G < B) :
    Spec B
      (fun σ => GateDescriptorArrays C σ ∧
        σ.vars "source.gate.count" = G)
      emitGateTable
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (pureGateTableBits n G C.gate) ∧
        GateDescriptorArrays C τ ∧
        τ.vars "source.gate.count" = G)
      ((26 + gateWriterBudget n) * G + 6) := by
  intro σ ⟨harr, hcount⟩
  let I := GateTableInvariant C σ.out
  have hstep := emitGateStep_spec C σ.out hB hnB hGB
  have hle : ∀ ρ, I ρ → ρ.vars "source.gate.i" ≤ G :=
    fun _ h => h.2.1
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "source.gate.count" = G :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero
    "source.gate.i" "source.gate.count"
    I G (22 + gateWriterBudget n)
    hGB hle hlimit hstep
  have hpre : I (σ.setVar "source.gate.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [GateDescriptorArrays] using harr
    · simp
    · simpa using hcount
    · simp [gatePrefixWords]
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  have hout : τ.out = σ.out ++
      bitWords (pureGateTableBits n G C.gate) := by
    have hpreOut := hIτ.2.2.2
    rw [hidxτ] at hpreOut
    have htaken : (gateRecordWords C).take G = gateRecordWords C :=
      List.take_of_length_le (by simp [gateRecordWords_length])
    simpa only [gatePrefixWords, htaken, bitWords_pureGateTableBits_eq_records]
      using hpreOut
  refine ⟨τ, ?_, hout, hIτ.1, hIτ.2.2.1⟩
  have hclock : 22 + gateWriterBudget n + 4 = 26 + gateWriterBudget n := by omega
  simpa only [emitGateTable, hclock] using hr

end StrongSpernerGateTableWriterRAM
end FairDivision.FE.Hardness
