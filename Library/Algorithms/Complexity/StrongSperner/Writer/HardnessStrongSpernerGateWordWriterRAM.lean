import Algorithms.Complexity.WordPrograms.HardnessNatHeaderWriterRAM
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import Mathlib.Tactic

/-!
# Fixed RAM writer for a prepared restricted Pure-Circuit gate

The output circuit has two literal gate-kind bits followed by two or three
framed wire addresses.  This file gives one fixed IMP+ program for that
format.  The registers are prepared by the gate-table producer; no gate is
embedded as a parameter of the program.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGateWordWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM NatHeaderWriterRAM

/-- Load one already prepared address and emit its self-delimiting field. -/
def emitWireField (address : String) : Com :=
  .seq (.assign "hdr.v" (.var address)) emitNatHeader

theorem emitWireField_spec
    (address : String) (B k : ℕ)
    (hB : 2 < B) (hkB : k < B) :
    Spec B (fun σ => σ.vars address = k)
      (emitWireField address)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.lengthPrefixedNatBits k))
      (40 * k.size + 24) := by
  intro σ haddress
  have hread : (Expr.var address).evalB B σ = some k := by
    simpa [haddress] using
      (evalB_var (B := B) (σ := σ) (x := address)
        (by simpa [haddress] using hkB))
  let υ := σ.setVar "hdr.v" k
  have hrLoad : Run B (.assign "hdr.v" (.var address)) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign hread
  obtain ⟨τ, hrWrite, hout⟩ :=
    emitNatHeader_spec B k hB hkB υ (by simp [υ])
  refine ⟨τ, ?_, ?_⟩
  · simpa only [emitWireField] using
      (hrLoad.seq hrWrite).mono (K' := 40 * k.size + 24) (by omega)
  · simpa [υ] using hout

/-- The two tag bits are read from registers, so the command is independent
of the gate table and of the source circuit. -/
def emitGateTag : Com :=
  .seq (.write (.var "gate.bit0"))
    (.write (.var "gate.bit1"))

theorem emitGateTag_spec (B : ℕ)
    (hB : 1 < B) (b₀ b₁ : Bool) :
    Spec B
      (fun σ =>
        σ.vars "gate.bit0" = bitWord b₀ ∧
        σ.vars "gate.bit1" = bitWord b₁)
      emitGateTag
      (fun σ τ => τ.out = σ.out ++ bitWords [b₀, b₁])
      4 := by
  intro σ ⟨hb₀, hb₁⟩
  have h0B : bitWord b₀ < B := by
    cases b₀ <;> simp [bitWord] <;> omega
  have h1B : bitWord b₁ < B := by
    cases b₁ <;> simp [bitWord] <;> omega
  have e₀ : (Expr.var "gate.bit0").evalB B σ = some (bitWord b₀) := by
    simpa [hb₀] using
      (evalB_var (B := B) (σ := σ) (x := "gate.bit0")
        (by simpa [hb₀] using h0B))
  let υ : Env := {σ with out := σ.out ++ [bitWord b₀]}
  have r₀ : Run B (.write (.var "gate.bit0")) σ υ 2 := by
    simpa [υ, Expr.size] using Run.write e₀
  have e₁ : (Expr.var "gate.bit1").evalB B υ = some (bitWord b₁) := by
    have hυB : υ.vars "gate.bit1" < B := by
      simpa [υ, hb₁] using h1B
    simpa [υ, hb₁] using
      (evalB_var (B := B) (σ := υ) (x := "gate.bit1") hυB)
  let τ : Env := {υ with out := υ.out ++ [bitWord b₁]}
  have r₁ : Run B (.write (.var "gate.bit1")) υ τ 2 := by
    simpa [τ, Expr.size] using Run.write e₁
  refine ⟨τ, by simpa [emitGateTag] using r₀.seq r₁, ?_⟩
  simp [τ, υ, bitWords, List.append_assoc]

/-- A fixed writer for one prepared gate record.  `gate.arity=2` means NEG;
`gate.arity=3` means NOR or PURIFY. -/
def emitPreparedGate : Com :=
  .seq emitGateTag
    (.seq (emitWireField "gate.u")
      (.seq (emitWireField "gate.v")
        (.ite (.eq (.var "gate.arity") (.lit 3))
          (emitWireField "gate.w") .skip)))

/-- The exact register interface supplied by the gate-table producer. -/
def PreparedGate {n : ℕ} : PureGate n → Env → Prop
  | .neg u v, σ =>
      σ.vars "gate.bit0" = 0 ∧
      σ.vars "gate.bit1" = 0 ∧
      σ.vars "gate.arity" = 2 ∧
      σ.vars "gate.u" = u.val ∧
      σ.vars "gate.v" = v.val
  | .nor u v w, σ =>
      σ.vars "gate.bit0" = 0 ∧
      σ.vars "gate.bit1" = 1 ∧
      σ.vars "gate.arity" = 3 ∧
      σ.vars "gate.u" = u.val ∧
      σ.vars "gate.v" = v.val ∧
      σ.vars "gate.w" = w.val
  | .purify u v w, σ =>
      σ.vars "gate.bit0" = 1 ∧
      σ.vars "gate.bit1" = 0 ∧
      σ.vars "gate.arity" = 3 ∧
      σ.vars "gate.u" = u.val ∧
      σ.vars "gate.v" = v.val ∧
      σ.vars "gate.w" = w.val

/-- A deliberately simple uniform upper bound, including the unused third
field on a NEG record. -/
def gateWriterBudget (n : ℕ) : ℕ :=
  160 * Nat.size n + 100

end StrongSpernerGateWordWriterRAM
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness
namespace StrongSpernerGateWordWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM NatHeaderWriterRAM

/-- The two-address branch of the uniform writer.  This is a separate
physical leaf because NEG has no third address field. -/
theorem emitPreparedNeg_spec
    {n B : ℕ} (u v : Fin n)
    (hB : 3 < B) (hnB : n < B) :
    Spec B (PreparedGate (.neg u v)) emitPreparedGate
      (fun σ τ =>
        τ.out = σ.out ++ bitWords (pureGateBits (.neg u v)))
      (gateWriterBudget n) := by
  intro σ ⟨hb₀, hb₁, harity, hu, hv⟩
  obtain ⟨υ, hrTag, houtTag⟩ :=
    emitGateTag_spec B (by omega) false false σ
      (by simpa [bitWord] using And.intro hb₀ hb₁)
  have huυ : υ.vars "gate.u" = u.val := by
    rw [hrTag.frame_var "gate.u" (by decide)]
    exact hu
  have hvυ : υ.vars "gate.v" = v.val := by
    rw [hrTag.frame_var "gate.v" (by decide)]
    exact hv
  obtain ⟨θ, hrU, houtU⟩ :=
    emitWireField_spec "gate.u" B u.val
      (by omega) (u.isLt.trans hnB) υ huυ
  have hvθ : θ.vars "gate.v" = v.val := by
    rw [hrU.frame_var "gate.v" (by decide)]
    exact hvυ
  obtain ⟨κ, hrV, houtV⟩ :=
    emitWireField_spec "gate.v" B v.val
      (by omega) (v.isLt.trans hnB) θ hvθ
  have hκarity : κ.vars "gate.arity" = 2 := by
    rw [hrV.frame_var "gate.arity" (by decide),
      hrU.frame_var "gate.arity" (by decide),
      hrTag.frame_var "gate.arity" (by decide)]
    exact harity
  have hcond :
      (Cond.eq (.var "gate.arity") (.lit 3)).evalB B κ =
        some false := by
    simpa [hκarity] using
      (evalB_condEq
        (evalB_var (by omega : κ.vars "gate.arity" < B))
        (evalB_lit (by omega : 3 < B)))
  have hrSkip : Run B Com.skip κ κ 1 := Run.skip
  have hrBranch : Run B
      (.ite (.eq (.var "gate.arity") (.lit 3))
        (emitWireField "gate.w") .skip)
      κ κ 5 := by
    simpa [Cond.size, Expr.size] using
      Run.ite_false hcond hrSkip
  have hrAll : Run B emitPreparedGate σ κ
      (4 + (40 * u.val.size + 24) +
        (40 * v.val.size + 24) + 5) := by
    simpa [emitPreparedGate, Nat.add_assoc] using
      hrTag.seq (hrU.seq (hrV.seq hrBranch))
  have huSize := Nat.size_le_size (Nat.le_of_lt u.isLt)
  have hvSize := Nat.size_le_size (Nat.le_of_lt v.isLt)
  refine ⟨κ, hrAll.mono (by
    unfold gateWriterBudget
    omega), ?_⟩
  change κ.out = σ.out ++ bitWords (pureGateBits (.neg u v))
  rw [houtV, houtU, houtTag]
  simp [pureGateBits, pureWireIndexBits, bitWords,
    List.map_append, List.append_assoc, bitWord]

/-- The three-address branch, parameterized by the two tag bits. -/
theorem emitPreparedThree_spec
    {n B : ℕ} (u v w : Fin n) (b₀ b₁ : Bool)
    (hB : 3 < B) (hnB : n < B) :
    Spec B
      (fun σ =>
        σ.vars "gate.bit0" = bitWord b₀ ∧
        σ.vars "gate.bit1" = bitWord b₁ ∧
        σ.vars "gate.arity" = 3 ∧
        σ.vars "gate.u" = u.val ∧
        σ.vars "gate.v" = v.val ∧
        σ.vars "gate.w" = w.val)
      emitPreparedGate
      (fun σ τ =>
        τ.out = σ.out ++ bitWords ([b₀,b₁] ++
          pureWireIndexBits u ++ pureWireIndexBits v ++
          pureWireIndexBits w))
      (gateWriterBudget n) := by
  intro σ ⟨hb₀, hb₁, harity, hu, hv, hw⟩
  obtain ⟨υ, hrTag, houtTag⟩ :=
    emitGateTag_spec B (by omega) b₀ b₁ σ ⟨hb₀, hb₁⟩
  have huυ : υ.vars "gate.u" = u.val := by
    rw [hrTag.frame_var "gate.u" (by decide)]
    exact hu
  have hvυ : υ.vars "gate.v" = v.val := by
    rw [hrTag.frame_var "gate.v" (by decide)]
    exact hv
  have hwυ : υ.vars "gate.w" = w.val := by
    rw [hrTag.frame_var "gate.w" (by decide)]
    exact hw
  obtain ⟨θ, hrU, houtU⟩ :=
    emitWireField_spec "gate.u" B u.val
      (by omega) (u.isLt.trans hnB) υ huυ
  have hvθ : θ.vars "gate.v" = v.val := by
    rw [hrU.frame_var "gate.v" (by decide)]
    exact hvυ
  have hwθ : θ.vars "gate.w" = w.val := by
    rw [hrU.frame_var "gate.w" (by decide)]
    exact hwυ
  obtain ⟨κ, hrV, houtV⟩ :=
    emitWireField_spec "gate.v" B v.val
      (by omega) (v.isLt.trans hnB) θ hvθ
  have hwκ : κ.vars "gate.w" = w.val := by
    rw [hrV.frame_var "gate.w" (by decide)]
    exact hwθ
  have hκarity : κ.vars "gate.arity" = 3 := by
    rw [hrV.frame_var "gate.arity" (by decide),
      hrU.frame_var "gate.arity" (by decide),
      hrTag.frame_var "gate.arity" (by decide)]
    exact harity
  obtain ⟨τ, hrW, houtW⟩ :=
    emitWireField_spec "gate.w" B w.val
      (by omega) (w.isLt.trans hnB) κ hwκ
  have hcond :
      (Cond.eq (.var "gate.arity") (.lit 3)).evalB B κ =
        some true := by
    simpa [hκarity] using
      (evalB_condEq
        (evalB_var (by omega : κ.vars "gate.arity" < B))
        (evalB_lit (by omega : 3 < B)))
  have hrBranch : Run B
      (.ite (.eq (.var "gate.arity") (.lit 3))
        (emitWireField "gate.w") .skip)
      κ τ (4 + (40 * w.val.size + 24)) := by
    simpa [Cond.size, Expr.size] using
      Run.ite_true hcond hrW
  have hrAll : Run B emitPreparedGate σ τ
      (4 + (40 * u.val.size + 24) +
        (40 * v.val.size + 24) +
        (4 + (40 * w.val.size + 24))) := by
    simpa [emitPreparedGate, Nat.add_assoc] using
      hrTag.seq (hrU.seq (hrV.seq hrBranch))
  have huSize := Nat.size_le_size (Nat.le_of_lt u.isLt)
  have hvSize := Nat.size_le_size (Nat.le_of_lt v.isLt)
  have hwSize := Nat.size_le_size (Nat.le_of_lt w.isLt)
  refine ⟨τ, hrAll.mono (by
    unfold gateWriterBudget
    omega), ?_⟩
  change τ.out = σ.out ++ bitWords ([b₀, b₁] ++
    pureWireIndexBits u ++ pureWireIndexBits v ++ pureWireIndexBits w)
  rw [houtW, houtV, houtU, houtTag]
  simp [pureWireIndexBits, bitWords,
    List.map_append, List.append_assoc]

/-- Exact prepared-record theorem for all three Pure-Circuit gate types. -/
theorem emitPreparedGate_spec
    {n B : ℕ} (gate : PureGate n)
    (hB : 3 < B) (hnB : n < B) :
    Spec B (PreparedGate gate) emitPreparedGate
      (fun σ τ =>
        τ.out = σ.out ++ bitWords (pureGateBits gate))
      (gateWriterBudget n) := by
  cases gate with
  | neg u v =>
      exact emitPreparedNeg_spec u v hB hnB
  | nor u v w =>
      simpa [Spec, PreparedGate, pureGateBits, bitWord] using
        (emitPreparedThree_spec u v w false true hB hnB)
  | purify u v w =>
      simpa [Spec, PreparedGate, pureGateBits, bitWord] using
        (emitPreparedThree_spec u v w true false hB hnB)

end StrongSpernerGateWordWriterRAM
end FairDivision.FE.Hardness
