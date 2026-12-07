import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitSource
import Lax808846Proofs.Spec
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefixCore
import Mathlib.Tactic

/-!
# Numeric raw Boolean-gate arrays for the public StrongSperner source

The gate parser stores three columns in order: gate kind, first operand,
and second operand. Constants use zero in unused operand cells. These
columns are the finite data passed to the paper feedback constructor.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawGateArraysRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

/-- Exact numeric kind of each public Boolean gate. -/
def boolKind {inputs gates : ℕ} :
    FairDivision.FE.BoolGate inputs gates → ℕ
  | .input _ => 0
  | .constant false => 1
  | .constant true => 2
  | .negate _ => 3
  | .conj _ _ => 4
  | .disj _ _ => 5
  | .exclusiveOr _ _ => 6

/-- Unused operands are canonically zero. -/
def boolFirstOperand {inputs gates : ℕ} :
    FairDivision.FE.BoolGate inputs gates → ℕ
  | .input i => i.val
  | .constant _ => 0
  | .negate i => i.val
  | .conj i _ => i.val
  | .disj i _ => i.val
  | .exclusiveOr i _ => i.val

def boolSecondOperand {inputs gates : ℕ} :
    FairDivision.FE.BoolGate inputs gates → ℕ
  | .input _ => 0
  | .constant _ => 0
  | .negate _ => 0
  | .conj _ j => j.val
  | .disj _ j => j.val
  | .exclusiveOr _ j => j.val

/-- The numeric triple preserves the source gate's seven-way tag. -/
theorem boolKind_lt_seven {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates) :
    boolKind g < 7 := by
  cases g with
  | input _ => simp [boolKind]
  | constant b => cases b <;> simp [boolKind]
  | negate _ => simp [boolKind]
  | conj _ _ => simp [boolKind]
  | disj _ _ => simp [boolKind]
  | exclusiveOr _ _ => simp [boolKind]

/-- Complete ordered gate columns of the typed public source. -/
def kindWords {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : List ℕ :=
  List.ofFn fun i : Fin gates => boolKind (C.circuit.gate i)

def firstOperandWords {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : List ℕ :=
  List.ofFn fun i : Fin gates =>
    boolFirstOperand (C.circuit.gate i)

def secondOperandWords {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : List ℕ :=
  List.ofFn fun i : Fin gates =>
    boolSecondOperand (C.circuit.gate i)

/-- One fixed triple store from the registers of a decoded gate. -/
def storeRawGateTriple : Com :=
  .seq
    (.store "raw.kind" (.var "raw.gate.i")
      (.var "source.kind"))
    (.seq
      (.store "raw.arg0" (.var "raw.gate.i")
        (.var "source.arg0"))
      (.store "raw.arg1" (.var "raw.gate.i")
        (.var "source.arg1")))

/-- The three column targets agree with a typed source gate at one
address. This is the local contract of the record parser. -/
def RawGateRegisters
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin gates) (σ : Env) : Prop :=
  σ.vars "raw.gate.i" = i.val ∧
  σ.vars "source.kind" = boolKind (C.circuit.gate i) ∧
  σ.vars "source.arg0" =
    boolFirstOperand (C.circuit.gate i) ∧
  σ.vars "source.arg1" =
    boolSecondOperand (C.circuit.gate i)

/-- A generic one-column store extends the exact prefix by one cell. -/
theorem storeColumn_run
    (B i v : ℕ) (dst source : String)
    (target : List ℕ) (σ : Env)
    (hlength : target.length < B)
    (hi : i < target.length) (hvB : v < B)
    (hcell : target[i] = v)
    (hindex : σ.vars "raw.gate.i" = i)
    (hvalue : σ.vars source = v)
    (hprefix : PrefixFilled target (σ.arrs dst) i) :
    ∃ τ,
      Run B (.store dst (.var "raw.gate.i")
        (.var source)) σ τ 3 ∧
      PrefixFilled target (τ.arrs dst) (i + 1) ∧
      τ.vars "raw.gate.i" = i ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hiB : i < B := hi.trans hlength
  have eidx : (Expr.var "raw.gate.i").evalB B σ = some i := by
    simpa [hindex] using
      (evalB_var (B := B) (σ := σ)
        (x := "raw.gate.i")
        (by simpa [hindex] using hiB))
  have eval : (Expr.var source).evalB B σ = some v := by
    simpa [hvalue] using
      (evalB_var (B := B) (σ := σ) (x := source)
        (by simpa [hvalue] using hvB))
  have hdst : i < (σ.arrs dst).length := by
    rw [hprefix.1]
    exact hi
  let τ := σ.setArr dst i v
  have hr : Run B
      (.store dst (.var "raw.gate.i")
        (.var source)) σ τ 3 := by
    simpa [τ, Expr.size] using Run.store eidx eval hdst
  refine ⟨τ, hr, ?_, ?_, ?_, ?_⟩
  · simpa [τ, Env.setArr, hcell] using
      (PrefixFilled.step target (σ.arrs dst) i hprefix hi)
  · simpa [τ] using hindex
  · exact hr.frame_inp (by simp [Com.reads])
  · exact hr.out_eq (by simp [Com.NoWrite])


/-- A raw record's operands fit the two declared address spaces. -/
theorem boolOperands_bounded
    {inputs gates B : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (hinputs : inputs < B) (hgates : gates < B)
    (hB : 0 < B) :
    boolFirstOperand g < B ∧
    boolSecondOperand g < B := by
  cases g with
  | input i =>
      simp [boolFirstOperand, boolSecondOperand]
      exact ⟨i.isLt.trans hinputs, hB⟩
  | constant b =>
      cases b <;> simp [boolFirstOperand,
        boolSecondOperand] <;> omega
  | negate i =>
      simp [boolFirstOperand, boolSecondOperand]
      exact ⟨i.isLt.trans hgates, hB⟩
  | conj i j =>
      exact ⟨i.isLt.trans hgates,
        j.isLt.trans hgates⟩
  | disj i j =>
      exact ⟨i.isLt.trans hgates,
        j.isLt.trans hgates⟩
  | exclusiveOr i j =>
      exact ⟨i.isLt.trans hgates,
        j.isLt.trans hgates⟩

/-- All three raw columns have the public declared gate count. -/
theorem rawColumns_length
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    (kindWords C).length = gates ∧
    (firstOperandWords C).length = gates ∧
    (secondOperandWords C).length = gates := by
  simp [kindWords, firstOperandWords,
    secondOperandWords]

/-- The used prefixes of all three raw arrays. -/
def RawGatePrefixes
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : ℕ) (σ : Env) : Prop :=
  PrefixFilled (kindWords C) (σ.arrs "raw.kind") i ∧
  PrefixFilled (firstOperandWords C)
    (σ.arrs "raw.arg0") i ∧
  PrefixFilled (secondOperandWords C)
    (σ.arrs "raw.arg1") i

/-- Three stores fill the current gate's raw descriptor row. -/
theorem storeRawGateTriple_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin gates)
    (hB : 7 < B)
    (hinputs : N * Nat.size M < B)
    (hgates : gates < B) :
    Spec B
      (fun σ =>
        RawGateRegisters C i σ ∧
        RawGatePrefixes C i.val σ)
      storeRawGateTriple
      (fun σ τ =>
        RawGatePrefixes C (i.val + 1) τ ∧
        RawGateRegisters C i τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      9 := by
  intro σ ⟨⟨hindex, hkind, harg0, harg1⟩,
    hkindPrefix, harg0Prefix, harg1Prefix⟩
  let g := C.circuit.gate i
  have hkB : boolKind g < B :=
    (boolKind_lt_seven g).trans (by omega)
  obtain ⟨ha0B, ha1B⟩ :=
    boolOperands_bounded g hinputs hgates (by omega)
  have hlenKind : (kindWords C).length < B := by
    simpa [kindWords] using hgates
  have hlenArg0 : (firstOperandWords C).length < B := by
    simpa [firstOperandWords] using hgates
  have hlenArg1 : (secondOperandWords C).length < B := by
    simpa [secondOperandWords] using hgates
  have hKindIndex : i.val < (kindWords C).length := by
    simpa [kindWords] using i.isLt
  have hArg0Index : i.val < (firstOperandWords C).length := by
    simpa [firstOperandWords] using i.isLt
  have hArg1Index : i.val < (secondOperandWords C).length := by
    simpa [secondOperandWords] using i.isLt
  have hcellKind : (kindWords C)[i.val] = boolKind g := by
    simp [kindWords, g]
  have hcellArg0 : (firstOperandWords C)[i.val] =
      boolFirstOperand g := by
    simp [firstOperandWords, g]
  have hcellArg1 : (secondOperandWords C)[i.val] =
      boolSecondOperand g := by
    simp [secondOperandWords, g]
  obtain ⟨υ, hrKind, hprefixKindυ,
    hindexυ, hinυ, houtυ⟩ :=
    storeColumn_run B i.val (boolKind g)
      "raw.kind" "source.kind" (kindWords C) σ
      hlenKind (by simpa [kindWords] using i.isLt)
      hkB hcellKind hindex hkind hkindPrefix
  have harg0υ : υ.vars "source.arg0" =
      boolFirstOperand g := by
    rw [hrKind.frame_var "source.arg0" (by decide)]
    exact harg0
  have harg1υ : υ.vars "source.arg1" =
      boolSecondOperand g := by
    rw [hrKind.frame_var "source.arg1" (by decide)]
    exact harg1
  have hprefixArg0υ : PrefixFilled
      (firstOperandWords C) (υ.arrs "raw.arg0") i.val := by
    rw [hrKind.frame_arr "raw.arg0" (by decide)]
    exact harg0Prefix
  have hprefixArg1υ : PrefixFilled
      (secondOperandWords C) (υ.arrs "raw.arg1") i.val := by
    rw [hrKind.frame_arr "raw.arg1" (by decide)]
    exact harg1Prefix
  obtain ⟨θ, hrArg0, hprefixArg0θ,
    hindexθ, hinθ, houtθ⟩ :=
    storeColumn_run B i.val (boolFirstOperand g)
      "raw.arg0" "source.arg0" (firstOperandWords C) υ
      hlenArg0 (by simpa [firstOperandWords] using i.isLt)
      ha0B hcellArg0 hindexυ harg0υ hprefixArg0υ
  have harg1θ : θ.vars "source.arg1" =
      boolSecondOperand g := by
    rw [hrArg0.frame_var "source.arg1" (by decide)]
    exact harg1υ
  have hprefixKindθ : PrefixFilled
      (kindWords C) (θ.arrs "raw.kind") (i.val + 1) := by
    rw [hrArg0.frame_arr "raw.kind" (by decide)]
    exact hprefixKindυ
  have hprefixArg1θ : PrefixFilled
      (secondOperandWords C) (θ.arrs "raw.arg1") i.val := by
    rw [hrArg0.frame_arr "raw.arg1" (by decide)]
    exact hprefixArg1υ
  obtain ⟨τ, hrArg1, hprefixArg1τ,
    hindexτ, hinτ, houtτ⟩ :=
    storeColumn_run B i.val (boolSecondOperand g)
      "raw.arg1" "source.arg1" (secondOperandWords C) θ
      hlenArg1 (by simpa [secondOperandWords] using i.isLt)
      ha1B hcellArg1 hindexθ harg1θ hprefixArg1θ
  have hprefixKindτ : PrefixFilled
      (kindWords C) (τ.arrs "raw.kind") (i.val + 1) := by
    rw [hrArg1.frame_arr "raw.kind" (by decide)]
    exact hprefixKindθ
  have hprefixArg0τ : PrefixFilled
      (firstOperandWords C) (τ.arrs "raw.arg0")
        (i.val + 1) := by
    rw [hrArg1.frame_arr "raw.arg0" (by decide)]
    exact hprefixArg0θ
  have hregistersτ : RawGateRegisters C i τ := by
    refine ⟨hindexτ, ?_, ?_, ?_⟩
    · rw [hrArg1.frame_var "source.kind" (by decide),
        hrArg0.frame_var "source.kind" (by decide),
        hrKind.frame_var "source.kind" (by decide)]
      exact hkind
    · rw [hrArg1.frame_var "source.arg0" (by decide),
        hrArg0.frame_var "source.arg0" (by decide),
        hrKind.frame_var "source.arg0" (by decide)]
      exact harg0
    · rw [hrArg1.frame_var "source.arg1" (by decide),
        hrArg0.frame_var "source.arg1" (by decide),
        hrKind.frame_var "source.arg1" (by decide)]
      exact harg1
  refine ⟨τ, ?_, ⟨hprefixKindτ,
    hprefixArg0τ, hprefixArg1τ⟩,
    hregistersτ, ?_, ?_⟩
  · simpa [storeRawGateTriple] using
      hrKind.seq (hrArg0.seq hrArg1)
  · exact hinτ.trans (hinθ.trans hinυ)
  · exact houtτ.trans (houtθ.trans houtυ)

end StrongSpernerRawGateArraysRAM
end FairDivision.FE.Hardness
