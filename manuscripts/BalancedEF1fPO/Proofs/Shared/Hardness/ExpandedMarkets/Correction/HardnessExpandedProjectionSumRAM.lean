import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionTermIndexRAM
import Lax109476Proofs.RamRationalScalars
import Lax109476Proofs.RamScalarFrame
import Lax109476Proofs.RamFrame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Sum one manuscript projection block with the existing rational adder

One counted flat loop follows the original-copy/interpolation term order.
Each iteration computes the physical matrix address, loads its rational
value, and adds it to a named exact accumulator. Every term and every
intermediate prefix has the imported finite-sum rational-height bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ProjectionSumRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds

/-- Common height for individual copied entries and all partial sums. -/
def operandHeight (k T H : ℕ) : ℕ :=
  max H ((2 * H) ^ ProjectionTermOrder.count k T)

def Invariant {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (σ : Env) : Prop :=
  Represents "fe.recovery.x" (RationalMatrixRows.flat x) σ ∧
  ProjectionTermIndexRAM.Context (k := k) (T := T) i g σ ∧
  Value "projection.total"
    (ProjectionTermOrder.«prefix» (d := d) x i g (σ.vars "projection.t")) σ ∧
  σ.vars "projection.t" ≤ ProjectionTermOrder.count k T ∧
  σ.vars "projection.count" = ProjectionTermOrder.count k T

/-- Exact physical address, rational read, and imported rational addition. -/
def body : Com :=
  .seq ProjectionTermIndexRAM.program
    (.seq (loadRight "fe.recovery.x")
      (.seq (readLeft "projection.total")
        (.seq Lax109476Proofs.RamRational.addFraction
          (.seq (save "projection.total")
            (.assign "projection.t" (.add (.var "projection.t") (.lit 1)))))))

def bodyCost (k T H : ℕ) : ℕ := 72 * (operandHeight k T H).size + 165

/-- One physical term extends exactly the manuscript projection sum. -/
theorem body_spec {n k T d H : ℕ}
    (hk : 0 < k)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (B : ℕ) (hH : 1 ≤ H)
    (hx : ∀ a j, Height (x a j) H)
    (hDim : ProjectionTermIndexRAM.DimensionBound n k T B)
    (hCount : ProjectionTermOrder.count k T < B)
    (hArithmetic : 2 * (operandHeight k T H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Invariant (d := d) x i g σ ∧
        σ.vars "projection.t" < ProjectionTermOrder.count k T)
      body
      (fun σ τ => Invariant (d := d) x i g τ ∧
        τ.vars "projection.t" = σ.vars "projection.t" + 1)
      (bodyCost k T H) := by
  have hB : 1 < B := by nlinarith
  have hOperandB : operandHeight k T H < B := by nlinarith
  have hHB : H < B := (Nat.le_max_left _ _).trans_lt hOperandB
  intro σ ⟨⟨hXσ, hContext, hSumσ, hCursor, hCountσ⟩, hLt⟩
  let t : Fin (ProjectionTermOrder.count k T) := ⟨σ.vars "projection.t", hLt⟩
  let ca := finProdFinEquiv.symm t
  let a := ProjectionTermOrder.agent i ca.2
  let j := expandedGoodCode n k T d (.inl (.inl (g, ca.1)))
  have hTerm : Height (ProjectionTermOrder.term (d := d) x i g t)
      (operandHeight k T H) :=
    height_mono _ (hx a j) (Nat.le_max_left _ _)
  have hPrefix : Height (ProjectionTermOrder.«prefix» (d := d) x i g t.val)
      (operandHeight k T H) :=
    height_mono _ (ProjectionTermOrder.prefix_height x i g hH hx t.val t.isLt.le)
      (Nat.le_max_right _ _)
  have hNextHeight : Height
      (ProjectionTermOrder.«prefix» (d := d) x i g (t.val + 1))
      (operandHeight k T H) :=
    height_mono _ (ProjectionTermOrder.prefix_height x i g hH hx
      (t.val + 1) t.isLt) (Nat.le_max_right _ _)
  obtain ⟨υ, hIndex, hAddress, hContextυ, hArraysυ, hCursorυ⟩ :=
    (ProjectionTermIndexRAM.program_spec (d := d) hk i g t B hDim)
      σ ⟨hContext, rfl⟩
  have hXυ : Represents "fe.recovery.x" (RationalMatrixRows.flat x) υ := by
    simpa [Represents, hArraysυ] using hXσ
  have hIndexLt : a.val * expandedAgentCount n k T + j.val <
      (RationalMatrixRows.flat x).length := by
    simpa [RationalMatrixRows.flat_length] using RationalMatrixRows.row_index_lt a j
  have hIndexB : a.val * expandedAgentCount n k T + j.val < B := by
    have := RationalMatrixRows.row_index_lt a j
    dsimp [ProjectionTermIndexRAM.DimensionBound] at hDim
    nlinarith
  obtain ⟨θ, hLoad, hRightθ⟩ :=
    (loadRight_spec B "fe.recovery.x" (RationalMatrixRows.flat x)
      (a.val * expandedAgentCount n k T + j.val) hIndexLt hB hIndexB
      (by simpa [RationalMatrixRows.flat_getElem] using (hx a j).1.trans_lt hHB)
      (by simpa [RationalMatrixRows.flat_getElem] using (hx a j).2.trans_lt hHB))
      υ ⟨hXυ, hAddress⟩
  have hPrefixRun := hIndex.seq hLoad
  have hSumθ : Value "projection.total"
      (ProjectionTermOrder.«prefix» (d := d) x i g t.val) θ := by
    simpa only [Value, String.reduceAppend, t,
      hPrefixRun.frame_var "projection.total.s" (by decide),
      hPrefixRun.frame_var "projection.total.n" (by decide),
      hPrefixRun.frame_var "projection.total.d" (by decide)] using hSumσ
  obtain ⟨ξ, hLeft, hLeftξ⟩ :=
    (readLeft_spec B "projection.total"
      (ProjectionTermOrder.«prefix» (d := d) x i g t.val) hB
      (hPrefix.1.trans_lt hOperandB) (hPrefix.2.trans_lt hOperandB) (by
        intro s hs u hu
        simp [Lax109476Proofs.RamCopy.suffixes] at hs hu
        rcases hs with rfl | rfl | rfl <;>
          rcases hu with rfl | rfl | rfl <;> decide))
      θ hSumθ
  have hRightξ : RightValue (ProjectionTermOrder.term (d := d) x i g t) ξ := by
    have hθ : RightValue (ProjectionTermOrder.term (d := d) x i g t) θ :=
      rightValue_of_output _ θ (by
        simpa [ProjectionTermOrder.term, ca, a, j,
          RationalMatrixRows.flat_getElem] using hRightθ)
    simpa only [RightValue,
      hLeft.frame_var "right.s" (by decide),
      hLeft.frame_var "right.n" (by decide),
      hLeft.frame_var "right.d" (by decide)] using hθ
  obtain ⟨ρ, hAdd, hFraction⟩ :=
    (add_spec B (operandHeight k T H)
      (ProjectionTermOrder.«prefix» (d := d) x i g t.val)
      (ProjectionTermOrder.term (d := d) x i g t)
      hArithmetic hPrefix hTerm) ξ ⟨hLeftξ, hRightξ⟩
  have hSuccessor := ProjectionTermOrder.prefix_succ (d := d) x i g t
  obtain ⟨η, hSave, hSumη⟩ :=
    (save_spec B "projection.total"
      (ProjectionTermOrder.«prefix» (d := d) x i g (t.val + 1)) hB
      (hNextHeight.1.trans_lt hOperandB) (hNextHeight.2.trans_lt hOperandB) (by decide))
      ρ (by simpa only [hSuccessor] using hFraction)
  have hBeforeInc := hIndex.seq (hLoad.seq (hLeft.seq (hAdd.seq hSave)))
  have hCursorη : η.vars "projection.t" = t.val :=
    (hBeforeInc.frame_var _ (by decide)).trans rfl
  let τ := η.setVar "projection.t" (t.val + 1)
  have hInc : Run B
      (.assign "projection.t" (.add (.var "projection.t") (.lit 1))) η τ 4 := by
    have hNext : t.val + 1 < B := lt_of_le_of_lt t.isLt hCount
    have hLeft : (Expr.var "projection.t").evalB B η = some t.val := by
      simpa only [hCursorη] using
        (evalB_var (B := B) (σ := η) (x := "projection.t") (by rw [hCursorη]; omega))
    have hRight := evalB_lit (B := B) (σ := η) hB
    exact Run.assign (evalB_bin (op := .add) hLeft hRight hNext)
  have hRun : Run B body σ τ (bodyCost k T H) := by
    convert hIndex.seq (hLoad.seq (hLeft.seq (hAdd.seq (hSave.seq hInc)))) using 1 <;>
      simp only [body, bodyCost] <;> omega
  have hArrays : τ.arrs = σ.arrs := by
    exact hRun.frame_arrs_eqOn rfl
  have hContextτ : ProjectionTermIndexRAM.Context (k := k) (T := T) i g τ := by
    simpa only [ProjectionTermIndexRAM.Context,
      hRun.frame_var "fe.a" (by decide), hRun.frame_var "fe.n" (by decide),
      hRun.frame_var "fe.k" (by decide), hRun.frame_var "projection.rows" (by decide),
      hRun.frame_var "projection.interp" (by decide),
      hRun.frame_var "projection.original.end" (by decide),
      hRun.frame_var "fe.source.agent" (by decide),
      hRun.frame_var "fe.source.good" (by decide)] using hContext
  refine ⟨τ, hRun, ⟨?_, hContextτ, ?_, ?_, ?_⟩, ?_⟩
  · simpa [Represents, hArrays] using hXσ
  · simpa [τ, Value] using hSumη
  · simpa [τ] using (show t.val + 1 ≤ ProjectionTermOrder.count k T from t.isLt)
  · exact (hRun.frame_var _ (by decide)).trans hCountσ
  · simp [τ, t]

/-- The complete exact sum is accumulated without any precomputed term data. -/
def program : Com :=
  .seq (.assign "projection.total.s" (.lit 0))
    (.seq (.assign "projection.total.n" (.lit 0))
      (.seq (.assign "projection.total.d" (.lit 1))
        (.seq (.assign "projection.t" (.lit 0))
          (.while (.lt (.var "projection.t") (.var "projection.count")) body))))

def programCost (k T H : ℕ) : ℕ :=
  6 + ((bodyCost k T H + 4) * ProjectionTermOrder.count k T + 6)

/-- The stored scalar is precisely the numerator of the manuscript's
projected source mass. -/
theorem program_spec {n k T d H : ℕ}
    (hk : 0 < k)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (B : ℕ) (hH : 1 ≤ H)
    (hx : ∀ a j, Height (x a j) H)
    (hDim : ProjectionTermIndexRAM.DimensionBound n k T B)
    (hCount : ProjectionTermOrder.count k T < B)
    (hArithmetic : 2 * (operandHeight k T H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Represents "fe.recovery.x" (RationalMatrixRows.flat x) σ ∧
        ProjectionTermIndexRAM.Context (k := k) (T := T) i g σ ∧
        σ.vars "projection.count" = ProjectionTermOrder.count k T)
      program
      (fun σ τ => Value "projection.total"
          (∑ t : Fin (ProjectionTermOrder.count k T), ProjectionTermOrder.term (d := d) x i g t) τ ∧
        τ.arrs = σ.arrs ∧ ProjectionTermIndexRAM.Context (k := k) (T := T) i g τ)
      (programCost k T H) := by
  have hB : 1 < B := by nlinarith
  have hLoop := Spec.forRangeZero "projection.t" "projection.count"
    (Invariant (d := d) x i g) (ProjectionTermOrder.count k T) (bodyCost k T H)
    hCount (fun _ h => h.2.2.2.1) (fun _ h => h.2.2.2.2)
    (body_spec (d := d) hk x i g B hH hx hDim hCount hArithmetic)
  have hLoopFramed := Lax109476Proofs.RamFrame.spec_with_fields [] hLoop
    (by simp) (by decide)
  intro σ ⟨hX, hContext, hCountσ⟩
  let υ := σ.setVar "projection.total.s" 0
  let θ := υ.setVar "projection.total.n" 0
  let ρ := θ.setVar "projection.total.d" 1
  have hInitSign : Run B (.assign "projection.total.s" (.lit 0)) σ υ 2 :=
    Run.assign (evalB_lit (B := B) (σ := σ) (by omega : 0 < B))
  have hInitNum : Run B (.assign "projection.total.n" (.lit 0)) υ θ 2 :=
    Run.assign (evalB_lit (B := B) (σ := υ) (by omega : 0 < B))
  have hInitDen : Run B (.assign "projection.total.d" (.lit 1)) θ ρ 2 :=
    Run.assign (evalB_lit (B := B) (σ := θ) hB)
  have hInit : Invariant (d := d) x i g (ρ.setVar "projection.t" 0) := by
    refine ⟨hX, ?_, ?_, ?_, ?_⟩
    · simpa [ProjectionTermIndexRAM.Context, Env.setVar, ρ, θ, υ] using hContext
    · simp [ProjectionTermOrder.prefix_zero, Value,
        Lax109476Proofs.RamRational.fractionValue, String.reduceAppend, Env.setVar, ρ, θ, υ]
    · simp [Env.setVar, ρ, θ, υ]
    · simpa [Env.setVar, ρ, θ, υ] using hCountσ
  obtain ⟨τ, hRun, ⟨hInv, hDone⟩, _, hArrays⟩ := hLoopFramed ρ hInit
  have hValue := hInv.2.2.1
  rw [hDone, ProjectionTermOrder.prefix_done] at hValue
  refine ⟨τ, ?_, hValue, hArrays, hInv.2.1⟩
  simpa [program, programCost, ← Nat.add_assoc] using
    hInitSign.seq (hInitNum.seq (hInitDen.seq hRun))

end ProjectionSumRAM
end FairDivision.FE.Hardness
