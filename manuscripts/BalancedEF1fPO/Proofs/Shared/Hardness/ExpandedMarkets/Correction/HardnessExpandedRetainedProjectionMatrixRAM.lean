import FairDivision.Computation.Optimization.Convexity.IMPRemainder
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRetainedProjectionEntryRAM
import Lax109476Proofs.RamCenterUpdate
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Fill the actual retained source-allocation matrix

A flat source-pair cursor selects the buyer and good. The entry program
calculates the paper's projected mass and discards exactly the forbidden
positive-price mass. This outer loop stores every result row-major in
the same matrix bank consumed by the two physical recovery LP writers.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RetainedProjectionMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

/-- Sources and projection dimensions that remain fixed across source pairs. -/
def Source {n k T : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (σ : Env) : Prop :=
  Represents "fe.recovery.x" (RationalMatrixRows.flat x) σ ∧
  σ.arrs "fe.allowed" = SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q) ∧
  Value "projection.inverse" (k : ℚ)⁻¹ σ ∧
  σ.vars "fe.a" = expandedAgentCount n k T ∧
  σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n ∧ σ.vars "fe.k" = k ∧
  σ.vars "projection.rows" = ProjectionTermOrder.rows k T ∧
  σ.vars "projection.interp" = 2 * T - 1 ∧
  σ.vars "projection.original.end" = 2 * n * k ∧
  σ.vars "projection.count" = ProjectionTermOrder.count k T

/-- Row-major target entry function. -/
def target {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (t : Fin (n * n)) : ℚ :=
  let ig := finProdFinEquiv.symm t
  expandedRetainedSourceMassRat (d := d) u q x ig.1 ig.2

/-- The support branch selects a projected entry or canonical zero. -/
theorem target_height {n k T d H : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (hH : 1 ≤ H) (hx : ∀ a j, Height (x a j) H)
    (t : Fin (n * n)) :
    Height (target (d := d) u q x t) (ProjectionEntryRAM.entryHeight k T H) := by
  let ig := finProdFinEquiv.symm t
  change Height (if q ig.2 = 0 ∨ 0 < u ig.1 ig.2 then
    expandedProjectedSourceMassRat x ig.1 ig.2 else 0) _
  split_ifs
  · exact ProjectionEntryRAM.projected_height x ig.1 ig.2 hH hx
  · exact height_mono _ height_zero (by
      have hK : k + 1 ≤ ProjectionEntryRAM.operandHeight k T H := Nat.le_max_right _ _
      dsimp [ProjectionEntryRAM.entryHeight]
      nlinarith)

def Invariant {n k T d : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (σ : Env) : Prop :=
  Source u q x σ ∧
  Represents "fe.recovery.Y"
    (Lax109476Proofs.RamCenterUpdate.filled (target (d := d) u q x)
      (σ.vars "projection.entry.i")) σ ∧
  σ.vars "projection.entry.i" ≤ n * n

/-- One source pair is decoded and its actual retained mass is stored. -/
def body : Com :=
  .seq (.assign "fe.source.agent"
    (.div (.var "projection.entry.i") (.var "fe.n")))
    (.seq (.assign "fe.source.good"
      (.remainder (.var "projection.entry.i") (.var "fe.n")))
      (.seq RetainedProjectionEntryRAM.program
        (.seq (.assign "vec.i" (.var "projection.entry.i"))
          (.seq (storeReduced "fe.recovery.Y")
            (.assign "projection.entry.i"
              (.add (.var "projection.entry.i") (.lit 1)))))))

def bodyCost (k T H : ℕ) : ℕ := RetainedProjectionEntryRAM.programCost k T H + 31

def program : Com :=
  .seq (.assign "projection.entry.i" (.lit 0))
    (.while (.lt (.var "projection.entry.i") (.var "fe.n2")) body)

def programCost (n k T H : ℕ) : ℕ := (bodyCost k T H + 4) * (n * n) + 6

set_option maxHeartbeats 900000 in
/-- Source-pair iteration preserves the exact already filled matrix prefix. -/
theorem body_spec {n k T d H : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (B : ℕ) (hH : 1 ≤ H) (hx : ∀ a j, Height (x a j) H)
    (hDim : ProjectionTermIndexRAM.DimensionBound n k T B)
    (hSourceDim : n * n + n + 1 < B)
    (hCount : ProjectionTermOrder.count k T < B)
    (hSumWidth : 2 * (ProjectionSumRAM.operandHeight k T H) ^ 2 + 3 < B)
    (hProductWidth : 2 * (ProjectionEntryRAM.operandHeight k T H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Invariant (d := d) u q x σ ∧ σ.vars "projection.entry.i" < n * n)
      body
      (fun σ τ => Invariant (d := d) u q x τ ∧
        τ.vars "projection.entry.i" = σ.vars "projection.entry.i" + 1)
      (bodyCost k T H) := by
  have hB : 1 < B := by nlinarith
  have hStoreB : ProjectionEntryRAM.entryHeight k T H < B := by
    dsimp [ProjectionEntryRAM.entryHeight]
    nlinarith
  intro σ ⟨⟨hSource, hPrefix, hLe⟩, hLt⟩
  let t : Fin (n * n) := ⟨σ.vars "projection.entry.i", hLt⟩
  let ig := finProdFinEquiv.symm t
  have hAgent : ig.1.val = t.val / n := by simp [ig, finProdFinEquiv]
  have hGood : ig.2.val = t.val % n := by simp [ig, finProdFinEquiv]
  have hEntry := spec_with_write_frame ["projection.entry.i", "fe.n2", "projection.count"]
    (RetainedProjectionEntryRAM.program_spec (d := d) hk u q x ig.1 ig.2 B hH hx
      hDim hSourceDim hCount hSumWidth hProductWidth)
    (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> decide)
  have hHeight := target_height (d := d) u q x hH hx t
  have hStoreBase := spec_with_write_frame
    ["projection.entry.i", "fe.a", "fe.n", "fe.n2", "fe.k", "projection.rows",
      "projection.interp", "projection.original.end", "projection.count",
      "projection.inverse.s", "projection.inverse.n", "projection.inverse.d"]
    (storeReduced_spec B "fe.recovery.Y"
      (Lax109476Proofs.RamCenterUpdate.filled (target (d := d) u q x) t.val)
      (target (d := d) u q x t) t.val
      (by simp [Lax109476Proofs.RamCenterUpdate.filled]) hB (by omega)
      (hHeight.1.trans_lt hStoreB) (hHeight.2.trans_lt hStoreB))
    (by
      intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hNext := Lax109476Proofs.RamCenterUpdate.filled_step (target (d := d) u q x) t
  have hQuot := Nat.div_le_self (σ.vars "projection.entry.i") (σ.vars "fe.n")
  have hProduct := Nat.div_mul_le_self (σ.vars "projection.entry.i") (σ.vars "fe.n")
  have retainInputArrays {K : ℕ} {pre : Env → Prop} {post : Env → Env → Prop}
      (h : Spec B pre (storeReduced "fe.recovery.Y") post K) :
      Spec B pre (storeReduced "fe.recovery.Y") (fun ρ τ => post ρ τ ∧
        τ.arrs "fe.recovery.x.s" = ρ.arrs "fe.recovery.x.s" ∧
        τ.arrs "fe.recovery.x.n" = ρ.arrs "fe.recovery.x.n" ∧
        τ.arrs "fe.recovery.x.d" = ρ.arrs "fe.recovery.x.d" ∧
        τ.arrs "fe.allowed" = ρ.arrs "fe.allowed") K := by
    intro ρ hρ
    obtain ⟨τ, hRun, hτ⟩ := h ρ hρ
    exact ⟨τ, hRun, hτ, hRun.frame_arr "fe.recovery.x.s" (by decide),
      hRun.frame_arr "fe.recovery.x.n" (by decide), hRun.frame_arr "fe.recovery.x.d" (by decide),
      hRun.frame_arr "fe.allowed" (by decide)⟩
  have hStore := retainInputArrays hStoreBase
  unfold body bodyCost
  run_vcg [hEntry, hStore]
  all_goals clear hEntry hStore hStoreBase retainInputArrays
  all_goals simp_all [Invariant, Source, target, t, ig,
    ProjectionTermIndexRAM.Context, FieldsAgree, Represents, Value,
    Lax109476Proofs.RamRational.FractionOutput, Env.setVar, hk.ne',
    Bop.apply_div, Bop.apply_sub, Bop.apply_mul, ← Nat.mod_eq_sub_div_mul, Bop.apply_add]
  all_goals first
    | omega
    | exact (Nat.div_le_self _ _).trans_lt (by omega)
    | apply (Nat.div_mul_le_self _ _).trans_lt; omega
    | aesop

/-- Every physical matrix entry is the manuscript's retained projection. -/
theorem program_spec {n k T d H : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (B : ℕ) (hH : 1 ≤ H) (hx : ∀ a j, Height (x a j) H)
    (hDim : ProjectionTermIndexRAM.DimensionBound n k T B)
    (hSourceDim : n * n + n + 1 < B)
    (hCount : ProjectionTermOrder.count k T < B)
    (hSumWidth : 2 * (ProjectionSumRAM.operandHeight k T H) ^ 2 + 3 < B)
    (hProductWidth : 2 * (ProjectionEntryRAM.operandHeight k T H) ^ 2 + 3 < B) :
    Spec B
      (fun σ => Source u q x σ ∧ Represents "fe.recovery.Y" (List.replicate (n * n) 0) σ)
      program
      (fun _ τ => Source u q x τ ∧
        Represents "fe.recovery.Y"
          (RationalMatrixRows.flat (expandedRetainedSourceMassRat (d := d) u q x)) τ)
      (programCost n k T H) := by
  have hLoop := Spec.forRangeZero "projection.entry.i" "fe.n2"
    (Invariant (d := d) u q x) (n * n) (bodyCost k T H) (by omega)
    (fun _ h => h.2.2) (fun _ h => h.1.2.2.2.2.2.1)
    (body_spec (d := d) hn hk u q x B hH hx hDim hSourceDim hCount hSumWidth hProductWidth)
  refine (hLoop.pre ?_).post ?_
  · intro σ ⟨hSource, hZero⟩
    exact ⟨by simpa [Source, Represents, Value] using hSource,
      by simpa [Lax109476Proofs.RamCenterUpdate.filled_zero, Represents] using hZero,
      by simp⟩
  · intro σ τ _ ⟨hInv, hDone⟩
    have hFull := hInv.2.1
    rw [hDone, Lax109476Proofs.RamCenterUpdate.filled_done] at hFull
    exact ⟨hInv.1, hFull⟩

end RetainedProjectionMatrixRAM
end FairDivision.FE.Hardness
