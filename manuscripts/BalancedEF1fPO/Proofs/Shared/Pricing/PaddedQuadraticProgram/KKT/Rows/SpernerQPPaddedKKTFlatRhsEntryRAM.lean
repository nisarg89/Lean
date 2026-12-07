import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTFlatDatumBranchRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTRhsEntryRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowEndpointsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowEndpointsRAM
import Mathlib.Tactic

/-!
# RHS branch of the flat padded-KKT LP datum selector

The flat builder retains only the query and active-mask array.  This
branch recomputes the fixed base and padded endpoints from `n,m`, copies
the RHS block-local index into the row register, and invokes the concrete
six-family RHS producer.  Thus the generic builder needs no hidden
static-register invariant between iterations.


-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.SpernerQPPaddedKKTFlatRhsEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def L (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q

def selectFlatRhsEntry : Com :=
  .seq initializeBaseEndpoints
    (.seq initializePaddedEndpoints
      (.seq (.assign "select.row" (.var "select.blockLocal"))
        SpernerQPPaddedKKTRhsEntryRAM.selectRhsEntry))

private theorem mask_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (h : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q σ)
    (hr : Run B c σ τ K) (hf : "fe.mask" ∉ c.warrs) :
    SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ := by
  calc
    τ.arrs "fe.mask" = σ.arrs "fe.mask" := hr.frame_arr _ hf
    _ = _ := h

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars) (ha : c.warrs = []) : q.Represented τ :=
  q.represented_frame h hr hf (by
    intro a ha' suffix hs
    rw [ha]
    simp)

theorem selectFlatRhsEntry_spec (B H : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin (L q))
    (hKind : SpernerQPPaddedKKTFlatKindRAM.kind
      (R q) (S q) i.val = 1)
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ j, Height (q.w j) H)
    (hv : ∀ j g, Height (q.v j g) H)
    (hM₀ : Height q.M₀ H)
    (hFlatB : L q < B) (h7 : 7 < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B) :
    Spec B
      (SpernerQPPaddedKKTFlatDatumBranchRAM.Classified q i)
      selectFlatRhsEntry
      (fun _ τ => FractionOutput (q.numericDatum i.val) τ)
      (360 * (4 * H ^ 5).size + 856) := by
  have hRowsB : R q < B := by
    dsimp [L] at hFlatB
    omega
  have hBaseB : spernerQPRowCount q.n q.m < B := by
    dsimp [R, spernerQPPaddedKKTRowCount] at hRowsB
    omega
  have hnB : q.n < B := by
    dsimp [R, spernerQPPaddedKKTRowCount,
      spernerQPRowCount] at hRowsB
    omega
  have hmB : q.m < B := by
    dsimp [R, spernerQPPaddedKKTRowCount,
      spernerQPRowCount] at hRowsB
    omega
  have hLocalLt :
      SpernerQPPaddedKKTFlatKindRAM.blockLocal
        (R q) (S q) i.val < R q :=
    (SpernerQPPaddedKKTFlatKindRAM.local_bounds
      (R q) (S q) i).2.1 hKind
  let row : Fin (R q) :=
    ⟨SpernerQPPaddedKKTFlatKindRAM.blockLocal
        (R q) (S q) i.val, hLocalLt⟩
  have hRowB : row.val < B := row.isLt.trans hRowsB
  intro σ hClass
  rcases hClass with
    ⟨⟨hq, hmask⟩, _, _, _, _, _, _, hlocal⟩
  obtain ⟨τ₁, hr₁, hend₁, hn₁, hm₁⟩ :=
    (initializeBaseEndpoints_spec B q.n q.m
      hBaseB hnB hmB) σ ⟨hq.1, hq.2.1⟩
  obtain ⟨τ₂, hr₂, hpad₂, hend₂, _, _⟩ :=
    (initializePaddedEndpoints_spec B q.n q.m
      hRowsB hnB hmB) τ₁ ⟨hend₁, hn₁, hm₁⟩
  have hlocal₂ : τ₂.vars "select.blockLocal" = row.val := by
    have hr := hr₁.seq hr₂
    exact (hr.frame_var "select.blockLocal" (by decide)).trans
      (by
        change σ.vars "select.blockLocal" = row.val at hlocal
        exact hlocal)
  have heval :
      (Expr.var "select.blockLocal").evalB B τ₂ = some row.val := by
    simpa only [hlocal₂] using
      (evalB_var (B := B) (σ := τ₂) (x := "select.blockLocal")
        (by rw [hlocal₂]; exact hRowB))
  let τ₃ := τ₂.setVar "select.row" row.val
  have hr₃ : Run B
      (.assign "select.row" (.var "select.blockLocal"))
      τ₂ τ₃ 2 := by
    simpa only [τ₃, Expr.size] using Run.assign heval
  have hrInit := hr₁.seq (hr₂.seq hr₃)
  have hq₃ : q.Represented τ₃ :=
    query_frame q hq hrInit
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  have hmask₃ : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q τ₃ :=
    mask_frame q hmask hrInit (by decide)
  have hend₃ : Endpoints q.n q.m τ₃ := by
    simpa [Endpoints, τ₃, Env.setVar] using hend₂
  have hpad₃ : PaddedEndpoints q.n q.m τ₃ := by
    simpa [PaddedEndpoints, τ₃, Env.setVar] using hpad₂
  obtain ⟨τ, hr₄, hout⟩ :=
    (SpernerQPPaddedKKTRhsEntryRAM.selectRhsEntry_spec
      B H q row hH hn hρ hw hv hM₀ hRowsB
      (by omega) h7 hWord)
      τ₃ ⟨⟨hq₃, hmask₃⟩, hend₃, hpad₃,
        by simp [τ₃, Env.setVar]⟩
  have houtsideMatrix : ¬i.val < R q * S q := by
    intro h
    have : SpernerQPPaddedKKTFlatKindRAM.kind
        (R q) (S q) i.val = 0 := by
      simp [SpernerQPPaddedKKTFlatKindRAM.kind, h]
    omega
  have hinsiderhs : i.val < R q * S q + R q := by
    by_contra h
    have : SpernerQPPaddedKKTFlatKindRAM.kind
        (R q) (S q) i.val = 2 := by
      simp [SpernerQPPaddedKKTFlatKindRAM.kind,
        houtsideMatrix, h]
    omega
  have hlocalEq : row.val = i.val - R q * S q := by
    simp [row, SpernerQPPaddedKKTFlatKindRAM.blockLocal,
      houtsideMatrix, hinsiderhs]
  have hdatum : q.numericDatum i.val = q.rhsNumeric row.val := by
    change (if i.val < R q * S q then
        q.matrixNumeric (i.val / S q) (i.val % S q)
      else if i.val < R q * S q + R q then
        q.rhsNumeric (i.val - R q * S q)
      else 0) = q.rhsNumeric row.val
    rw [if_neg houtsideMatrix, if_pos hinsiderhs, ← hlocalEq]
  refine ⟨τ, ?_, ?_⟩
  · have hr := hr₁.seq (hr₂.seq (hr₃.seq hr₄))
    simpa only [selectFlatRhsEntry] using hr.mono
      (K' := 360 * (4 * H ^ 5).size + 856) (by omega)
  · simpa only [hdatum] using hout

end FairDivision.FE.SpernerQPPaddedKKTFlatRhsEntryRAM
