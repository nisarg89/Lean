import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPClassifierSpec
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPClassifiedEntry
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessExactLPFlatProducerShell
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# One physical common-gain LP array entry

The fixed numeric classifier, shared rational selector, and reduced
array store form one fixed command.  Its input bank is copied market
values followed by incumbent utilities; the target prefix is updated
at exactly the current Lax flat cursor.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open ExactLPFlatProducer

/-- Read-only physical context of one common-LP query. -/
def CommonProducerContext {A : ℕ}
    (w x : Fin A → Fin A → ℚ) (σ : Env) : Prop :=
  Represents "fe.pareto.bank" (sourceBank w x) σ ∧
  σ.vars "fe.n" = A ∧
  σ.vars "fe.m" = A ∧
  σ.vars "fe.a" = A ∧
  σ.vars "fe.a2" = A * A ∧
  σ.vars "fe.twoa" = 2 * A ∧
  σ.vars "fe.rows" = Fintype.card (CommonLPRow A) ∧
  σ.vars "fe.split" = Fintype.card (CommonLPVar A) ∧
  σ.vars "build.count" = entryCount A

/-- The context survives a command that does not write its bank arrays
or dimension/count registers. -/
theorem commonContext_frame {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    {B cost : ℕ} {σ τ : Env} {c : Com}
    (hrun : Run B c σ τ cost)
    (hctx : CommonProducerContext w x σ)
    (hbankS : "fe.pareto.bank.s" ∉ c.warrs)
    (hbankN : "fe.pareto.bank.n" ∉ c.warrs)
    (hbankD : "fe.pareto.bank.d" ∉ c.warrs)
    (hn : "fe.n" ∉ c.wvars)
    (hm : "fe.m" ∉ c.wvars)
    (ha : "fe.a" ∉ c.wvars)
    (ha2 : "fe.a2" ∉ c.wvars)
    (htwoa : "fe.twoa" ∉ c.wvars)
    (hrows : "fe.rows" ∉ c.wvars)
    (hsplit : "fe.split" ∉ c.wvars)
    (hcount : "build.count" ∉ c.wvars) :
    CommonProducerContext w x τ := by
  rcases hctx with ⟨hbank, hnσ, hmσ, haσ,
    ha2σ, htwoaσ, hrowsσ, hsplitσ,
    hcountσ⟩
  rcases hbank with ⟨hs, hnum, hden⟩
  exact ⟨⟨(hrun.frame_arr _ hbankS).trans hs,
    (hrun.frame_arr _ hbankN).trans hnum,
    (hrun.frame_arr _ hbankD).trans hden⟩,
    (hrun.frame_var _ hn).trans hnσ,
    (hrun.frame_var _ hm).trans hmσ,
    (hrun.frame_var _ ha).trans haσ,
    (hrun.frame_var _ ha2).trans ha2σ,
    (hrun.frame_var _ htwoa).trans htwoaσ,
    (hrun.frame_var _ hrows).trans hrowsσ,
    (hrun.frame_var _ hsplit).trans hsplitσ,
    (hrun.frame_var _ hcount).trans hcountσ⟩

/-- One physical entry writes exactly the current rational datum. -/
theorem commonLPEntryBody_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (B : ℕ) (hWidth : CommonClassifierWidth A B)
    (hHeightB : queryHeight A H < B)
    (hCountB : entryCount A < B)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H)
    (current : List ℚ) (i : ℕ)
    (hPrefix : RationalPrefixFilled
      (flatProgramData (program w x)) current i)
    (hi : i < (flatProgramData (program w x)).length) :
    Spec B
      (fun σ =>
        Represents "fe.common.lp" current σ ∧
        σ.vars "build.i" = i ∧
        σ.vars "build.count" = entryCount A ∧
        CommonProducerContext w x σ)
      (entryBody commonLPFlatClassifierRAM
        "fe.common.lp")
      (fun _ τ => Represents "fe.common.lp"
          (current.set i
            (flatProgramData (program w x))[i]) τ ∧
        τ.vars "build.i" = i + 1 ∧
        τ.vars "build.count" = entryCount A ∧
        CommonProducerContext w x τ)
      419 := by
  have hlen : (flatProgramData (program w x)).length =
      entryCount A := by
    simp [entryCount, flatProgramData_length]
  let t : Fin (entryCount A) :=
    ⟨i, by simpa [hlen] using hi⟩
  let code := flatCode A t
  have hClass := commonLPFlatClassifierRAM_spec
    A B hWidth t
  have hMargin : entryCount A + A * A + A + 12 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  have hSelect := classifiedEntry_spec
    w x B t (by omega) (by omega) (by omega)
    hHeightB hw hx
  have hDatumHeight : Height
      (flatProgramData (program w x))[i]
      (queryHeight A H) := by
    have hmem :
        (flatProgramData (program w x))[i] ∈
          flatProgramData (program w x) :=
      List.getElem_mem hi
    exact program_height w x hH hw hx _ hmem
  intro σ ⟨hTarget, hCursor, hCount, hContext⟩
  obtain ⟨υ, hrunClass, hKind, hBankCode⟩ :=
    hClass σ ⟨hCursor,
      hContext.2.2.2.1,
      hContext.2.2.2.2.1,
      hContext.2.2.2.2.2.1,
      hContext.2.2.2.2.2.2.1,
      hContext.2.2.2.2.2.2.2.1⟩
  have hContextυ : CommonProducerContext w x υ :=
    commonContext_frame w x hrunClass hContext
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨θ, hrunSelect, hFraction⟩ :=
    hSelect υ ⟨hContextυ.1,
      hContextυ.2.1, hContextυ.2.2.1,
      hKind, hBankCode⟩
  have hpreRun := hrunClass.seq hrunSelect
  have hTargetθ : Represents "fe.common.lp"
      current θ := by
    rcases hTarget with ⟨hs, hn, hd⟩
    exact ⟨(hpreRun.frame_arr _ (by decide)).trans hs,
      (hpreRun.frame_arr _ (by decide)).trans hn,
      (hpreRun.frame_arr _ (by decide)).trans hd⟩
  have hContextθ : CommonProducerContext w x θ :=
    commonContext_frame w x hrunSelect hContextυ
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hCursorθ : θ.vars "build.i" = i :=
    (hpreRun.frame_var _ (by decide)).trans hCursor
  let ρ := θ.setVar "vec.i" i
  have hAssignIndex : Run B
      (.assign "vec.i" (.var "build.i")) θ ρ 2 := by
    simpa [ρ, Expr.size, hCursorθ] using
      Run.assign
        (evalB_var (B := B) (σ := θ)
          (x := "build.i")
          (hCursorθ ▸ (by omega : i < B)))
  have hTargetρ : Represents "fe.common.lp"
      current ρ := by
    simpa [ρ, Represents] using hTargetθ
  have hCurrent : i < current.length := by
    rw [hPrefix.1]
    exact hi
  obtain ⟨ξ, hrunStore, hStored⟩ :=
    (storeReduced_spec B "fe.common.lp" current
      (flatProgramData (program w x))[i] i
      hCurrent
      (by omega)
      (by omega)
      (hDatumHeight.1.trans_lt hHeightB)
      (hDatumHeight.2.trans_lt hHeightB))
      ρ ⟨hTargetρ, by simp [ρ], by
        simpa only [t, ρ, Lax109476Proofs.RamRational.FractionOutput,
          vars_setVar, String.reduceEq, ite_false] using hFraction⟩
  let τ := ξ.setVar "build.i" (i + 1)
  have hBuildξ : ξ.vars "build.i" = i :=
    (hrunStore.frame_var _ (by decide)).trans
      ((hAssignIndex.frame_var _ (by decide)).trans
        hCursorθ)
  have hIncrement : Run B
      (.assign "build.i"
        (.add (.var "build.i") (.lit 1)))
      ξ τ 4 := by
    have hIndex : (Expr.var "build.i").evalB B ξ = some i := by
      exact evalB_var_iff.mpr ⟨hBuildξ.symm, hBuildξ ▸ (by omega : i < B)⟩
    have hNext : (Expr.add (.var "build.i") (.lit 1)).evalB B ξ = some (i + 1) := by
      exact evalB_bin (op := .add) hIndex (evalB_lit (by omega)) (by simpa only [Bop.apply_add] using
        (show i + 1 < B by omega))
    exact Run.assign hNext
  have hRun := hrunClass.seq (hrunSelect.seq
    (hAssignIndex.seq (hrunStore.seq hIncrement)))
  have hContextτ : CommonProducerContext w x τ :=
    commonContext_frame w x hRun hContext
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide)
  refine ⟨τ, ?_, ?_, ?_, ?_, hContextτ⟩
  · simpa [entryBody, Nat.add_assoc] using hRun
  · simpa [τ, Represents] using hStored
  · simp [τ]
  · exact (hRun.frame_var "build.count"
      (by decide)).trans hCount

end RationalCommonLP
end FairDivision.FE.Hardness
