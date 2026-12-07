import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessExactLPFlatProducerShell
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxClassifiedCoefficientRAM
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Shared physical proof for one exact FE LP entry

All three FE exact LP requests have the same operational tail: classify
one flat coordinate, select a literal or signed bank rational, store
it in the flat array, and advance the cursor.  The classifier and
source-bank correctness are supplied by the individual LP modules.
This lemma isolates the common IMP+ proof, including its exact cost.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExactLPFlatProducer

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

/-- A local classifier and bank selector give the exact next rational
entry of any one of the FE LP programs.  `Context` contains only the
read-only source arrays and dimension/count registers. -/
theorem entryBody_of_classifier_and_selector_spec
    {B H Kc : ℕ}
    (target : String) (classify : Com)
    (Context Code : Env → Prop)
    (data current : List ℚ) (i : ℕ)
    (hi : i < data.length)
    (hCurrent : i < current.length)
    (hB : 1 < B)
    (hiB : i + 1 < B)
    (hHeightB : H < B)
    (hDatum : Height data[i] H)
    (hTargetSign : target ++ ".s" ∉
      (Com.seq classify
        FairDivision.FE.comparisonLaxClassifiedCoefficient).warrs)
    (hTargetNum : target ++ ".n" ∉
      (Com.seq classify
        FairDivision.FE.comparisonLaxClassifiedCoefficient).warrs)
    (hTargetDen : target ++ ".d" ∉
      (Com.seq classify
        FairDivision.FE.comparisonLaxClassifiedCoefficient).warrs)
    (hCursorFrame : "build.i" ∉
      (Com.seq classify
        FairDivision.FE.comparisonLaxClassifiedCoefficient).wvars)
    (hCountFrame : "build.count" ∉
      (entryBody classify target).wvars)
    (hClass : Spec B
      (fun σ => Context σ ∧ σ.vars "build.i" = i)
      classify (fun _ τ => Code τ) Kc)
    (hClassPres : ∀ σ τ,
      Run B classify σ τ Kc → Context σ → Context τ)
    (hSelect : Spec B
      (fun σ => Context σ ∧ Code σ)
      FairDivision.FE.comparisonLaxClassifiedCoefficient
      (fun _ τ => FractionOutput data[i] τ) 100)
    (hBodyPres : ∀ σ τ,
      Run B (entryBody classify target) σ τ (Kc + 119) →
        Context σ → Context τ) :
    Spec B
      (fun σ => Represents target current σ ∧
        σ.vars "build.i" = i ∧
        σ.vars "build.count" = data.length ∧
        Context σ)
      (entryBody classify target)
      (fun _ τ => Represents target (current.set i data[i]) τ ∧
        τ.vars "build.i" = i + 1 ∧
        τ.vars "build.count" = data.length ∧
        Context τ)
      (Kc + 119) := by
  intro σ ⟨hTarget, hCursor, hCount, hContext⟩
  obtain ⟨υ, hrunClass, hCode⟩ :=
    hClass σ ⟨hContext, hCursor⟩
  obtain ⟨θ, hrunSelect, hFraction⟩ :=
    hSelect υ ⟨hClassPres σ υ hrunClass hContext, hCode⟩
  have hPreRun := hrunClass.seq hrunSelect
  have hTargetθ : Represents target current θ := by
    rcases hTarget with ⟨hs, hn, hd⟩
    exact ⟨(hPreRun.frame_arr _ hTargetSign).trans hs,
      (hPreRun.frame_arr _ hTargetNum).trans hn,
      (hPreRun.frame_arr _ hTargetDen).trans hd⟩
  have hCursorθ : θ.vars "build.i" = i :=
    (hPreRun.frame_var _ hCursorFrame).trans hCursor
  let ρ := θ.setVar "vec.i" i
  have hAssignIndex : Run B
      (.assign "vec.i" (.var "build.i")) θ ρ 2 := by
    simpa [ρ, Expr.size, hCursorθ] using
      Run.assign
        (evalB_var (B := B) (σ := θ)
          (x := "build.i")
          (hCursorθ ▸ (by omega : i < B)))
  have hTargetρ : Represents target current ρ := by
    simpa [ρ, Represents] using hTargetθ
  obtain ⟨ξ, hrunStore, hStored⟩ :=
    (storeReduced_spec B target current data[i] i
      hCurrent hB (by omega)
      (hDatum.1.trans_lt hHeightB)
      (hDatum.2.trans_lt hHeightB))
      ρ ⟨hTargetρ, by simp [ρ], by
        simpa [ρ, FractionOutput, Env.setVar] using hFraction⟩
  let τ := ξ.setVar "build.i" (i + 1)
  have hBuildξ : ξ.vars "build.i" = i :=
    (hrunStore.frame_var _ (by simp [storeReduced, Com.wvars])).trans
      ((hAssignIndex.frame_var _ (by decide)).trans
        hCursorθ)
  have hReadBuild : (Expr.var "build.i").evalB B ξ = some i := by
    simpa only [hBuildξ] using
      (evalB_var (B := B) (σ := ξ) (x := "build.i")
        (hBuildξ ▸ (by omega : i < B)))
  have hAddBuild :
      (Expr.add (.var "build.i") (.lit 1)).evalB B ξ = some (i + 1) :=
    evalB_bin (op := .add) hReadBuild (evalB_lit hB) hiB
  have hIncrement : Run B
      (.assign "build.i"
        (.add (.var "build.i") (.lit 1)))
      ξ τ 4 := by
    simpa only [τ, Expr.size] using
      (Run.assign (x := "build.i") hAddBuild)
  have hRun : Run B (entryBody classify target) σ τ
      (Kc + 119) := by
    simpa [entryBody, Nat.add_assoc] using
      hrunClass.seq (hrunSelect.seq (hAssignIndex.seq
        (hrunStore.seq hIncrement)))
  have hContextτ := hBodyPres σ τ hRun hContext
  refine ⟨τ, hRun, ?_, ?_, ?_, hContextτ⟩
  · simpa [τ, Represents] using hStored
  · simp [τ]
  · exact (hRun.frame_var "build.count"
      hCountFrame).trans hCount

end ExactLPFlatProducer
end FairDivision.FE.Hardness
