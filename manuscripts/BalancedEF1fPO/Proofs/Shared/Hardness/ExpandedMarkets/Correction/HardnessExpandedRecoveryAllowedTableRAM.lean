import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalBudgetCompletion
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPAllowedArray
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Lax109476Proofs.RamZeroArray
import Lax109476Proofs.RationalArithmeticBounds
import Lax808846Proofs.Lib.Fill
import Lax808846Proofs.Tactic
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Produce the shared physical allowed-edge table

For the restricted nonnegative source market, an edge is allowed when
its source price is zero or its source utility is positive.  Canonical
rational numerator fields decide both tests.  The array pass is the
existing generic natural-array fill operation, with this manuscript's
one-cell classifier in front of it.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryAllowedTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- Target natural word at any flat position; out-of-range values are zero. -/
def targetWord {n : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (t : ℕ) : ℕ :=
  (SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q)).getD t 0

theorem targetWord_at {n : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (t : Fin (n * n)) :
    targetWord u q t.val =
      if sourceAllowedBool u q
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 then 1 else 0 := by
  simp [targetWord, SupportCorrectionLP.allowedWordArray,
    List.getD_eq_getElem?_getD]

theorem targetWord_bound {n : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (t : ℕ) (ht : t < n * n) : targetWord u q t < 2 := by
  have h := targetWord_at u q (⟨t, ht⟩ : Fin (n * n))
  rw [h]
  split_ifs <;> omega

theorem targetWord_array {n : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ) :
    arrOf (n * n) (targetWord u q) =
      SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q) := by
  apply List.ext_getElem
  · simp [SupportCorrectionLP.allowedWordArray_length]
  · intro i hi hj
    simp [arrOf, targetWord, List.getD_eq_getElem?_getD, hj]

/-- Read-only source context for the allowed-table pass. -/
def Context {n : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (σ : Env) : Prop :=
  Represents "fe.source.u" (RationalMatrixRows.flat u) σ ∧
  Represents "fe.recovery.q" (List.ofFn q) σ ∧
  σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n

/-- Division and subtraction obtain the current good index without a
size-dependent branch table. -/
def classifyAllowedEntry : Com :=
  .seq (.assign "fe.allowed.row"
    (.div (.var "fe.allowed.i") (.var "fe.n")))
    (.seq (.assign "fe.allowed.good"
      (.sub (.var "fe.allowed.i")
        (.mul (.var "fe.allowed.row") (.var "fe.n"))))
      (.seq (.assign "fe.allowed.qnum"
        (.get "fe.recovery.q.n" (.var "fe.allowed.good")))
        (.seq (.assign "fe.allowed.unum"
          (.get "fe.source.u.n" (.var "fe.allowed.i")))
          (.ite (.eq (.var "fe.allowed.qnum") (.lit 0))
            (.assign "fe.allowed.bit" (.lit 1))
            (.ite (.eq (.var "fe.allowed.unum") (.lit 0))
              (.assign "fe.allowed.bit" (.lit 0))
              (.assign "fe.allowed.bit" (.lit 1)))))))

/-- The one-cell classifier uses only the canonical numerator-zero
lemma already supplied by Mathlib. -/
theorem classifyAllowedEntry_spec {n HU HQ : ℕ}
    (hn : 0 < n) (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (B : ℕ) (hB : 1 < B) (hDim : n * n + n + 1 < B)
    (hUB : HU < B) (hqB : HQ < B)
    (hu : ∀ i g, Height (u i g) HU)
    (hq : ∀ g, Height (q g) HQ)
    (t : Fin (n * n)) :
    Spec B
      (fun σ => Context u q σ ∧ σ.vars "fe.allowed.i" = t.val)
      classifyAllowedEntry
      (fun _ τ => τ.vars "fe.allowed.bit" = targetWord u q t.val) 40 := by
  let ig := finProdFinEquiv.symm t
  have hGood : ig.2.val = t.val % n := by simp [ig]
  have hUZero : (u ig.1 ig.2).num.natAbs = 0 ↔ u ig.1 ig.2 = 0 := by
    simp only [Int.natAbs_eq_zero, Rat.num_eq_zero]
  have hQZero : (q ig.2).num.natAbs = 0 ↔ q ig.2 = 0 := by
    simp only [Int.natAbs_eq_zero, Rat.num_eq_zero]
  have hPositive : 0 < u ig.1 ig.2 ↔ u ig.1 ig.2 ≠ 0 := by
    constructor
    · exact ne_of_gt
    · intro hne
      by_contra hnot
      exact hne (le_antisymm (le_of_not_gt hnot) (hu0 ig.1 ig.2))
  have htB : t.val < B := by omega
  have hnB : n < B := by omega
  have hQuotWidth : t.val / n < B := (Nat.div_le_self _ _).trans_lt htB
  have hProdWidth : t.val / n * n < B := (Nat.div_mul_le_self _ _).trans_lt htB
  have hRemWidth : t.val - t.val / n * n < B := (Nat.sub_le _ _).trans_lt htB
  have hRem : t.val - t.val / n * n = ig.2.val := by
    rw [hGood]
    simpa only [Nat.mul_comm (t.val / n) n] using
      (Nat.mod_eq_sub_mul_div (x := t.val) (k := n)).symm
  have hUBitWidth := (hu ig.1 ig.2).1.trans_lt hUB
  have hQBitWidth := (hq ig.2).1.trans_lt hqB
  intro σ ⟨⟨hU, hQ, hnσ, _⟩, hCursor⟩
  have evalRegister {δ : Env} {x : String} {v : ℕ} (h : δ.vars x = v) (hv : v < B) :
      (Expr.var x).evalB B δ = some v :=
    evalB_var_iff.mpr ⟨h.symm, h ▸ hv⟩
  have hURead : (σ.arrs ("fe.source.u" ++ ".n"))[t.val]? =
      some (u ig.1 ig.2).num.natAbs := by
    rw [hU.2.1]
    simp [RationalMatrixRows.flat, ig, t.isLt]
  have hQRead : (σ.arrs ("fe.recovery.q" ++ ".n"))[ig.2.val]? =
      some (q ig.2).num.natAbs := by
    rw [hQ.2.1]
    simp
  let rowState := σ.setVar "fe.allowed.row" (t.val / n)
  have hRowRun : Run B (.assign "fe.allowed.row"
      (.div (.var "fe.allowed.i") (.var "fe.n"))) σ rowState 4 := by
    apply Run.assign
    exact evalB_bin (op := .div) (evalRegister hCursor htB) (evalRegister hnσ hnB) hQuotWidth
  have hIndexRow : rowState.vars "fe.allowed.i" = t.val := by simpa [rowState] using hCursor
  have hNRow : rowState.vars "fe.n" = n := by simpa [rowState] using hnσ
  have hProd : (Expr.mul (.var "fe.allowed.row") (.var "fe.n")).evalB B rowState =
      some (t.val / n * n) := by
    exact evalB_bin (op := .mul) (evalRegister (by simp [rowState]) hQuotWidth)
      (evalRegister hNRow hnB) hProdWidth
  let goodState := rowState.setVar "fe.allowed.good" ig.2.val
  have hGoodRun : Run B (.assign "fe.allowed.good" (.sub (.var "fe.allowed.i")
      (.mul (.var "fe.allowed.row") (.var "fe.n")))) rowState goodState 6 := by
    apply Run.assign
    simpa only [Bop.apply_sub, hRem] using
      (evalB_bin (op := .sub) (evalRegister hIndexRow htB) hProd hRemWidth)
  let priceState := goodState.setVar "fe.allowed.qnum" (q ig.2).num.natAbs
  have hGoodB : ig.2.val < B := ig.2.isLt.trans hnB
  have hPriceRun : Run B (.assign "fe.allowed.qnum"
      (.get "fe.recovery.q.n" (.var "fe.allowed.good"))) goodState priceState 3 := by
    apply Run.assign
    exact evalB_get (evalRegister (by simp [goodState]) hGoodB) hQRead hQBitWidth
  let utilState := priceState.setVar "fe.allowed.unum" (u ig.1 ig.2).num.natAbs
  have hIndexPrice : priceState.vars "fe.allowed.i" = t.val := by
    simpa [priceState, goodState, rowState] using hCursor
  have hUtilRun : Run B (.assign "fe.allowed.unum"
      (.get "fe.source.u.n" (.var "fe.allowed.i"))) priceState utilState 3 := by
    apply Run.assign
    exact evalB_get (evalRegister hIndexPrice htB) hURead hUBitWidth
  let qTest := Cond.eq (.var "fe.allowed.qnum") (.lit 0)
  let uTest := Cond.eq (.var "fe.allowed.unum") (.lit 0)
  let one := Com.assign "fe.allowed.bit" (.lit 1)
  let zero := Com.assign "fe.allowed.bit" (.lit 0)
  let tail := Com.ite qTest one (Com.ite uTest zero one)
  let outOne := utilState.setVar "fe.allowed.bit" 1
  let outZero := utilState.setVar "fe.allowed.bit" 0
  have hOne : Run B one utilState outOne 2 := Run.assign (evalB_lit hB)
  have hZero : Run B zero utilState outZero 2 := Run.assign (evalB_lit (by omega))
  have hTestQ : qTest.evalB B utilState = some ((q ig.2).num.natAbs == 0) := by
    exact evalB_condEq (evalRegister (by simp [utilState, priceState]) hQBitWidth)
      (evalB_lit (by omega))
  have hTestU : uTest.evalB B utilState = some ((u ig.1 ig.2).num.natAbs == 0) := by
    exact evalB_condEq (evalRegister (by simp [utilState]) hUBitWidth) (evalB_lit (by omega))
  have hTarget : targetWord u q t.val =
      (if sourceAllowedBool u q ig.1 ig.2 then 1 else 0) := targetWord_at u q t
  have hTail : ∃ τ, Run B tail utilState τ 10 ∧ τ.vars "fe.allowed.bit" = targetWord u q t.val := by
    by_cases hqzero : (q ig.2).num.natAbs = 0
    · have hTrue : qTest.evalB B utilState = some true := by simpa [hqzero] using hTestQ
      refine ⟨outOne, (Run.ite_true hTrue hOne).mono (by decide), ?_⟩
      have hAllow := (sourceAllowedBool_iff u q ig.1 ig.2).2 (Or.inl (hQZero.mp hqzero))
      simp only [outOne, vars_setVar, String.reduceEq, ite_true, hTarget, ite_eq_left hAllow]
    · have hFalse : qTest.evalB B utilState = some false := by
        simpa only [beq_false_of_ne hqzero] using hTestQ
      have hqne : q ig.2 ≠ 0 := fun h => hqzero (hQZero.mpr h)
      by_cases huzero : (u ig.1 ig.2).num.natAbs = 0
      · have hTrue : uTest.evalB B utilState = some true := by simpa [huzero] using hTestU
        refine ⟨outZero, Run.ite_false hFalse (Run.ite_true hTrue hZero), ?_⟩
        have hDeny : sourceAllowedBool u q ig.1 ig.2 ≠ true := by
          intro h
          rcases (sourceAllowedBool_iff u q ig.1 ig.2).1 h with hq0 | hu0
          · exact hqne hq0
          · exact (hPositive.mp hu0) (hUZero.mp huzero)
        simp only [outZero, vars_setVar, String.reduceEq, ite_true, hTarget, ite_eq_right hDeny]
      · have huFalse : uTest.evalB B utilState = some false := by
          simpa only [beq_false_of_ne huzero] using hTestU
        have hupos : 0 < u ig.1 ig.2 := hPositive.mpr (fun h => huzero (hUZero.mpr h))
        refine ⟨outOne, Run.ite_false hFalse (Run.ite_false huFalse hOne), ?_⟩
        have hAllow := (sourceAllowedBool_iff u q ig.1 ig.2).2 (Or.inr hupos)
        simp only [outOne, vars_setVar, String.reduceEq, ite_true, hTarget, ite_eq_left hAllow]
  obtain ⟨τ, hTailRun, hBit⟩ := hTail
  refine ⟨τ, ?_, hBit⟩
  have hRun := hRowRun.seq (hGoodRun.seq (hPriceRun.seq (hUtilRun.seq hTailRun)))
  exact hRun.mono (by decide)

/-- The generic fill relation owns all partial-array bookkeeping. -/
def Invariant {n : ℕ}
    (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ) (σ : Env) : Prop :=
  Lib.Fill.Below "fe.allowed" "fe.allowed.i" (n * n) (targetWord u q) σ ∧
  Context u q σ

def allowedStep : Com :=
  .seq classifyAllowedEntry
    (Lib.Fill.put "fe.allowed" "fe.allowed.i" (.var "fe.allowed.bit"))

def buildAllowedTable : Com :=
  .seq (.assign "fe.allowed.i" (.lit 0))
    (.while (.lt (.var "fe.allowed.i") (.var "fe.n2")) allowedStep)

theorem allowedStep_spec {n HU HQ : ℕ}
    (hn : 0 < n) (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (B : ℕ) (hB : 1 < B) (hDim : n * n + n + 1 < B)
    (hUB : HU < B) (hqB : HQ < B)
    (hu : ∀ i g, Height (u i g) HU)
    (hq : ∀ g, Height (q g) HQ) :
    Spec B
      (fun σ => Invariant u q σ ∧ σ.vars "fe.allowed.i" < n * n)
      allowedStep
      (fun σ τ => Invariant u q τ ∧
        τ.vars "fe.allowed.i" = σ.vars "fe.allowed.i" + 1) 47 := by
  intro σ ⟨⟨hFill, hContext⟩, hLt⟩
  let t : Fin (n * n) := ⟨σ.vars "fe.allowed.i", hLt⟩
  obtain ⟨υ, hClass, hBit⟩ :=
    (classifyAllowedEntry_spec hn u q hu0 B hB hDim hUB hqB hu hq t)
      σ ⟨hContext, rfl⟩
  have hCursorυ : υ.vars "fe.allowed.i" = t.val :=
    (hClass.frame_var _ (by decide)).trans rfl
  have hFillυ := hFill.of_eq
    (hClass.frame_arr "fe.allowed" (by decide))
    (hClass.frame_var "fe.allowed.i" (by decide))
  have hPut := Lib.Fill.put_spec B (n * n)
    "fe.allowed" "fe.allowed.i" (.var "fe.allowed.bit") (targetWord u q)
    (fun ρ => Lib.Fill.Below "fe.allowed" "fe.allowed.i" (n * n)
        (targetWord u q) ρ ∧ ρ.vars "fe.allowed.i" < n * n ∧
        ρ.vars "fe.allowed.bit" = targetWord u q (ρ.vars "fe.allowed.i"))
    (by intro ρ h; exact ⟨h.1, h.2.1⟩)
    (by omega)
    (by
      intro ρ h
      exact evalB_var_iff.mpr ⟨h.2.2.symm, by
        rw [h.2.2]
        have hWord := targetWord_bound u q _ h.2.1
        omega⟩)
  obtain ⟨τ, hStore, hFillτ, hCursorτ⟩ :=
    hPut υ ⟨hFillυ, by rw [hCursorυ]; exact t.isLt,
      by simpa [hCursorυ] using hBit⟩
  have hRun : Run B allowedStep σ τ 47 := by
    simpa [allowedStep, Expr.size] using hClass.seq hStore
  have hContextτ : Context u q τ := by
    rcases hContext with ⟨hU, hQ, hnσ, hn2σ⟩
    rcases hU with ⟨hus, hun, hud⟩
    rcases hQ with ⟨hqs, hqn, hqd⟩
    exact ⟨⟨(hRun.frame_arr _ (by decide)).trans hus,
      (hRun.frame_arr _ (by decide)).trans hun,
      (hRun.frame_arr _ (by decide)).trans hud⟩,
      ⟨(hRun.frame_arr _ (by decide)).trans hqs,
      (hRun.frame_arr _ (by decide)).trans hqn,
      (hRun.frame_arr _ (by decide)).trans hqd⟩,
      (hRun.frame_var _ (by decide)).trans hnσ,
      (hRun.frame_var _ (by decide)).trans hn2σ⟩
  exact ⟨τ, hRun, ⟨hFillτ, hContextτ⟩,
    by simpa [hCursorυ, t] using hCursorτ⟩

/-- Produce the exact table consumed by both recovery LP classifiers. -/
theorem buildAllowedTable_spec {n HU HQ : ℕ}
    (hn : 0 < n) (u : Fin n → Fin n → ℚ) (q : Fin n → ℚ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (B : ℕ) (hB : 1 < B) (hDim : n * n + n + 1 < B)
    (hUB : HU < B) (hqB : HQ < B)
    (hu : ∀ i g, Height (u i g) HU)
    (hq : ∀ g, Height (q g) HQ) :
    Spec B
      (fun σ => Context u q σ ∧ (σ.arrs "fe.allowed").length = n * n)
      buildAllowedTable
      (fun _ τ => τ.arrs "fe.allowed" =
          SupportCorrectionLP.allowedWordArray (sourceAllowedBool u q) ∧
        Context u q τ)
      ((47 + 4) * (n * n) + 6) := by
  have hLoop := Spec.forRangeZero "fe.allowed.i" "fe.n2"
    (Invariant u q) (n * n) 47 (by omega : n * n < B)
    (fun _ h => h.1.le) (fun _ h => h.2.2.2.2)
    (allowedStep_spec hn u q hu0 B hB hDim hUB hqB hu hq)
  refine (hLoop.pre ?_).post ?_
  · intro σ ⟨hContext, hLength⟩
    obtain ⟨g, hg⟩ := Lax109476Proofs.RamZeroArray.exists_arrOf _ _ hLength
    exact ⟨Lib.Fill.below_zero (by simpa using hg) (by simp),
      by simpa [Context, Represents] using hContext⟩
  · intro σ τ _ ⟨hInv, hCursor⟩
    obtain ⟨g, hArray, hValues⟩ := hInv.1.done hCursor
    have hExact : τ.arrs "fe.allowed" = arrOf (n * n) (targetWord u q) := by
      rw [hArray]
      exact arrOf_congr hValues
    exact ⟨hExact.trans (targetWord_array u q), hInv.2⟩

end RecoveryAllowedTableRAM
end FairDivision.FE.Hardness
