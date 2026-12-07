import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryOptimalReplyRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPIndex
import Lax109476Proofs.RamRowCopy
import Mathlib.Tactic

/-!
# Extract the three common-gain dual row banks

The parsed optimal payload contains its complete primal block followed
by the dual. The latter has the manuscript's row-potential, good-price,
and welfare-weight banks, in that order. Three calls to the imported
slice-copy routine materialize these exact banks in named arrays.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open FairDivision.Optimization
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds

/-- Any consecutive dual bank is a physical slice of the parsed payload. -/
theorem optimalPayload_dual_slice {r s A : ℕ}
    (x : Fin s → ℚ) (dual : Fin r → ℚ)
    (offset : ℕ) (v : Fin A → ℚ)
    (hOffset : offset + A ≤ r)
    (hv : ∀ i : Fin A, dual ⟨offset + i.val, by omega⟩ = v i)
    (σ : Env)
    (hRep : Represents "fe.common.reply"
      (List.ofFn (flatOptimalPayload x dual)) σ) :
    Slice "fe.common.reply" (List.ofFn v) (s + offset) σ := by
  have hSlice := slice_of_sublist "fe.common.reply"
    (List.ofFn (flatOptimalPayload x dual)) (s + offset) A σ hRep
    (by simp; omega)
  have hBank :
      ((List.ofFn (flatOptimalPayload x dual)).drop (s + offset)).take A =
        List.ofFn v := by
    apply List.ext_getElem
    · simp
      omega
    · intro i hi hj
      have hiA : i < A := by simpa using hj
      have hIndex :
          (⟨s + offset + i, by omega⟩ : Fin (s + r)) =
            Fin.natAdd s (⟨offset + i, by omega⟩ : Fin r) := by
        apply Fin.ext
        simp
        omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        hIndex, flatOptimalPayload, Fin.addCases_right]
      exact hv ⟨i, hiA⟩
  simpa only [hBank] using hSlice

/-- Fixed command extracting potentials, raw solver prices, and weights. -/
def copyCommonDualBanksRAM : Com :=
  .seq (.assign "vec.n" (.var "fe.a"))
    (.seq (.assign "row.base" (.add (.var "fe.a2") (.lit 2)))
      (.seq (Lax109476Proofs.RamRowCopy.copyRow
        "fe.common.reply" "fe.common.xi")
        (.seq (.assign "row.base"
          (.add (.var "row.base") (.var "fe.a")))
          (.seq (Lax109476Proofs.RamRowCopy.copyRow
            "fe.common.reply" "fe.common.rawprice")
            (.seq (.assign "row.base"
              (.add (.var "row.base") (.var "fe.a")))
              (Lax109476Proofs.RamRowCopy.copyRow
                "fe.common.reply" "fe.common.alpha"))))))

def copyCommonDualBanksCost (A : ℕ) : ℕ :=
  2 + 4 + (77 * A + 24) + 4 + (77 * A + 24) + 4 + (77 * A + 24)

attribute [local simp] copyCommonDualBanksCost Expr.size

/-- The three copied arrays are the exact dual coordinates named in
the manuscript's common-improvement support argument. -/
theorem copyCommonDualBanksRAM_spec {A H : ℕ}
    (x : Fin (Fintype.card (CommonLPVar A)) → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (B : ℕ) (hB : 1 < B)
    (hDim : A * A + 2 + 3 * A + 1 < B) (hHB : H < B)
    (hDual : ∀ r, Height (dual r) H) :
    Spec B
      (fun σ => Represents "fe.common.reply"
          (List.ofFn (flatOptimalPayload x dual)) σ ∧
        (σ.arrs "fe.common.xi.s").length = A ∧
        (σ.arrs "fe.common.xi.n").length = A ∧
        (σ.arrs "fe.common.xi.d").length = A ∧
        (σ.arrs "fe.common.rawprice.s").length = A ∧
        (σ.arrs "fe.common.rawprice.n").length = A ∧
        (σ.arrs "fe.common.rawprice.d").length = A ∧
        (σ.arrs "fe.common.alpha.s").length = A ∧
        (σ.arrs "fe.common.alpha.n").length = A ∧
        (σ.arrs "fe.common.alpha.d").length = A ∧
        σ.vars "fe.a" = A ∧ σ.vars "fe.a2" = A * A)
      copyCommonDualBanksRAM
      (fun _ τ => Represents "fe.common.xi" (List.ofFn (potential dual)) τ ∧
        Represents "fe.common.rawprice" (List.ofFn (price dual)) τ ∧
        Represents "fe.common.alpha" (List.ofFn (weight dual)) τ ∧
        Represents "fe.common.reply"
          (List.ofFn (flatOptimalPayload x dual)) τ ∧
        τ.vars "fe.a" = A ∧ τ.vars "fe.a2" = A * A)
      (copyCommonDualBanksCost A) := by
  have hPotentialAddress (i : Fin A) :
      (⟨i.val, by rw [row_card]; omega⟩ : Fin (Fintype.card (CommonLPRow A))) =
        rowEquiv A (.inl (.inl i)) := by
    apply Fin.ext
    simp [agentRow_index]
  have hPriceAddress (i : Fin A) :
      (⟨A + i.val, by rw [row_card]; omega⟩ : Fin (Fintype.card (CommonLPRow A))) =
        rowEquiv A (.inl (.inr i)) := by
    apply Fin.ext
    simp [goodRow_index]
  have hWeightAddress (i : Fin A) :
      (⟨2 * A + i.val, by rw [row_card]; omega⟩ : Fin (Fintype.card (CommonLPRow A))) =
        rowEquiv A (.inr i) := by
    apply Fin.ext
    simp [gainRow_index]
  have hXi := Lax109476Proofs.RamRowCopy.copyRow_spec
    B A H (A * A + 2) "fe.common.reply" "fe.common.xi" (potential dual)
    hB (by omega) hHB (fun i => hDual _)
    (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])
  have hPrice := Lax109476Proofs.RamRowCopy.copyRow_spec
    B A H (A * A + 2 + A) "fe.common.reply" "fe.common.rawprice" (price dual)
    hB (by omega) hHB (fun i => hDual _)
    (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])
  have hAlpha := Lax109476Proofs.RamRowCopy.copyRow_spec
    B A H (A * A + 2 + 2 * A) "fe.common.reply" "fe.common.alpha" (weight dual)
    hB (by omega) hHB (fun i => hDual _)
    (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])
  intro σ ⟨hReply, hXiS, hXiN, hXiD, hPriceS, hPriceN, hPriceD,
    hAlphaS, hAlphaN, hAlphaD, hA, hA2⟩
  have hXiSlice := optimalPayload_dual_slice x dual 0 (potential dual)
    (by rw [row_card]; omega)
    (by intro i; simp only [Nat.zero_add, hPotentialAddress, potential]) σ hReply
  have hPriceSlice := optimalPayload_dual_slice x dual A (price dual)
    (by rw [row_card]; omega)
    (by intro i; rw [hPriceAddress]; rfl) σ hReply
  have hWeightSlice := optimalPayload_dual_slice x dual (2 * A) (weight dual)
    (by rw [row_card]; omega)
    (by intro i; rw [hWeightAddress]; rfl) σ hReply
  simp only [var_card, Nat.add_zero] at hXiSlice hPriceSlice hWeightSlice
  have hAB : A < B := by omega
  let σ₀ := σ.setVar "vec.n" A
  have hCount : Run B (.assign "vec.n" (.var "fe.a")) σ σ₀ 2 := by
    simpa only [σ₀, Expr.size, hA] using
      (Run.assign (evalB_var (B := B) (σ := σ) (x := "fe.a") (hA ▸ hAB)))
  have hA2σ₀ : σ₀.vars "fe.a2" = A * A := by simpa [σ₀] using hA2
  let σ₁ := σ₀.setVar "row.base" (A * A + 2)
  have hBase : Run B (.assign "row.base" (.add (.var "fe.a2") (.lit 2))) σ₀ σ₁ 4 := by
    simpa only [σ₁, Expr.add_def, Expr.size, hA2σ₀, Bop.apply_add] using
      Run.assign (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := σ₀) (x := "fe.a2") (by rw [hA2σ₀]; omega))
        (evalB_lit (by omega : 2 < B)) (by rw [hA2σ₀, Bop.apply_add]; omega))
  have advance (δ : Env) (base : ℕ) (hb : δ.vars "row.base" = base)
      (hAgent : δ.vars "fe.a" = A) (hWidth : base + A < B) :
      Run B (.assign "row.base" (.add (.var "row.base") (.var "fe.a")))
        δ (δ.setVar "row.base" (base + A)) 4 := by
    simpa only [Expr.add_def, Expr.size, hb, hAgent, Bop.apply_add] using
      Run.assign (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := δ) (x := "row.base") (by rw [hb]; omega))
        (evalB_var (B := B) (σ := δ) (x := "fe.a") (hAgent ▸ hAB))
        (by rw [hb, hAgent, Bop.apply_add]; exact hWidth))
  obtain ⟨υ, hXiRun, hXiArray, _, hCountυ, hBaseυ⟩ := hXi σ₁
    ⟨by simpa [σ₀, σ₁, Slice] using hXiSlice,
      by simpa [σ₀, σ₁] using hXiS, by simpa [σ₀, σ₁] using hXiN,
      by simpa [σ₀, σ₁] using hXiD, by simp [σ₀, σ₁], by simp [σ₁]⟩
  have hPrefixXi := hCount.seq (hBase.seq hXiRun)
  have hAυ : υ.vars "fe.a" = A := (hPrefixXi.frame_var _ (by decide)).trans hA
  let υ₀ := υ.setVar "row.base" (A * A + 2 + A)
  have hStepPrice := advance υ (A * A + 2) hBaseυ hAυ (by omega)
  have hBeforePrice := hPrefixXi.seq hStepPrice
  have hPriceSliceυ : Slice "fe.common.reply" (List.ofFn (price dual)) (A * A + 2 + A) υ₀ := by
    simpa only [υ₀, Slice,
      hBeforePrice.frame_arr ("fe.common.reply" ++ ".s") (by decide),
      hBeforePrice.frame_arr ("fe.common.reply" ++ ".n") (by decide),
      hBeforePrice.frame_arr ("fe.common.reply" ++ ".d") (by decide)] using hPriceSlice
  obtain ⟨θ, hPriceRun, hPriceArray, _, hCountθ, hBaseθ⟩ := hPrice υ₀
    ⟨hPriceSliceυ,
      by rw [hBeforePrice.frame_arr _ (by decide)]; exact hPriceS,
      by rw [hBeforePrice.frame_arr _ (by decide)]; exact hPriceN,
      by rw [hBeforePrice.frame_arr _ (by decide)]; exact hPriceD,
      by simpa [υ₀] using hCountυ, by simp [υ₀]⟩
  have hPrefixPrice := hBeforePrice.seq hPriceRun
  have hAθ : θ.vars "fe.a" = A := (hPrefixPrice.frame_var _ (by decide)).trans hA
  let θ₀ := θ.setVar "row.base" (A * A + 2 + 2 * A)
  have hStepWeight : Run B (.assign "row.base" (.add (.var "row.base") (.var "fe.a"))) θ θ₀ 4 := by
    have hOffset : A * A + 2 + A + A = A * A + 2 + 2 * A := by omega
    simpa only [θ₀, hOffset] using advance θ (A * A + 2 + A) hBaseθ hAθ (by omega)
  have hBeforeWeight := hPrefixPrice.seq hStepWeight
  have hWeightSliceθ : Slice "fe.common.reply" (List.ofFn (weight dual)) (A * A + 2 + 2 * A) θ₀ := by
    simpa only [Slice,
      hBeforeWeight.frame_arr ("fe.common.reply" ++ ".s") (by decide),
      hBeforeWeight.frame_arr ("fe.common.reply" ++ ".n") (by decide),
      hBeforeWeight.frame_arr ("fe.common.reply" ++ ".d") (by decide)] using hWeightSlice
  obtain ⟨τ, hAlphaRun, hAlphaArray, _, _, _⟩ := hAlpha θ₀
    ⟨hWeightSliceθ,
      by rw [hBeforeWeight.frame_arr _ (by decide)]; exact hAlphaS,
      by rw [hBeforeWeight.frame_arr _ (by decide)]; exact hAlphaN,
      by rw [hBeforeWeight.frame_arr _ (by decide)]; exact hAlphaD,
      by simpa [θ₀] using hCountθ, by simp [θ₀]⟩
  have hRun : Run B copyCommonDualBanksRAM σ τ (copyCommonDualBanksCost A) := by
    simpa only [copyCommonDualBanksRAM, copyCommonDualBanksCost, Nat.add_assoc] using
      hCount.seq (hBase.seq (hXiRun.seq (hStepPrice.seq (hPriceRun.seq (hStepWeight.seq hAlphaRun)))))
  refine ⟨τ, hRun, ?_, ?_, hAlphaArray, ?_,
    (hRun.frame_var _ (by decide)).trans hA, (hRun.frame_var _ (by decide)).trans hA2⟩
  · obtain ⟨hs, hn, hd⟩ := hXiArray
    have hAfterXi := hStepPrice.seq (hPriceRun.seq (hStepWeight.seq hAlphaRun))
    exact ⟨(hAfterXi.frame_arr _ (by decide)).trans hs,
      (hAfterXi.frame_arr _ (by decide)).trans hn, (hAfterXi.frame_arr _ (by decide)).trans hd⟩
  · obtain ⟨hs, hn, hd⟩ := hPriceArray
    have hAfterPrice := hStepWeight.seq hAlphaRun
    exact ⟨(hAfterPrice.frame_arr _ (by decide)).trans hs,
      (hAfterPrice.frame_arr _ (by decide)).trans hn, (hAfterPrice.frame_arr _ (by decide)).trans hd⟩
  · obtain ⟨hs, hn, hd⟩ := hReply
    exact ⟨(hRun.frame_arr _ (by decide)).trans hs,
      (hRun.frame_arr _ (by decide)).trans hn, (hRun.frame_arr _ (by decide)).trans hd⟩


end RationalCommonLP
end FairDivision.FE.Hardness
