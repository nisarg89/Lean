import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedFlatCursorRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedPhysicalCellTagRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCategoryPrefixArray
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericCategoryLists
import Mathlib.Tactic

/-!
# One counted physical category-array store

A flat cursor is decoded to a physical row and item. The fixed copied
cell program computes its finite category, a single store writes the
category to the target array, and the cursor advances. The prefix
invariant makes the eventual full array equality independent of the
writer's internal temporary registers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedCategoryCellStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- One fixed physical category-array cell. -/
def storeNextCategory : Com :=
  .seq ExpandedFlatCursorRAM.decodeCursor
    (.seq ExpandedPhysicalCellTagRAM.computePhysicalTag
      (.seq (.store "copy.tags"
          (.var "copy.i") (.var "copy.tag"))
        (.assign "copy.i"
          (.add (.var "copy.i") (.lit 1)))))

/-- A single step extends the exact category prefix by one cell. -/
theorem storeNextCategory_spec
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (B j : ℕ)
    (hAB : expandedAgentCount n k T < B)
    (hMB : expandedAgentCount n k T * Q < B)
    (hNB : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B)
    (hQB : Q < B)
    (hnB : n < B) (hkB : k < B)
    (hTB : T < B) (hcountB : n * n < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hgoodLimitB :
      n * k + universalGoodCount n k d < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hthreeB : 2 < B)
    (hj : j < expandedAgentCount n k T *
      (expandedAgentCount n k T * Q)) :
    let target := expandedNumericPhysicalCategoryList (n := n)
      (k := k) (T := T) (d := d) (Q := Q)
      hT (sourceTagArrayWords sourceTag)
    Spec B
      (fun σ =>
        σ.arrs "source.tags" =
          sourceTagArrayWords sourceTag ∧
        σ.arrs "copy.tags" =
          categoryPrefixArray target j ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.Q" = Q ∧
        σ.vars "copy.i" = j ∧
        σ.vars "table.cols" =
          expandedAgentCount n k T * Q ∧
        σ.vars "copy.originals" = n * k ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.goodLimit" =
          n * k + universalGoodCount n k d ∧
        σ.vars "copy.interpLen" = 2 * T - 1)
      storeNextCategory
      (fun σ τ =>
        τ.arrs "source.tags" =
          sourceTagArrayWords sourceTag ∧
        τ.arrs "copy.tags" =
          categoryPrefixArray target (j + 1) ∧
        τ.vars "copy.i" = j + 1 ∧
        τ.out = σ.out)
      85 := by
  dsimp
  intro σ ⟨hsourceArray, hprefix, hnreg,
    hkreg, hTreg, hQreg, hireg, hcolsReg,
    horiginalsReg, htwiceReg,
    hgoodLimitReg, hlenReg⟩
  let A := expandedAgentCount n k T
  let M := A * Q
  let N := A * M
  let target := expandedNumericPhysicalCategoryList (n := n)
    (k := k) (T := T) (d := d) (Q := Q)
    hT (sourceTagArrayWords sourceTag)
  let p : Fin A × Fin M :=
    finProdFinEquiv.symm (⟨j, hj⟩ : Fin N)
  have hjB : j < B := hj.trans hNB
  have hrowIndex : j / M = p.1.val := by
    simp [p, N, M, finProdFinEquiv]
  have hitemIndex : j % M = p.2.val := by
    simp [p, N, M, finProdFinEquiv]
  obtain ⟨υ, hrDecode, hrowDecoded,
    hitemDecoded, harrDecode, houtDecode⟩ :=
    (ExpandedFlatCursorRAM.decodeCursor_spec
      B j M hjB hMB)
      σ ⟨hireg, hcolsReg⟩
  have hυSourceArray : υ.arrs "source.tags" =
      sourceTagArrayWords sourceTag := by
    rw [harrDecode]
    exact hsourceArray
  have hυn : υ.vars "copy.n" = n := by
    rw [hrDecode.frame_var "copy.n" (by decide)]
    exact hnreg
  have hυk : υ.vars "copy.k" = k := by
    rw [hrDecode.frame_var "copy.k" (by decide)]
    exact hkreg
  have hυT : υ.vars "copy.T" = T := by
    rw [hrDecode.frame_var "copy.T" (by decide)]
    exact hTreg
  have hυQ : υ.vars "copy.Q" = Q := by
    rw [hrDecode.frame_var "copy.Q" (by decide)]
    exact hQreg
  have hυRow : υ.vars "copy.row" = p.1.val := by
    simpa [hrowIndex] using hrowDecoded
  have hυItem : υ.vars "copy.z" = p.2.val := by
    simpa [hitemIndex] using hitemDecoded
  have hυOriginals : υ.vars "copy.originals" =
      n * k := by
    rw [hrDecode.frame_var "copy.originals" (by decide)]
    exact horiginalsReg
  have hυTwice : υ.vars "copy.twice" =
      2 * (n * k) := by
    rw [hrDecode.frame_var "copy.twice" (by decide)]
    exact htwiceReg
  have hυGoodLimit : υ.vars "copy.goodLimit" =
      n * k + universalGoodCount n k d := by
    rw [hrDecode.frame_var "copy.goodLimit" (by decide)]
    exact hgoodLimitReg
  have hυLen : υ.vars "copy.interpLen" =
      2 * T - 1 := by
    rw [hrDecode.frame_var "copy.interpLen" (by decide)]
    exact hlenReg
  obtain ⟨θ, hrTag, htagValue,
    harrTag, houtTag⟩ :=
    (ExpandedPhysicalCellTagRAM.computePhysicalTag_spec
      hT hk hQ sourceTag htag p.1 p.2 B
      hAB hMB hQB hnB hkB hTB hcountB
      horiginalsB htwiceB hgoodLimitB
      hinterpLenB hthreeB)
      υ ⟨hυSourceArray, hυn, hυk,
        hυT, hυRow, hυItem, hυQ,
        hυOriginals, hυTwice,
        hυGoodLimit, hυLen⟩
  have hθi : θ.vars "copy.i" = j := by
    rw [hrTag.frame_var "copy.i" (by decide),
      hrDecode.frame_var "copy.i" (by decide)]
    exact hireg
  have hθTags : θ.arrs "copy.tags" =
      categoryPrefixArray target j := by
    rw [harrTag, harrDecode]
    exact hprefix
  have hθSource : θ.arrs "source.tags" =
      sourceTagArrayWords sourceTag := by
    rw [harrTag, harrDecode]
    exact hsourceArray
  have htargetLen : target.length = N := by
    exact expandedNumericPhysicalCategoryList_length
      hT (sourceTagArrayWords sourceTag)
  have hjTarget : j < target.length := by
    simpa [htargetLen, N, M, A] using hj
  have htargetValue : target[j] =
      expandedNumericPhysicalCategory n k T d Q hT
        (sourceTagArrayWords sourceTag)
        p.1.val p.2.val := by
    have hget := expandedNumericPhysicalCategoryList_get (d := d)
      hT (sourceTagArrayWords sourceTag) j hj
    simpa [target, hrowIndex, hitemIndex, M, A]
      using hget
  have htagTarget : θ.vars "copy.tag" =
      target[j] := by
    rw [htagValue]
    exact htargetValue.symm
  have htargetBound : target[j] ≤ 2 := by
    rw [htargetValue]
    have hnamed := expandedNumericPhysicalCategory_named (d := d)
      hT hk hQ sourceTag p.1 p.2
    rw [hnamed]
    let a := (expandedAgentCode n k T).symm p.1
    let g := (expandedGoodCode n k T d).symm
      ((finProdFinEquiv.symm p.2).1)
    have hbridge := expandedNamedCategory_eq_numeric
      hT sourceTag a g
    rw [← hbridge]
    exact expandedNamedCategory_le_two sourceTag htag a g
  have htagB : target[j] < B := by omega
  have hidxEval : (Expr.var "copy.i").evalB B θ =
      some j := by
    simpa only [hθi] using
      (evalB_var (B := B) (σ := θ) (x := "copy.i")
        (by simpa only [hθi] using hjB))
  have htagEval : (Expr.var "copy.tag").evalB B θ =
      some target[j] := by
    simpa only [htagTarget] using
      (evalB_var (B := B) (σ := θ) (x := "copy.tag")
        (by simpa only [htagTarget] using htagB))
  let κ := θ.setArr "copy.tags" j target[j]
  have hrStore : Run B
      (.store "copy.tags"
        (.var "copy.i") (.var "copy.tag"))
      θ κ 3 := by
    have hidx : j < (θ.arrs "copy.tags").length := by
      rw [hθTags, categoryPrefixArray_length]
      exact hjTarget
    simpa [κ, Expr.size] using
      Run.store hidxEval htagEval hidx
  have hκTags : κ.arrs "copy.tags" =
      categoryPrefixArray target (j + 1) := by
    simp [κ, hθTags,
      categoryPrefixArray_step target j hjTarget]
  have hκSource : κ.arrs "source.tags" =
      sourceTagArrayWords sourceTag := by
    simpa [κ] using hθSource
  have hκi : κ.vars "copy.i" = j := by
    simpa [κ] using hθi
  have hnextB : j + 1 < B := by omega
  have hnextEval :
      (Expr.add (.var "copy.i") (.lit 1)).evalB B κ =
        some (j + 1) := by
    have hiEval : (Expr.var "copy.i").evalB B κ =
        some j := by
      simpa only [hκi] using
        (evalB_var (B := B) (σ := κ) (x := "copy.i")
          (by simpa only [hκi] using hjB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEval
        (evalB_lit (by omega : 1 < B)) hnextB)
  let τ := κ.setVar "copy.i" (j + 1)
  have hrInc : Run B
      (.assign "copy.i"
        (.add (.var "copy.i") (.lit 1)))
      κ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hnextEval
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [storeNextCategory] using
      hrDecode.seq (hrTag.seq (hrStore.seq hrInc))
  · simpa [τ] using hκSource
  · simpa [τ] using hκTags
  · simp [τ]
  · simp [τ, κ, houtTag, houtDecode]

end ExpandedCategoryCellStoreRAM
end FairDivision.FE.Hardness
