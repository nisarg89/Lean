import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagCellRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCategoryPrefixArray
import Mathlib.Tactic

/-!
# One public source-table tag store

The canonical rational arrays supply the current source cell. The
fixed finite classifier stores its category in the exact row-major
tag prefix and increments the scan cursor.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceTagStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open ExpandedSourceTagCellRAM

/-- Classify, store, and advance one source-market entry. -/
def storeNextSourceTag : Com :=
  .seq classifyCurrent
    (.seq (.store "source.tags"
      (.var "vec.i") (.var "copy.tag"))
      (.assign "vec.i"
        (.add (.var "vec.i") (.lit 1))))

/-- A single physical step extends the exact finite-tag prefix. -/
theorem storeNextSourceTag_spec
    (B : ℕ) (qs : List ℚ) (i : ℕ)
    (hi : i < qs.length) (hNB : qs.length < B)
    (hthreeB : 2 < B)
    (hnumBound : ∀ q ∈ qs, q.num.natAbs < B)
    (hdenBound : ∀ q ∈ qs, q.den < B)
    (hpromise : ∀ q ∈ qs,
      q = 0 ∨ q = 1 / 2 ∨ q = 1) :
    let target := qs.map expandedEntryCategory
    Spec B
      (fun σ =>
        Represents "fe.v" qs σ ∧
        σ.arrs "source.tags" =
          categoryPrefixArray target i ∧
        σ.vars "vec.i" = i)
      storeNextSourceTag
      (fun σ τ =>
        Represents "fe.v" qs τ ∧
        τ.arrs "source.tags" =
          categoryPrefixArray target (i + 1) ∧
        τ.vars "vec.i" = i + 1 ∧
        τ.out = σ.out)
      34 := by
  dsimp
  intro σ ⟨hrep, hprefix, hidx⟩
  let target := qs.map expandedEntryCategory
  have hiB : i < B := hi.trans hNB
  have hqi : qs[i] ∈ qs := List.getElem_mem hi
  have hnumB := hnumBound qs[i] hqi
  have hdenB := hdenBound qs[i] hqi
  have htagBound : expandedEntryCategory qs[i] ≤ 2 :=
    expandedEntryCategory_le_two qs[i]
  have htagB : expandedEntryCategory qs[i] < B := by omega
  obtain ⟨θ, hrClass, htag, harrClass,
    hidxθ, houtClass⟩ :=
    (classifyCurrent_spec B qs i hi hiB hthreeB
      hnumB hdenB (hpromise qs[i] hqi))
      σ ⟨hrep, hidx⟩
  have hrepθ : Represents "fe.v" qs θ := by
    simpa [Represents, harrClass] using hrep
  have htargetLen : target.length = qs.length := by
    simp [target]
  have hiTarget : i < target.length := by
    simpa [htargetLen] using hi
  have htarget : target[i] =
      expandedEntryCategory qs[i] := by
    simp [target]
  have hprefixθ : θ.arrs "source.tags" =
      categoryPrefixArray target i := by
    rw [harrClass]
    exact hprefix
  have hidxEval : (Expr.var "vec.i").evalB B θ =
      some i := by
    simpa only [hidxθ] using
      (evalB_var (B := B) (σ := θ) (x := "vec.i")
        (by simpa only [hidxθ] using hiB))
  have htagEval : (Expr.var "copy.tag").evalB B θ =
      some target[i] := by
    have htagθ : θ.vars "copy.tag" = target[i] :=
      htag.trans htarget.symm
    simpa only [htagθ] using
      (evalB_var (B := B) (σ := θ) (x := "copy.tag")
        (by simpa only [htagθ, htarget] using htagB))
  let κ := θ.setArr "source.tags" i target[i]
  have hrStore : Run B
      (.store "source.tags"
        (.var "vec.i") (.var "copy.tag"))
      θ κ 3 := by
    have harrayIdx : i <
        (θ.arrs "source.tags").length := by
      rw [hprefixθ, categoryPrefixArray_length]
      exact hiTarget
    simpa [κ, Expr.size] using
      Run.store hidxEval htagEval harrayIdx
  have hrepκ : Represents "fe.v" qs κ := by
    simpa [κ, Represents, Env.setArr] using hrepθ
  have hprefixκ : κ.arrs "source.tags" =
      categoryPrefixArray target (i + 1) := by
    simp [κ, hprefixθ,
      categoryPrefixArray_step target i hiTarget]
  have hidxκ : κ.vars "vec.i" = i := by
    simpa [κ] using hidxθ
  have hnextB : i + 1 < B := by omega
  have hnextEval :
      (Expr.add (.var "vec.i") (.lit 1)).evalB B κ =
        some (i + 1) := by
    have hiEval : (Expr.var "vec.i").evalB B κ =
        some i := by
      simpa only [hidxκ] using
        (evalB_var (B := B) (σ := κ) (x := "vec.i")
          (by simpa only [hidxκ] using hiB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEval
        (evalB_lit (by omega : 1 < B)) hnextB)
  let τ := κ.setVar "vec.i" (i + 1)
  have hrInc : Run B
      (.assign "vec.i"
        (.add (.var "vec.i") (.lit 1)))
      κ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hnextEval
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [storeNextSourceTag] using
      hrClass.seq (hrStore.seq hrInc)
  · simpa [τ, Represents, Env.setVar] using hrepκ
  · simpa [τ] using hprefixκ
  · simp [τ]
  · simp [τ, κ, houtClass]

end ExpandedSourceTagStoreRAM
end FairDivision.FE.Hardness
