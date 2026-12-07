import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicRestrictedPairRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLayerWords
import Mathlib.Tactic

/-!
# One bounded physical step of a bitonic comparator layer

The step computes the two numeric endpoints, performs the exact
restriction check, and increments the layer cursor. The cross branch
checks all intermediate subtraction and multiplication results against
the RAM bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicLayerStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackRAM
open StrongSpernerBitonicRestrictedPairRAM
open StrongSpernerBitonicLayerWords

def layerHigh
    (tag half offset i : ℕ) : ℕ :=
  if tag = 2 then offset + i + half
  else offset + (2 * half - 1 - i)

theorem layerCandidate_eq_physical
    (tag level offset i : ℕ) :
    layerCandidate tag level offset i =
      (offset + i,
        layerHigh tag (2 ^ level) offset i) := by
  by_cases h : tag = 2
  · simp [layerCandidate, layerHigh,
      compareCandidate, h]
  · simp [layerCandidate, layerHigh,
      crossCandidate, h]

def layerStepState
    (σ : Env)
    (K cursor tag half offset i : ℕ) : Env :=
  let low := offset + i
  let high := layerHigh tag half offset i
  ((storedPairState
      ((σ.setVar "schedule.low" low).setVar
        "schedule.high" high)
      K cursor low high).setVar
        "schedule.i" (i + 1))

theorem emitLayerBody_run
    (B K cursor tag half offset i : ℕ)
    (σ : Env)
    (hTag : σ.vars "schedule.tag" = tag)
    (hTagValue : tag = 2 ∨ tag = 3)
    (hHalf : σ.vars "schedule.half" = half)
    (hOffset : σ.vars "schedule.offset" = offset)
    (hI : σ.vars "schedule.i" = i)
    (hK : σ.vars "sorter.copy.limit" = K)
    (hCursor : σ.vars "schedule.out" = cursor)
    (hIB : i + 1 < B)
    (hTagB : tag < B)
    (hHalfB : half < B)
    (hOffsetB : offset < B)
    (hKB : K < B)
    (hCursorNextB : cursor + 1 < B)
    (hLowB : offset + i < B)
    (hCompareB : offset + i + half < B)
    (hDoubleB : 2 * half < B)
    (hCrossB :
      offset + (2 * half - 1 - i) < B)
    (hLowLength :
      offset + i < K →
      layerHigh tag half offset i < K →
      cursor <
        (σ.arrs "sorter.schedule.low").length)
    (hHighLength :
      offset + i < K →
      layerHigh tag half offset i < K →
      cursor <
        (σ.arrs "sorter.schedule.high").length) :
    Run B emitLayerBody σ
      (layerStepState σ K cursor tag
        half offset i) 40 := by
  let low := offset + i
  let high := layerHigh tag half offset i
  have evalVar (ρ : Env) (name : String) (value : ℕ)
      (h : ρ.vars name = value) (hv : value < B) :
      (Expr.var name).evalB B ρ = some value := by
    simpa only [h] using
      (evalB_var (B := B) (σ := ρ) (x := name) (by rw [h]; exact hv))
  have eOffset :
      (Expr.var "schedule.offset").evalB B σ =
        some offset := by
    simpa [hOffset] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.offset")
        (by simpa [hOffset] using hOffsetB))
  have eI :
      (Expr.var "schedule.i").evalB B σ =
        some i := by
    simpa [hI] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.i")
        (by simpa [hI] using
          (lt_trans (Nat.lt_succ_self i)
            hIB)))
  have eLow :
      (Expr.add (.var "schedule.offset")
        (.var "schedule.i")).evalB B σ =
          some low := by
    simpa [low, Bop.apply_add] using
      (evalB_bin (op := .add) eOffset eI hLowB)
  let σ₁ := σ.setVar "schedule.low" low
  have rLow : Run B
      (.assign "schedule.low"
        (.add (.var "schedule.offset")
          (.var "schedule.i")))
      σ σ₁ 4 := by
    simpa [σ₁, Expr.size] using
      (Run.assign eLow)
  have eTag₁ :
      (Expr.var "schedule.tag").evalB B σ₁ =
        some tag := by
    exact evalVar σ₁ "schedule.tag" tag
      (by simpa [σ₁] using hTag) hTagB
  have eTwo₁ :
      (Expr.lit 2).evalB B σ₁ =
        some 2 := evalB_lit (by omega)
  have cTag :
      (Cond.eq (.var "schedule.tag")
        (.lit 2)).evalB B σ₁ =
          some (tag == 2) := by
    exact evalB_condEq eTag₁ eTwo₁
  let σ₂ := σ₁.setVar "schedule.high" high
  have hHighB : high < B := by
    simp only [high, layerHigh]
    split_ifs <;> assumption
  have rHigh : Run B
      (.ite (.eq (.var "schedule.tag")
          (.lit 2))
        (.assign "schedule.high"
          (.add (.var "schedule.low")
            (.var "schedule.half")))
        (.assign "schedule.high"
          (.add (.var "schedule.offset")
            (.sub
              (.sub
                (.mul (.lit 2)
                  (.var "schedule.half"))
                (.lit 1))
              (.var "schedule.i")))))
      σ₁ σ₂ 14 := by
    by_cases hCompare : tag = 2
    · have cTrue :
          (Cond.eq (.var "schedule.tag")
            (.lit 2)).evalB B σ₁ =
              some true := by
        simpa [hCompare] using cTag
      have eLeft :
          (Expr.var "schedule.low").evalB B σ₁ =
            some low := by
        apply evalB_var
        simpa [σ₁] using hLowB
      have eHalf :
          (Expr.var "schedule.half").evalB B σ₁ =
            some half := by
        exact evalVar σ₁ "schedule.half" half
          (by simpa [σ₁] using hHalf) hHalfB
      have eHigh :
          (Expr.add (.var "schedule.low")
            (.var "schedule.half")).evalB B σ₁ =
              some high := by
        simpa [high, layerHigh,
          hCompare, low,
          Bop.apply_add] using
          (evalB_bin (op := .add) eLeft eHalf
            hCompareB)
      have rAssign : Run B
          (.assign "schedule.high"
            (.add (.var "schedule.low")
              (.var "schedule.half")))
          σ₁ σ₂ 4 := by
        simpa [σ₂, Expr.size] using
          (Run.assign eHigh)
      have rBranch : Run B
          (.ite (.eq (.var "schedule.tag")
              (.lit 2))
            (.assign "schedule.high"
              (.add (.var "schedule.low")
                (.var "schedule.half")))
            (.assign "schedule.high"
              (.add (.var "schedule.offset")
                (.sub
                  (.sub
                    (.mul (.lit 2)
                      (.var "schedule.half"))
                    (.lit 1))
                  (.var "schedule.i")))))
          σ₁ σ₂ 8 := by
        simpa [Cond.size, Expr.size] using
          Run.ite_true cTrue rAssign
      exact rBranch.mono (by omega)
    · have cFalse :
          (Cond.eq (.var "schedule.tag")
            (.lit 2)).evalB B σ₁ =
              some false := by
        simpa [hCompare] using cTag
      have eOffset₁ :
          (Expr.var "schedule.offset").evalB B σ₁ =
            some offset := by
        simpa [σ₁] using eOffset
      have eHalf :
          (Expr.var "schedule.half").evalB B σ₁ =
            some half := by
        exact evalVar σ₁ "schedule.half" half
          (by simpa [σ₁] using hHalf) hHalfB
      have eTwo :
          (Expr.lit 2).evalB B σ₁ =
            some 2 := evalB_lit (by omega)
      have eMul :
          (Expr.mul (.lit 2)
            (.var "schedule.half")).evalB B σ₁ =
              some (2 * half) := by
        simpa only [Bop.apply_mul] using
          (evalB_bin (op := .mul) eTwo eHalf
            hDoubleB)
      have eOne :
          (Expr.lit 1).evalB B σ₁ =
            some 1 := evalB_lit (by omega)
      have ePred :
          (Expr.sub
            (.mul (.lit 2)
              (.var "schedule.half"))
            (.lit 1)).evalB B σ₁ =
              some (2 * half - 1) := by
        simpa only [Bop.apply_sub] using
          (evalB_bin (op := .sub) eMul eOne
            (by omega : 2 * half - 1 < B))
      have eI₁ :
          (Expr.var "schedule.i").evalB B σ₁ =
            some i := by
        simpa [σ₁] using eI
      have eDiff :
          (Expr.sub
            (.sub
              (.mul (.lit 2)
                (.var "schedule.half"))
              (.lit 1))
            (.var "schedule.i")).evalB B σ₁ =
              some (2 * half - 1 - i) := by
        simpa only [Bop.apply_sub] using
          (evalB_bin (op := .sub) ePred eI₁
            (by omega : 2 * half - 1 - i < B))
      have eHigh :
          (Expr.add (.var "schedule.offset")
            (.sub
              (.sub
                (.mul (.lit 2)
                  (.var "schedule.half"))
                (.lit 1))
              (.var "schedule.i"))).evalB B σ₁ =
                some high := by
        simpa [high, layerHigh,
          hCompare, Bop.apply_add]
          using
            (evalB_bin (op := .add) eOffset₁ eDiff
              hCrossB)
      have rAssign : Run B
          (.assign "schedule.high"
            (.add (.var "schedule.offset")
              (.sub
                (.sub
                  (.mul (.lit 2)
                    (.var "schedule.half"))
                  (.lit 1))
                (.var "schedule.i"))))
          σ₁ σ₂ 10 := by
        simpa [σ₂, Expr.size] using
          (Run.assign eHigh)
      simpa [Cond.size, Expr.size] using
        Run.ite_false cFalse rAssign
  have hK₂ :
      σ₂.vars "sorter.copy.limit" = K := by
    simpa [σ₂, σ₁] using hK
  have hCursor₂ :
      σ₂.vars "schedule.out" = cursor := by
    simpa [σ₂, σ₁] using hCursor
  have hLow₂ :
      σ₂.vars "schedule.low" = low := by
    simp [σ₂, σ₁]
  have hHigh₂ :
      σ₂.vars "schedule.high" = high := by
    simp [σ₂]
  have hLowLength₂ :
      low < K → high < K →
        cursor <
          (σ₂.arrs
            "sorter.schedule.low").length := by
    intro hlo hhi
    simpa [σ₂, σ₁, low, high] using
      (hLowLength hlo hhi)
  have hHighLength₂ :
      low < K → high < K →
        cursor <
          (σ₂.arrs
            "sorter.schedule.high").length := by
    intro hlo hhi
    simpa [σ₂, σ₁, low, high] using
      (hHighLength hlo hhi)
  have rStore :=
    storeRestrictedPair_run B K cursor
      low high σ₂ hK₂ hCursor₂
      hLow₂ hHigh₂ hKB
      hCursorNextB hLowB hHighB
      hLowLength₂ hHighLength₂
  let θ := storedPairState σ₂ K cursor
    low high
  have hIθ : θ.vars "schedule.i" = i := by
    rw [rStore.frame_var
      "schedule.i" (by decide)]
    simpa [σ₂, σ₁] using hI
  have eIθ :
      (Expr.var "schedule.i").evalB B θ =
        some i := by
    exact evalVar θ "schedule.i" i hIθ
      (lt_trans (Nat.lt_succ_self i) hIB)
  have eOne :
      (Expr.lit 1).evalB B θ =
        some 1 := evalB_lit (by omega)
  have eNext :
      (Expr.add (.var "schedule.i")
        (.lit 1)).evalB B θ =
          some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eIθ eOne hIB)
  let τ := θ.setVar "schedule.i" (i + 1)
  have rInc : Run B
      (.assign "schedule.i"
        (.add (.var "schedule.i")
          (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign eNext)
  have rAll :=
    rLow.seq (rHigh.seq
      (rStore.seq rInc))
  have hcommand : emitLayerBody =
      .seq (.assign "schedule.low"
        (.add (.var "schedule.offset") (.var "schedule.i")))
        (.seq (.ite (.eq (.var "schedule.tag") (.lit 2))
          (.assign "schedule.high"
            (.add (.var "schedule.low") (.var "schedule.half")))
          (.assign "schedule.high"
            (.add (.var "schedule.offset")
              (.sub (.sub (.mul (.lit 2) (.var "schedule.half")) (.lit 1))
                (.var "schedule.i")))))
          (.seq storeRestrictedPair
            (.assign "schedule.i" (.add (.var "schedule.i") (.lit 1))))) := rfl
  rw [hcommand]
  simpa only [layerStepState, low, high, σ₁, σ₂, θ, τ] using
    rAll.mono (K' := 40) (by omega)

end StrongSpernerBitonicLayerStepRAM
end FairDivision.FE.Hardness
