import Algorithms.Complexity.WordPrograms.HardnessGraphArrayCopyLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketFiveFlatFieldsRAM
import Mathlib.Tactic

/-!
# Commit global descriptor fields to the short-to-flat input arrays

The per-vertex role writers reuse `descriptor.*` as fixed-capacity
scratch arrays. Their completed global fields live in `market.short.*`.
After the vertex scan, five ordinary exact-length copies place those
global fields in the arrays consumed by the existing rectangular
expander.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphArrayCopyLoopRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def GlobalShortDescriptorArrays (σ : Env) : Prop :=
  σ.arrs "market.short.buyerKind" = s.buyerKindWords G ∧
  σ.arrs "market.short.buyerOwner" = s.buyerOwnerWords G ∧
  σ.arrs "market.short.buyerTarget" = s.buyerTargetWords G ∧
  σ.arrs "market.short.goodKind" = s.goodKindWords G hG ∧
  σ.arrs "market.short.goodOwner" = s.goodOwnerWords G hG

def ShortDestinationLengths (σ : Env) : Prop :=
  (σ.arrs "descriptor.buyerKind").length = s.marketSize G ∧
  (σ.arrs "descriptor.buyerOwner").length = s.marketSize G ∧
  (σ.arrs "descriptor.buyerTarget").length = s.marketSize G ∧
  (σ.arrs "descriptor.goodKind").length = s.marketSize G ∧
  (σ.arrs "descriptor.goodOwner").length = s.marketSize G

def commitGlobalDescriptors : Com :=
  .seq (copyArray
      "market.short.buyerKind" "descriptor.buyerKind")
    (.seq (copyArray
      "market.short.buyerOwner" "descriptor.buyerOwner")
      (.seq (copyArray
        "market.short.buyerTarget" "descriptor.buyerTarget")
        (.seq (copyArray
          "market.short.goodKind" "descriptor.goodKind")
          (copyArray
            "market.short.goodOwner" "descriptor.goodOwner"))))

theorem commitGlobalDescriptors_spec
    (B : ℕ)
    (hNB : s.marketSize G < B)
    (hbuyerKind : ∀ w ∈ s.buyerKindWords G, w < B)
    (hbuyerOwner : ∀ w ∈ s.buyerOwnerWords G, w < B)
    (hbuyerTarget : ∀ w ∈ s.buyerTargetWords G, w < B)
    (hgoodKind : ∀ w ∈ s.goodKindWords G hG, w < B)
    (hgoodOwner : ∀ w ∈ s.goodOwnerWords G hG, w < B) :
    Spec B
      (fun σ =>
        s.GlobalShortDescriptorArrays G hG σ ∧
        s.ShortDestinationLengths G σ ∧
        σ.vars "copy.count" = s.marketSize G)
      commitGlobalDescriptors
      (fun σ τ =>
        s.ShortDescriptorArrays G hG τ ∧
        s.GlobalShortDescriptorArrays G hG τ ∧
        τ.vars "copy.count" = s.marketSize G ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (5 * (12 * s.marketSize G + 6)) := by
  let N := s.marketSize G
  have len0 := s.buyerKindWords_length G
  have len1 := s.buyerOwnerWords_length G
  have len2 := s.buyerTargetWords_length G
  have len3 := s.goodKindWords_length G hG
  have len4 := s.goodOwnerWords_length G hG
  intro σ ⟨⟨hbk, hbo, hbt, hgk, hgo⟩,
    ⟨hlbk, hlbo, hlbt, hlgk, hlgo⟩,
    hcount⟩
  obtain ⟨σ₁, hr₁, hbk₁, hsrcBK₁,
      _, hin₁, hout₁⟩ :=
    (copyArray_spec
      "market.short.buyerKind" "descriptor.buyerKind"
      (by decide) (s.buyerKindWords G) B
      (by simpa only [len0] using hNB) hbuyerKind)
      σ ⟨by simpa only [len0] using hlbk, hbk,
        by simpa only [len0] using hcount⟩
  have hbo₁ : σ₁.arrs "market.short.buyerOwner" =
      s.buyerOwnerWords G := by
    rw [hr₁.frame_arr "market.short.buyerOwner" (by decide)]
    exact hbo
  have hlbo₁ : (σ₁.arrs "descriptor.buyerOwner").length = N := by
    rw [hr₁.frame_arr "descriptor.buyerOwner" (by decide)]
    exact hlbo
  have hcount₁ : σ₁.vars "copy.count" = N := by
    rw [hr₁.frame_var "copy.count" (by decide)]
    exact hcount
  obtain ⟨σ₂, hr₂, hbo₂, hsrcBO₂,
      _, hin₂, hout₂⟩ :=
    (copyArray_spec
      "market.short.buyerOwner" "descriptor.buyerOwner"
      (by decide) (s.buyerOwnerWords G) B
      (by simpa only [len1] using hNB) hbuyerOwner)
      σ₁ ⟨by simpa only [len1] using hlbo₁, hbo₁, by simpa only [len1] using hcount₁⟩
  have hbt₂ : σ₂.arrs "market.short.buyerTarget" =
      s.buyerTargetWords G := by
    rw [hr₂.frame_arr "market.short.buyerTarget" (by decide)]
    rw [hr₁.frame_arr "market.short.buyerTarget" (by decide)]
    exact hbt
  have hlbt₂ : (σ₂.arrs "descriptor.buyerTarget").length = N := by
    rw [hr₂.frame_arr "descriptor.buyerTarget" (by decide)]
    rw [hr₁.frame_arr "descriptor.buyerTarget" (by decide)]
    exact hlbt
  have hcount₂ : σ₂.vars "copy.count" = N := by
    rw [hr₂.frame_var "copy.count" (by decide)]
    exact hcount₁
  obtain ⟨σ₃, hr₃, hbt₃, hsrcBT₃,
      _, hin₃, hout₃⟩ :=
    (copyArray_spec
      "market.short.buyerTarget" "descriptor.buyerTarget"
      (by decide) (s.buyerTargetWords G) B
      (by simpa only [len2] using hNB) hbuyerTarget)
      σ₂ ⟨by simpa only [len2] using hlbt₂, hbt₂, by simpa only [len2] using hcount₂⟩
  have hgk₃ : σ₃.arrs "market.short.goodKind" =
      s.goodKindWords G hG := by
    rw [hr₃.frame_arr "market.short.goodKind" (by decide)]
    rw [hr₂.frame_arr "market.short.goodKind" (by decide)]
    rw [hr₁.frame_arr "market.short.goodKind" (by decide)]
    exact hgk
  have hlgk₃ : (σ₃.arrs "descriptor.goodKind").length = N := by
    rw [hr₃.frame_arr "descriptor.goodKind" (by decide)]
    rw [hr₂.frame_arr "descriptor.goodKind" (by decide)]
    rw [hr₁.frame_arr "descriptor.goodKind" (by decide)]
    exact hlgk
  have hcount₃ : σ₃.vars "copy.count" = N := by
    rw [hr₃.frame_var "copy.count" (by decide)]
    exact hcount₂
  obtain ⟨σ₄, hr₄, hgk₄, hsrcGK₄,
      _, hin₄, hout₄⟩ :=
    (copyArray_spec
      "market.short.goodKind" "descriptor.goodKind"
      (by decide) (s.goodKindWords G hG) B
      (by simpa only [len3] using hNB) hgoodKind)
      σ₃ ⟨by simpa only [len3] using hlgk₃, hgk₃, by simpa only [len3] using hcount₃⟩
  have hgo₄ : σ₄.arrs "market.short.goodOwner" =
      s.goodOwnerWords G hG := by
    rw [hr₄.frame_arr "market.short.goodOwner" (by decide)]
    rw [hr₃.frame_arr "market.short.goodOwner" (by decide)]
    rw [hr₂.frame_arr "market.short.goodOwner" (by decide)]
    rw [hr₁.frame_arr "market.short.goodOwner" (by decide)]
    exact hgo
  have hlgo₄ : (σ₄.arrs "descriptor.goodOwner").length = N := by
    rw [hr₄.frame_arr "descriptor.goodOwner" (by decide)]
    rw [hr₃.frame_arr "descriptor.goodOwner" (by decide)]
    rw [hr₂.frame_arr "descriptor.goodOwner" (by decide)]
    rw [hr₁.frame_arr "descriptor.goodOwner" (by decide)]
    exact hlgo
  have hcount₄ : σ₄.vars "copy.count" = N := by
    rw [hr₄.frame_var "copy.count" (by decide)]
    exact hcount₃
  obtain ⟨τ, hr₅, hgo₅, hsrcGO₅,
      _, hin₅, hout₅⟩ :=
    (copyArray_spec
      "market.short.goodOwner" "descriptor.goodOwner"
      (by decide) (s.goodOwnerWords G hG) B
      (by simpa only [len4] using hNB) hgoodOwner)
      σ₄ ⟨by simpa only [len4] using hlgo₄, hgo₄, by simpa only [len4] using hcount₄⟩
  have hshort : s.ShortDescriptorArrays G hG τ := by
    refine ⟨?_, ?_, ?_, ?_, hgo₅⟩
    · rw [hr₅.frame_arr "descriptor.buyerKind" (by decide)]
      rw [hr₄.frame_arr "descriptor.buyerKind" (by decide)]
      rw [hr₃.frame_arr "descriptor.buyerKind" (by decide)]
      rw [hr₂.frame_arr "descriptor.buyerKind" (by decide)]
      exact hbk₁
    · rw [hr₅.frame_arr "descriptor.buyerOwner" (by decide)]
      rw [hr₄.frame_arr "descriptor.buyerOwner" (by decide)]
      rw [hr₃.frame_arr "descriptor.buyerOwner" (by decide)]
      exact hbo₂
    · rw [hr₅.frame_arr "descriptor.buyerTarget" (by decide)]
      rw [hr₄.frame_arr "descriptor.buyerTarget" (by decide)]
      exact hbt₃
    · rw [hr₅.frame_arr "descriptor.goodKind" (by decide)]
      exact hgk₄
  have hglobal : s.GlobalShortDescriptorArrays G hG τ := by
    refine ⟨?_, ?_, ?_, ?_, hsrcGO₅⟩
    · rw [hr₅.frame_arr "market.short.buyerKind" (by decide)]
      rw [hr₄.frame_arr "market.short.buyerKind" (by decide)]
      rw [hr₃.frame_arr "market.short.buyerKind" (by decide)]
      rw [hr₂.frame_arr "market.short.buyerKind" (by decide)]
      exact hsrcBK₁
    · rw [hr₅.frame_arr "market.short.buyerOwner" (by decide)]
      rw [hr₄.frame_arr "market.short.buyerOwner" (by decide)]
      rw [hr₃.frame_arr "market.short.buyerOwner" (by decide)]
      exact hsrcBO₂
    · rw [hr₅.frame_arr "market.short.buyerTarget" (by decide)]
      rw [hr₄.frame_arr "market.short.buyerTarget" (by decide)]
      exact hsrcBT₃
    · rw [hr₅.frame_arr "market.short.goodKind" (by decide)]
      exact hsrcGK₄
  have hcountτ : τ.vars "copy.count" = N := by
    rw [hr₅.frame_var "copy.count" (by decide)]
    exact hcount₄
  refine ⟨τ, ?_, hshort, hglobal,
    hcountτ, ?_, ?_⟩
  · have hrun := hr₁.seq (hr₂.seq
      (hr₃.seq (hr₄.seq hr₅)))
    simp only [len0,len1,len2,len3,len4] at hrun
    let c := 12*s.marketSize G+6
    rw [show 5*(12*s.marketSize G+6)=c+(c+(c+(c+c))) by dsimp [c]; ring]
    exact hrun
  · exact hin₅.trans (hin₄.trans
      (hin₃.trans (hin₂.trans hin₁)))
  · exact hout₅.trans (hout₄.trans
      (hout₃.trans (hout₂.trans hout₁)))

end ThresholdMarketScale
end FairDivision.FE.Hardness
