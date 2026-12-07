import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixLoopRAM
import Algorithms.Complexity.WordPrograms.HardnessGraphArrayCopyLoopRAM
import Mathlib.Tactic

/-!
# Named FE buyer and good block-prefix producer

The shared prefix-sum program uses one working local array and one
working prefix array.  This wrapper copies a named source list into the
working array, runs the scan, and saves its result under a named output
array.  It is instantiated once for buyers and once for listed goods.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketBlockPrefixNamedRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketBlockPrefixWords
open MarketBlockPrefixLoopRAM GraphArrayCopyLoopRAM

/-- Copy in, scan, copy out. -/
def buildNamedPrefixes (src dst : String) : Com :=
  .seq (.assign "copy.count" (.var "market.count"))
    (.seq (copyArray src "market.local")
      (.seq buildBlockPrefixes
        (.seq
          (.assign "copy.count"
            (.add (.var "market.count") (.lit 1)))
          (copyArray "market.prefix" dst))))

theorem buildNamedPrefixes_spec
    (src dst : String)
    (hsrcLocal : src ≠ "market.local")
    (hdstLocal : dst ≠ "market.local")
    (hdstPrefix : "market.prefix" ≠ dst)
    (populations : List ℕ) (B : ℕ)
    (hN : populations.length + 1 < B)
    (hTotal : prefixSum populations populations.length < B) :
    Spec B
      (fun σ =>
        σ.vars "market.count" = populations.length ∧
        σ.arrs src = populations ∧
        (σ.arrs "market.local").length = populations.length ∧
        (σ.arrs "market.prefix").length =
          populations.length + 1 ∧
        (σ.arrs dst).length = populations.length + 1)
      (buildNamedPrefixes src dst)
      (fun σ τ =>
        τ.arrs dst = prefixWords populations ∧
        τ.arrs "market.local" = populations ∧
        τ.arrs "market.prefix" = prefixWords populations ∧
        τ.vars "market.count" = populations.length ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + (12 * populations.length + 6) +
        (16 * populations.length + 11) + 4 +
        (12 * (populations.length + 1) + 6)) := by
  intro σ ⟨hcount, hsrc, hlocalLen,
    hprefixLen, hdstLen⟩
  have hNB : populations.length < B := by omega
  have hcountEval :
      (Expr.var "market.count").evalB B σ =
        some populations.length := by
    simpa only [hcount] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.count")
        (by simpa only [hcount] using hNB))
  let υ := σ.setVar "copy.count" populations.length
  have hrCount : Run B
      (.assign "copy.count" (.var "market.count"))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign hcountEval)
  have hword : ∀ w ∈ populations, w < B :=
    localWords_bounded populations B hTotal
  obtain ⟨θ, hrCopyIn, hworking,
      _, _, hinθ, houtθ⟩ :=
    (copyArray_spec src "market.local"
      hsrcLocal populations B hNB hword) υ
      ⟨by simpa [υ] using hlocalLen,
        by simpa [υ] using hsrc,
        by simp [υ, Env.setVar]⟩
  have hprefixLenθ :
      (θ.arrs "market.prefix").length =
        populations.length + 1 := by
    rw [hrCopyIn.frame_arr "market.prefix" (by
      simp [GraphArrayCopyLoopRAM.copyArray,
        GraphArrayCopyStepRAM.copyStep, Com.warrs])]
    simpa [υ] using hprefixLen
  have hdstLenθ : (θ.arrs dst).length =
      populations.length + 1 := by
    rw [hrCopyIn.frame_arr dst (by
      simp [GraphArrayCopyLoopRAM.copyArray,
        GraphArrayCopyStepRAM.copyStep, Com.warrs, hdstLocal])]
    simpa [υ] using hdstLen
  have hcountθ : θ.vars "market.count" =
      populations.length := by
    rw [hrCopyIn.frame_var "market.count" (by
      change "market.count" ∉ ["copy.i", "copy.i"]
      decide)]
    simpa [υ, Env.setVar] using hcount
  obtain ⟨ρ, hrPrefix, hworkingρ, hprefix,
      _, _, hinρ, houtρ⟩ :=
    (buildBlockPrefixes_spec populations B hN hTotal) θ
      ⟨hworking, hprefixLenθ, hcountθ⟩
  have hdstLenρ : (ρ.arrs dst).length =
      populations.length + 1 := by
    rw [hrPrefix.frame_arr dst (by
      simp [MarketBlockPrefixLoopRAM.buildBlockPrefixes,
        MarketBlockPrefixStepRAM.prefixStep,
        Com.warrs, hdstPrefix.symm])]
    exact hdstLenθ
  have hcountρ : ρ.vars "market.count" =
      populations.length := by
    rw [hrPrefix.frame_var "market.count" (by decide)]
    exact hcountθ
  have hcountEvalρ :
      (Expr.add (.var "market.count") (.lit 1)).evalB B ρ =
        some (populations.length + 1) := by
    have hleft : (Expr.var "market.count").evalB B ρ =
        some populations.length := by
      simpa only [hcountρ] using
        (evalB_var (B := B) (σ := ρ)
          (x := "market.count")
          (by simpa only [hcountρ] using hNB))
    have hright : (Expr.lit 1).evalB B ρ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin hleft hright
        (show Bop.add.apply populations.length 1 < B from hN))
  let ξ := ρ.setVar "copy.count" (populations.length + 1)
  have hrCopyCount : Run B
      (.assign "copy.count"
        (.add (.var "market.count") (.lit 1)))
      ρ ξ 4 := by
    simpa [ξ, Expr.size] using
      (Run.assign hcountEvalρ)
  have hprefixWord :
      ∀ w ∈ prefixWords populations, w < B :=
    prefixWords_bounded populations B hTotal
  obtain ⟨τ, hrCopyOut, hdst,
      _, _, hinτ, houtτ⟩ :=
    (copyArray_spec "market.prefix" dst
      hdstPrefix (prefixWords populations) B
      (by simpa [prefixWords_length] using hN)
      hprefixWord) ξ
      ⟨by simpa [ξ, prefixWords_length] using hdstLenρ,
        by simpa [ξ] using hprefix,
        by simp [ξ, Env.setVar, prefixWords_length]⟩
  have hworkingτ : τ.arrs "market.local" = populations := by
    rw [hrCopyOut.frame_arr "market.local" (by
      simp [GraphArrayCopyLoopRAM.copyArray,
        GraphArrayCopyStepRAM.copyStep, Com.warrs, hdstLocal.symm])]
    simpa [ξ] using hworkingρ
  have hprefixτ : τ.arrs "market.prefix" =
      prefixWords populations := by
    rw [hrCopyOut.frame_arr "market.prefix" (by
      simp [GraphArrayCopyLoopRAM.copyArray,
        GraphArrayCopyStepRAM.copyStep,
        Com.warrs, hdstPrefix])]
    simpa [ξ] using hprefix
  have hcountτ : τ.vars "market.count" =
      populations.length := by
    rw [hrCopyOut.frame_var "market.count" (by
      change "market.count" ∉ ["copy.i", "copy.i"]
      decide)]
    simpa [ξ, Env.setVar] using hcountρ
  refine ⟨τ, ?_, hdst, hworkingτ,
    hprefixτ, hcountτ, ?_, ?_⟩
  · have hCost :
        2 + ((12 * populations.length + 6) +
          ((16 * populations.length + 11) +
            (4 + (12 * (prefixWords populations).length + 6)))) =
        2 + (12 * populations.length + 6) +
          (16 * populations.length + 11) + 4 +
          (12 * (populations.length + 1) + 6) := by
      rw [prefixWords_length]
      omega
    simpa only [buildNamedPrefixes, hCost] using
      (hrCount.seq (hrCopyIn.seq
        (hrPrefix.seq (hrCopyCount.seq hrCopyOut))))
  · exact hinτ.trans
      ((hrCopyCount.frame_inp (by decide)).trans
        (hinρ.trans (hinθ.trans
          (hrCount.frame_inp (by decide)))))
  · exact houtτ.trans
      ((hrCopyCount.out_eq (by decide)).trans
        (houtρ.trans (houtθ.trans
          (hrCount.out_eq (by decide)))))

end MarketBlockPrefixNamedRAM
end FairDivision.FE.Hardness
