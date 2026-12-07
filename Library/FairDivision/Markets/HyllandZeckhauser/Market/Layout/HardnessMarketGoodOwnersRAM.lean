import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockOwnerSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketConstantBlockRAM
import Mathlib.Tactic

/-!
# One-pass local listed-good owner writer

Every listed good charged to a source vertex has that vertex as its
owner.  After the local listed-good population is known, one counted
pass fills the owner word for the whole block.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketConstantBlockRAM MarketTagArrayPrefix
open MarketNumericDecision

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

/-- Local owner words, before the balancing-good sentinel tail. -/
def goodBlockOwnerWords : List ℕ :=
  (s.goodBlockDescriptors G v).map
    (fun d => goodOwnerWord d.owner)

/-- Set the local cursor, block end, and vertex value, then fill. -/
def writeGoodOwners : Com :=
  .seq (.assign "descriptor.i" (.lit 0))
    (.seq (.assign "descriptor.end"
      (.var "market.gcount"))
      (.seq (.assign "descriptor.value"
        (.var "market.v"))
        (fillConstantBlock "descriptor.goodOwner")))

theorem writeGoodOwners_run
    (B : ℕ) (hnB : n < B)
    (hN : (s.goodBlockOwnerWords G v).length < B)
    (σ : Env)
    (hcount : σ.vars "market.gcount" =
      s.listedGoodsAt (G.outNeighbors v).card)
    (hvertex : σ.vars "market.v" = v.val)
    (hlen : (σ.arrs "descriptor.goodOwner").length =
      (s.goodBlockOwnerWords G v).length) :
    ∃ τ, Run B (writeGoodOwners)
      σ τ (11 * s.listedGoodsAt
        (G.outNeighbors v).card + 10) ∧
      τ.arrs "descriptor.goodOwner" =
        s.goodBlockOwnerWords G v ∧
      τ.vars "descriptor.i" =
        s.listedGoodsAt (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let total := s.listedGoodsAt
    (G.outNeighbors v).card
  have htargetLen :
      (s.goodBlockOwnerWords G v).length = total := by
    simpa [goodBlockOwnerWords, total] using
      s.goodBlockDescriptors_length G v
  have htotalB : total < B := by
    simpa [htargetLen] using hN
  let σ₁ := σ.setVar "descriptor.i" 0
  have hr₁ : Run B
      (.assign "descriptor.i" (.lit 0))
      σ σ₁ 2 := by
    simpa [σ₁, Expr.size] using
      (Run.assign
        (evalB_lit (B := B) (σ := σ)
          (by omega)))
  let σ₂ := σ₁.setVar "descriptor.end" total
  have hr₂ : Run B
      (.assign "descriptor.end"
        (.var "market.gcount"))
      σ₁ σ₂ 2 := by
    have heval :
        (Expr.var "market.gcount").evalB B σ₁ =
          some total := by
      have hcount₁ : σ₁.vars "market.gcount" =
          total := by
        simpa [σ₁, total, Env.setVar] using hcount
      simpa only [hcount₁] using
        (evalB_var (B := B) (σ := σ₁)
          (x := "market.gcount")
          (by simpa only [hcount₁] using htotalB))
    simpa [σ₂, Expr.size] using
      (Run.assign heval)
  let σ₃ := σ₂.setVar "descriptor.value" v.val
  have hr₃ : Run B
      (.assign "descriptor.value"
        (.var "market.v"))
      σ₂ σ₃ 2 := by
    have hvB : v.val < B := v.isLt.trans hnB
    have hvertex₂ : σ₂.vars "market.v" = v.val := by
      simpa [σ₂, σ₁, Env.setVar] using hvertex
    have heval : (Expr.var "market.v").evalB B σ₂ =
        some v.val := by
      simpa only [hvertex₂] using
        (evalB_var (B := B) (σ := σ₂)
          (x := "market.v")
          (by simpa only [hvertex₂] using hvB))
    simpa [σ₃, Expr.size] using
      (Run.assign heval)
  have hprefix₃ : PrefixFilled
      (s.goodBlockOwnerWords G v)
      (σ₃.arrs "descriptor.goodOwner") 0 := by
    apply PrefixFilled.zero
    simpa [σ₃, σ₂, σ₁] using hlen
  have hblock : ∀ (i : ℕ)
      (hzero : 0 ≤ i) (hi : i < total),
      (s.goodBlockOwnerWords G v)[i]'(by
        simpa [htargetLen] using hi) = v.val := by
    intro i _ hi
    let fi : Fin total := ⟨i, hi⟩
    simpa [goodBlockOwnerWords, total, fi] using
      s.goodBlockOwner_at G v fi
  obtain ⟨τ, hrFill, hprefixτ,
    hiτ, _, _, hinτ, houtτ⟩ :=
    (fillConstantBlock_spec
      "descriptor.goodOwner"
      (s.goodBlockOwnerWords G v)
      0 total v.val B hN (by omega)
      (by simpa [htargetLen])
      (v.isLt.trans hnB)
      hblock) σ₃
      ⟨hprefix₃, by simp [σ₃, σ₂, σ₁,
        Env.setVar],
        by simp [σ₃, σ₂, Env.setVar],
        by simp [σ₃, Env.setVar]⟩
  have hfull : τ.arrs "descriptor.goodOwner" =
      s.goodBlockOwnerWords G v := by
    apply PrefixFilled.finish
    simpa [htargetLen] using hprefixτ
  refine ⟨τ, ?_, hfull, hiτ, ?_, ?_⟩
  · have hr : Run B writeGoodOwners σ τ
        (2 + (2 + (2 + (11 * (total - 0) + 4)))) :=
      hr₁.seq (hr₂.seq (hr₃.seq hrFill))
    have hcost : 2 + (2 + (2 + (11 * (total - 0) + 4))) =
        11 * total + 10 := by omega
    rw [hcost] at hr
    exact hr
  · exact hinτ.trans
      ((hr₃.frame_inp (by decide)).trans
        ((hr₂.frame_inp (by decide)).trans
          (hr₁.frame_inp (by decide))))
  · exact houtτ.trans
      ((hr₃.out_eq (by decide)).trans
        ((hr₂.out_eq (by decide)).trans
          (hr₁.out_eq (by decide))))

end ThresholdMarketScale
end FairDivision.FE.Hardness
