import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatDescriptorBounds

/-!
# Costed five-word market descriptor reader

The FE graph-to-tag producer keeps five flat arrays, one numeric field
per array. At each row-major cursor, this fixed IMP+ prefix reads those
five fields into the registers consumed by the role decision tree.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketFlatDescriptorReaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketNumericDecision

def readField (dst src : String) : Com :=
  .assign dst (.get src (.var "market.cell"))

theorem readField_run (B i v : ℕ) (dst src : String)
    (σ : Env) (hi : σ.vars "market.cell" = i)
    (hiB : i < B) (hcell : (σ.arrs src)[i]? = some v)
    (hvB : v < B) :
    Run B (readField dst src) σ (σ.setVar dst v) 3 := by
  have hidx : (Expr.var "market.cell").evalB B σ = some i := by
    have hb : σ.vars "market.cell" < B := by simpa [hi] using hiB
    simpa only [hi] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.cell") hb)
  have hget : (Expr.get src (.var "market.cell")).evalB B σ =
      some v := evalB_get hidx hcell hvB
  simpa [readField, Expr.size] using
    (Run.assign (x := dst) hget)

/-- Five source arrays, in the same order as the numeric decision tree's
registers. -/
def loadCellDescriptors : Com :=
  .seq (readField "buyer.kind" "cells.buyer.kind")
    (.seq (readField "buyer.owner" "cells.buyer.owner")
      (.seq (readField "buyer.target" "cells.buyer.target")
        (.seq (readField "good.kind" "cells.good.kind")
          (readField "good.owner" "cells.good.owner"))))

def DescriptorArrayCell {n : ℕ}
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n)
    (i : ℕ) (σ : Env) : Prop :=
  (σ.arrs "cells.buyer.kind")[i]? = some b.kind ∧
  (σ.arrs "cells.buyer.owner")[i]? = some b.owner.val ∧
  (σ.arrs "cells.buyer.target")[i]? = some b.target.val ∧
  (σ.arrs "cells.good.kind")[i]? = some g.kind ∧
  (σ.arrs "cells.good.owner")[i]? =
    some (goodOwnerWord g.owner)

theorem loadCellDescriptors_run {n : ℕ}
    (B i : ℕ) (hB : 6 < B) (hnB : n < B)
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n)
    (hbk : b.kind ≤ 5) (hgk : g.kind ≤ 5)
    (σ : Env) (hi : σ.vars "market.cell" = i)
    (hiB : i < B)
    (hcell : DescriptorArrayCell b g i σ) :
    ∃ τ, Run B loadCellDescriptors σ τ 15 ∧
      DescriptorRegisters b g τ ∧
      τ.vars "market.cell" = i ∧
      τ.arrs = σ.arrs ∧ τ.out = σ.out := by
  rcases hcell with ⟨hbkCell, hboCell, hbtCell,
    hgkCell, hgoCell⟩
  have hbkB : b.kind < B := by omega
  have hgkB : g.kind < B := by omega
  have hboB : b.owner.val < B := b.owner.isLt.trans hnB
  have hbtB : b.target.val < B := b.target.isLt.trans hnB
  have hgoB : goodOwnerWord g.owner < B :=
    lt_of_le_of_lt (goodOwnerWord_le g.owner) hnB
  let σ₁ := σ.setVar "buyer.kind" b.kind
  let σ₂ := σ₁.setVar "buyer.owner" b.owner.val
  let σ₃ := σ₂.setVar "buyer.target" b.target.val
  let σ₄ := σ₃.setVar "good.kind" g.kind
  let σ₅ := σ₄.setVar "good.owner" (goodOwnerWord g.owner)
  have h₁ : Run B
      (readField "buyer.kind" "cells.buyer.kind")
      σ σ₁ 3 := by
    simpa [σ₁] using
      (readField_run B i b.kind "buyer.kind"
        "cells.buyer.kind" σ hi hiB hbkCell hbkB)
  have h₂ : Run B
      (readField "buyer.owner" "cells.buyer.owner")
      σ₁ σ₂ 3 := by
    apply readField_run B i b.owner.val
      "buyer.owner" "cells.buyer.owner" σ₁
    · simpa [σ₁, Env.setVar] using hi
    · exact hiB
    · simpa [σ₁] using hboCell
    · exact hboB
  have h₃ : Run B
      (readField "buyer.target" "cells.buyer.target")
      σ₂ σ₃ 3 := by
    apply readField_run B i b.target.val
      "buyer.target" "cells.buyer.target" σ₂
    · simpa [σ₂, σ₁, Env.setVar] using hi
    · exact hiB
    · simpa [σ₂, σ₁] using hbtCell
    · exact hbtB
  have h₄ : Run B
      (readField "good.kind" "cells.good.kind")
      σ₃ σ₄ 3 := by
    apply readField_run B i g.kind
      "good.kind" "cells.good.kind" σ₃
    · simpa [σ₃, σ₂, σ₁, Env.setVar] using hi
    · exact hiB
    · simpa [σ₃, σ₂, σ₁] using hgkCell
    · exact hgkB
  have h₅ : Run B
      (readField "good.owner" "cells.good.owner")
      σ₄ σ₅ 3 := by
    apply readField_run B i (goodOwnerWord g.owner)
      "good.owner" "cells.good.owner" σ₄
    · simpa [σ₄, σ₃, σ₂, σ₁, Env.setVar] using hi
    · exact hiB
    · simpa [σ₄, σ₃, σ₂, σ₁] using hgoCell
    · exact hgoB
  refine ⟨σ₅, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [loadCellDescriptors, Nat.add_assoc] using
      (h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅))))
  · simp [DescriptorRegisters, σ₅, σ₄, σ₃, σ₂,
      σ₁, Env.setVar]
  · simpa [σ₅, σ₄, σ₃, σ₂, σ₁, Env.setVar] using hi
  · rfl
  · rfl

end MarketFlatDescriptorReaderRAM
end FairDivision.FE.Hardness
