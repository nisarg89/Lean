import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapBlockRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Complete fixed physical copied unary input-wire map

The outer copy loop runs the counted unary loop for every purified
copy. Its output array has the exact finite-product order expected by
the corrected parallel Boolean block.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyInputMapTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPurifyInputCellRAM
open StrongSpernerPurifyInputMapBlockRAM
open MarketTagArrayPrefix

def purifyInputMapTableBody : Com :=
  .seq producePurifyInputMapBlock
    (.assign "copy.index"
      (.add (.var "copy.index") (.lit 1)))

def producePurifyInputMapTable : Com :=
  .seq (.assign "copy.index" (.lit 0))
    (.while (.lt (.var "copy.index")
      (.var "copy.copy.count"))
      purifyInputMapTableBody)

def PurifyInputMapTableInvariant
    (N M q : ℕ)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "copy.index" ≤ q + 1 ∧
  ρ.vars "copy.copy.count" = q + 1 ∧
  ρ.vars "copy.input.count" = N * M ∧
  ρ.vars "copy.rootBase" =
    12 + 2 * (N * M) ∧
  ρ.vars "copy.pairWidth" = q * 2 ∧
  ρ.vars "copy.q" = q ∧
  ρ.vars "copy.lastPort" =
    2 * (q - 1) + 1 ∧
  PrefixFilled (purifyInputWireWords N M q)
    (ρ.arrs "block.inputWire")
      ((N * M) * ρ.vars "copy.index") ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

theorem producePurifyInputMapTable_spec
    {N M q B : ℕ}
    (hq : 0 < q)
    (hB : 9 < B)
    (hcountB : N * M < B)
    (hqB : q < B)
    (hcopiesB : q + 1 < B)
    (hwidthB : q * 2 < B)
    (hrootB : 12 + 2 * (N * M) < B)
    (hwholeB : (q + 1) * (N * M) < B)
    (hbounds : ∀ copy : Fin (q + 1),
      ∀ unary : Fin (N * M),
      (N * M) * copy.val < B ∧
      unary.val + (N * M) * copy.val < B ∧
      (q * 2) * unary.val < B ∧
      (12 + 2 * (N * M)) +
        (q * 2) * unary.val < B ∧
      2 * copy.val < B ∧
      2 * (q - 1) + 1 < B ∧
      (if copy.val < q then 2 * copy.val
       else 2 * (q - 1) + 1) < B ∧
      (12 + (N * M) * 2) +
        (q * 2) * unary.val +
        (if copy.val < q then 2 * copy.val
         else 2 * (q - 1) + 1) < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.copy.count" = q + 1 ∧
        σ.vars "copy.input.count" = N * M ∧
        σ.vars "copy.rootBase" =
          12 + 2 * (N * M) ∧
        σ.vars "copy.pairWidth" = q * 2 ∧
        σ.vars "copy.q" = q ∧
        σ.vars "copy.lastPort" =
          2 * (q - 1) + 1 ∧
        (σ.arrs "block.inputWire").length =
          (q + 1) * (N * M))
      producePurifyInputMapTable
      (fun σ τ =>
        τ.arrs "block.inputWire" =
          purifyInputWireWords N M q ∧
        τ.vars "copy.index" = q + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((35 * (N * M) + 6 + 4) + 4)
        * (q + 1) + 6) := by
  intro σ ⟨hcopiesσ, hcountσ,
    hrootσ, hwidthσ, hqσ,
    hlastσ, hlenσ⟩
  let I := PurifyInputMapTableInvariant
    N M q σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "copy.index" < q + 1)
      purifyInputMapTableBody
      (fun ρ θ => I θ ∧
        θ.vars "copy.index" =
          ρ.vars "copy.index" + 1)
      (35 * (N * M) + 6 + 4) := by
    intro ρ ⟨⟨hcursorLeρ, hcopiesρ,
      hcountρ, hrootρ, hwidthρ,
      hqρ, hlastρ, hprefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "copy.index"
    let copy : Fin (q + 1) := ⟨k, hlt⟩
    obtain ⟨υ, hrBlock, hprefixυ,
      hcopyυ, _, hinυ, houtυ⟩ :=
      (producePurifyInputMapBlock_spec hq
        copy hB hcountB hqB
        (copy.isLt.trans hcopiesB)
        hwidthB hrootB hwholeB
        (hbounds copy)) ρ
        ⟨rfl, hcountρ, hrootρ,
          hwidthρ, hqρ, hlastρ,
          hprefixρ⟩
    have hkNextB : k + 1 < B := by omega
    have eidx :
        (Expr.var "copy.index").evalB B υ =
          some k := by
      simpa only [hcopyυ, copy] using
        (evalB_var (B := B) (σ := υ)
          (x := "copy.index")
          (by simpa only [hcopyυ, copy] using
            hlt.trans hcopiesB))
    have eone : (Expr.lit 1).evalB B υ =
        some 1 := evalB_lit (by omega)
    have enext :
        (Expr.add (.var "copy.index")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eidx eone
          (by simpa only [hcopyυ,
              Bop.apply_add] using hkNextB))
    let θ := υ.setVar "copy.index" (k + 1)
    have hrInc : Run B
        (.assign "copy.index"
          (.add (.var "copy.index")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign enext
    have hrBoth := hrBlock.seq hrInc
    have hIθ : I θ := by
      refine ⟨?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [θ]
        omega
      · rw [hrBoth.frame_var "copy.copy.count"
          (by decide)]
        exact hcopiesρ
      · rw [hrBoth.frame_var "copy.input.count"
          (by decide)]
        exact hcountρ
      · rw [hrBoth.frame_var "copy.rootBase"
          (by decide)]
        exact hrootρ
      · rw [hrBoth.frame_var "copy.pairWidth"
          (by decide)]
        exact hwidthρ
      · rw [hrBoth.frame_var "copy.q"
          (by decide)]
        exact hqρ
      · rw [hrBoth.frame_var "copy.lastPort"
          (by decide)]
        exact hlastρ
      · simpa [θ, k] using hprefixυ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [purifyInputMapTableBody,
        Nat.add_assoc] using hrBoth,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "copy.index" ≤ q + 1 :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "copy.copy.count" = q + 1 :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "copy.index" "copy.copy.count"
      I (q + 1) (35 * (N * M) + 6 + 4)
      hcopiesB hle hcount hstep
  have hprefix0 :
      PrefixFilled (purifyInputWireWords N M q)
        (σ.arrs "block.inputWire") 0 := by
    exact PrefixFilled.zero _ _
      (by rw [hlenσ,
        purifyInputWireWords_length])
  have hpre : I
      (σ.setVar "copy.index" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hcopiesσ
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hrootσ
    · simpa [Env.setVar] using hwidthσ
    · simpa [Env.setVar] using hqσ
    · simpa [Env.setVar] using hlastσ
    · simpa [Env.setVar] using hprefix0
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, _, _, _,
      hprefixτ, hinτ, houtτ⟩
  have hfull :
      PrefixFilled (purifyInputWireWords N M q)
        (τ.arrs "block.inputWire")
          ((q + 1) * (N * M)) := by
    simpa [hcursorτ, Nat.mul_comm]
      using hprefixτ
  have harr : τ.arrs "block.inputWire" =
      purifyInputWireWords N M q := by
    exact PrefixFilled.finish _ _
      (by simpa [purifyInputWireWords_length]
        using hfull)
  exact ⟨τ,
    by simpa [producePurifyInputMapTable]
      using hr,
    harr, hcursorτ, hinτ, houtτ⟩

end StrongSpernerPurifyInputMapTableRAM
end FairDivision.FE.Hardness
