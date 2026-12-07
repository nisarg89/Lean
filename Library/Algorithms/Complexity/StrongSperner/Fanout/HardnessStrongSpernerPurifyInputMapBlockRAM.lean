import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapStepRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Full input-wire map block for one purified copy

A counted unary cursor repeatedly invokes the fixed numeric
copy-wire cell producer. The order matches the finite-product input
index used by the corrected parallel Boolean circuit.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyInputMapBlockRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPurifyInputCellRAM
open StrongSpernerPurifyInputMapStepRAM
open StrongSpernerParallelNumericGateArrays
open MarketTagArrayPrefix

def purifyInputMapBlockBody : Com :=
  .seq producePurifyInputMapCell
    (.assign "copy.unary"
      (.add (.var "copy.unary") (.lit 1)))

def producePurifyInputMapBlock : Com :=
  .seq (.assign "copy.unary" (.lit 0))
    (.while (.lt (.var "copy.unary")
      (.var "copy.input.count"))
      purifyInputMapBlockBody)

def PurifyInputMapBlockInvariant
    (N M q : ℕ) (copy : Fin (q + 1))
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "copy.index" = copy.val ∧
  ρ.vars "copy.unary" ≤ N * M ∧
  ρ.vars "copy.input.count" = N * M ∧
  ρ.vars "copy.rootBase" =
    12 + 2 * (N * M) ∧
  ρ.vars "copy.pairWidth" = q * 2 ∧
  ρ.vars "copy.q" = q ∧
  ρ.vars "copy.lastPort" =
    2 * (q - 1) + 1 ∧
  PrefixFilled (purifyInputWireWords N M q)
    (ρ.arrs "block.inputWire")
      ((N * M) * copy.val +
        ρ.vars "copy.unary") ∧
  ρ.inp = initialIn ∧ ρ.out = initialOut

theorem producePurifyInputMapBlock_spec
    {N M q B : ℕ}
    (hq : 0 < q)
    (copy : Fin (q + 1))
    (hB : 9 < B)
    (hcountB : N * M < B)
    (hqB : q < B)
    (hcopyB : copy.val < B)
    (hwidthB : q * 2 < B)
    (hrootB : 12 + 2 * (N * M) < B)
    (hwholeB : (q + 1) * (N * M) < B)
    (hbounds : ∀ unary : Fin (N * M),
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
        σ.vars "copy.index" = copy.val ∧
        σ.vars "copy.input.count" = N * M ∧
        σ.vars "copy.rootBase" =
          12 + 2 * (N * M) ∧
        σ.vars "copy.pairWidth" = q * 2 ∧
        σ.vars "copy.q" = q ∧
        σ.vars "copy.lastPort" =
          2 * (q - 1) + 1 ∧
        PrefixFilled (purifyInputWireWords N M q)
          (σ.arrs "block.inputWire")
            ((N * M) * copy.val))
      producePurifyInputMapBlock
      (fun σ τ =>
        PrefixFilled (purifyInputWireWords N M q)
          (τ.arrs "block.inputWire")
            ((N * M) * (copy.val + 1)) ∧
        τ.vars "copy.index" = copy.val ∧
        τ.vars "copy.unary" = N * M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (35 * (N * M) + 6) := by
  intro σ ⟨hcopyσ, hcountσ, hrootσ,
    hwidthσ, hqσ, hlastσ,
    hprefixσ⟩
  let I := PurifyInputMapBlockInvariant
    N M q copy σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "copy.unary" < N * M)
      purifyInputMapBlockBody
      (fun ρ θ => I θ ∧
        θ.vars "copy.unary" =
          ρ.vars "copy.unary" + 1)
      31 := by
    intro ρ ⟨⟨hcopyρ, hcursorLeρ,
      hcountρ, hrootρ, hwidthρ,
      hqρ, hlastρ, hprefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "copy.unary"
    let unary : Fin (N * M) := ⟨k, hlt⟩
    let address : Fin ((q + 1) * (N * M)) :=
      finProdFinEquiv (copy, unary)
    have hprefixAddress :
        PrefixFilled (purifyInputWireWords N M q)
          (ρ.arrs "block.inputWire")
            address.val := by
      simpa [address, finProdFinEquiv_numeric,
        Nat.add_comm] using hprefixρ
    obtain ⟨υ, hrCell, hprefixυ,
      hcopyυ, hunaryυ, hinυ, houtυ⟩ :=
      (producePurifyInputMapCell_spec hq
        copy unary hB hcountB hqB hcopyB
        hwidthB hrootB
        (hbounds unary).1
        (hbounds unary).2.1
        (hbounds unary).2.2.1
        (hbounds unary).2.2.2.1
        (hbounds unary).2.2.2.2.1
        (hbounds unary).2.2.2.2.2.1
        (hbounds unary).2.2.2.2.2.2.1
        (hbounds unary).2.2.2.2.2.2.2
        hwholeB) ρ
        ⟨hcountρ, hcopyρ, rfl,
          hrootρ, hwidthρ, hqρ,
          hlastρ, hprefixAddress⟩
    have hkNextB : k + 1 < B := by omega
    change υ.vars "copy.unary" = k at hunaryυ
    have eidx :
        (Expr.var "copy.unary").evalB B υ =
          some k := by
      simpa only [hunaryυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "copy.unary")
          (by simpa only [hunaryυ] using
            hlt.trans hcountB))
    have eone : (Expr.lit 1).evalB B υ =
        some 1 := evalB_lit (by omega)
    have enext :
        (Expr.add (.var "copy.unary")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eidx eone
          (by simpa only [hunaryυ,
              Bop.apply_add] using hkNextB))
    let θ := υ.setVar "copy.unary" (k + 1)
    have hrInc : Run B
        (.assign "copy.unary"
          (.add (.var "copy.unary")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign enext
    have hrBoth := hrCell.seq hrInc
    have hIθ : I θ := by
      refine ⟨?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · simpa [θ] using hcopyυ
      · simp [θ]
        omega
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
      · simpa [θ, address,
          finProdFinEquiv_numeric,
          Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hprefixυ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [purifyInputMapBlockBody]
        using hrBoth,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "copy.unary" ≤ N * M :=
    fun _ h => h.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "copy.input.count" = N * M :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero
    "copy.unary" "copy.input.count"
      I (N * M) 31 hcountB hle hcount hstep
  have hpre : I (σ.setVar "copy.unary" 0) := by
    refine ⟨?_, by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hcopyσ
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hrootσ
    · simpa [Env.setVar] using hwidthσ
    · simpa [Env.setVar] using hqσ
    · simpa [Env.setVar] using hlastσ
    · simpa [Env.setVar] using hprefixσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨hcopyτ, _, _, _, _, _, _,
      hprefixτ, hinτ, houtτ⟩
  refine ⟨τ, ?_, ?_, hcopyτ,
    hcursorτ, hinτ, houtτ⟩
  · simpa [producePurifyInputMapBlock]
      using hr
  · simpa [hcursorτ, Nat.mul_succ,
      Nat.add_comm] using hprefixτ

end StrongSpernerPurifyInputMapBlockRAM
end FairDivision.FE.Hardness
