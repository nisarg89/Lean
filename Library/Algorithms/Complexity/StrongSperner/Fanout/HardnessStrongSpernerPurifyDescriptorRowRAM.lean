import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyDescriptorStepRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Counted physical descriptor row for one unary-input PURIFY chain

The fixed inner loop walks all `q` chain gates at one unary-input
address. Both the chain-stage cursor and the six-field descriptor
cursor advance after each stored gate. The row and root registers are
preserved.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyDescriptorRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFreePurifyNumericDescriptors
open StrongSpernerPurifyDescriptorStepRAM
open StrongSpernerDescriptorCellStoreRAM

/-- One stored chain gate followed by two scalar cursor increments. -/
def purifyDescriptorRowBody : Com :=
  .seq emitPurifyChainDescriptor
    (.seq
      (.assign "source.gate.i"
        (.add (.var "source.gate.i") (.lit 1)))
      (.assign "base.stage"
        (.add (.var "base.stage") (.lit 1))))

def emitPurifyDescriptorRow : Com :=
  .seq (.assign "base.stage" (.lit 0))
    (.while (.lt (.var "base.stage") (.var "base.stage.count")) purifyDescriptorRowBody)

private def RowInvariant
    {N M q : ℕ} (i : Fin N × Fin M)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let u := (finProdFinEquiv i).val
  let G := freePurifyCircuit N M q
  ρ.vars "base.stage" ≤ q ∧
    ρ.vars "base.stage.count" = q ∧
    ρ.vars "source.gate.i" =
      (11 + (N * M) * 2) + q * u +
        ρ.vars "base.stage" ∧
    ρ.vars "base.row" =
      (12 + (N * M) * 2) + (q * 2) * u ∧
    ρ.vars "base.root" = 12 + 2 * u ∧
    DescriptorPrefixes G
      ((11 + (N * M) * 2) + q * u +
        ρ.vars "base.stage") ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitPurifyDescriptorRow_spec
    {N M q B : ℕ}
    (i : Fin N × Fin M)
    (hB : 3 < B) (hq : q < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B)
    (hrow : (12 + (N * M) * 2) +
      (q * 2) * (finProdFinEquiv i).val < B)
    (hstageBounds : ∀ t : Fin q,
      2 * t.val < B ∧
      ((12 + (N * M) * 2) +
        (q * 2) * (finProdFinEquiv i).val) +
          2 * t.val < B ∧
      ((12 + (N * M) * 2) +
        (q * 2) * (finProdFinEquiv i).val) +
          2 * t.val + 1 < B) :
    let G := freePurifyCircuit N M q
    let u := (finProdFinEquiv i).val
    Spec B
      (fun σ =>
        σ.vars "base.stage.count" = q ∧
        σ.vars "source.gate.i" =
          (11 + (N * M) * 2) + q * u ∧
        σ.vars "base.row" =
          (12 + (N * M) * 2) + (q * 2) * u ∧
        σ.vars "base.root" = 12 + 2 * u ∧
        DescriptorPrefixes G
          ((11 + (N * M) * 2) + q * u) σ)
      emitPurifyDescriptorRow
      (fun σ τ =>
        DescriptorPrefixes G
          ((11 + (N * M) * 2) + q * (u + 1)) τ ∧
        τ.vars "source.gate.i" =
          (11 + (N * M) * 2) + q * (u + 1) ∧
        τ.vars "base.stage" = q ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((53 + 8 + 4) * q + 6) := by
  dsimp
  intro σ ⟨hcountσ, htargetσ, hrowσ,
    hrootσ, hprefixσ⟩
  let u := (finProdFinEquiv i).val
  let G := freePurifyCircuit N M q
  let I := RowInvariant (q:=q) i σ.inp σ.out
  let P := 53 + 8
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "base.stage" < q)
      purifyDescriptorRowBody
      (fun ρ θ => I θ ∧
        θ.vars "base.stage" =
          ρ.vars "base.stage" + 1) P := by
    intro ρ ⟨⟨hcursorLe, hcountρ,
      htargetρ, hrowρ, hrootρ,
      hprefixρ, hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "base.stage"
    let t : Fin q := ⟨k, hlt⟩
    have hj :
        (purifyChainGateCode
          (11 + (N * M) * 2) N M q
          (.inr (i, t))).val =
          (11 + (N * M) * 2) + q * u + k := by
      simpa [u, t] using
        purifyChainGateCode_numeric N M q i t
    have hbounds := hstageBounds t
    obtain ⟨υ, hrGate, hprefixυ,
      htargetυ, hinυ, houtυ⟩ :=
      (emitPurifyChainDescriptor_spec i t
        hB hwires hgates hrow
        (hlt.trans hq)
        hbounds.1 hbounds.2.1 hbounds.2.2)
        ρ ⟨by simpa only [hj, u, k] using htargetρ,
          hrowρ, hrootρ, rfl,
          by simpa only [hj, u, k] using hprefixρ⟩
    have hnextB :
        (11 + (N * M) * 2) + q * u + k + 1 < B := by
      have hjB :=
        (purifyChainGateCode
          (11 + (N * M) * 2) N M q
          (.inr (i, t))).isLt
      have hlast := hgates
      omega
    have etarget :
        (Expr.var "source.gate.i").evalB B υ =
          some ((11 + (N * M) * 2) + q * u + k) := by
      simpa [htargetυ, hj] using
        (evalB_var (B := B) (σ := υ)
          (x := "source.gate.i")
          (by simpa [htargetυ, hj] using
            (by omega :
              (11 + (N * M) * 2) + q * u + k < B)))
    have eone : (Expr.lit 1).evalB B υ =
        some 1 := evalB_lit (by omega)
    have enextTarget :
        (Expr.add (.var "source.gate.i")
          (.lit 1)).evalB B υ =
            some ((11 + (N * M) * 2) + q * u + k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) etarget eone
          (by simpa only [htargetυ, hj,
            Bop.apply_add] using hnextB))
    let θ := υ.setVar "source.gate.i"
      ((11 + (N * M) * 2) + q * u + k + 1)
    have hrTarget : Run B
        (.assign "source.gate.i"
          (.add (.var "source.gate.i") (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign enextTarget
    have hstageυ : υ.vars "base.stage" = k := by
      rw [hrGate.frame_var "base.stage"
        (by decide)]
    have hstageθ : θ.vars "base.stage" = k := by
      simp [θ, hstageυ]
    have estage :
        (Expr.var "base.stage").evalB B θ =
          some k := by
      simpa [hstageθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "base.stage")
          (by simpa [hstageθ] using
            hlt.trans hq))
    have enextStage :
        (Expr.add (.var "base.stage")
          (.lit 1)).evalB B θ = some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) estage
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hstageθ,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let ω := θ.setVar "base.stage" (k + 1)
    have hrStage : Run B
        (.assign "base.stage"
          (.add (.var "base.stage") (.lit 1)))
        θ ω 4 := by
      simpa [ω, Expr.size] using
        Run.assign enextStage
    have hrBoth := hrGate.seq
      (hrTarget.seq hrStage)
    have hIω : I ω := by
      refine ⟨by simp [ω]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrBoth.frame_var "base.stage.count"
          (by decide)]
        exact hcountρ
      · simp [ω, θ, u, k, Nat.mul_add, Nat.add_assoc]
      · rw [hrBoth.frame_var "base.row"
          (by decide)]
        exact hrowρ
      · rw [hrBoth.frame_var "base.root"
          (by decide)]
        exact hrootρ
      · simpa [ω, θ, u, k, Nat.mul_add, Nat.add_assoc, DescriptorPrefixes, Env.setVar,
          hj] using hprefixυ
      · simpa [ω, θ, hinυ] using hinρ
      · simpa [ω, θ, houtυ] using houtρ
    exact ⟨ω,
      by simpa [purifyDescriptorRowBody, P]
        using hrBoth,
      hIω, by simp [ω, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "base.stage" ≤ q :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "base.stage.count" = q :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "base.stage" "base.stage.count"
      I q P hq hle hcount hstep
  have hpre : I (σ.setVar "base.stage" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using htargetσ
    · simpa [Env.setVar] using hrowσ
    · simpa [Env.setVar] using hrootσ
    · simpa [Env.setVar,
        DescriptorPrefixes] using hprefixσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, htargetτ, _, _, hprefixτ,
      hinτ, houtτ⟩
  refine ⟨τ, by simpa [emitPurifyDescriptorRow, P]
      using hr, ?_, ?_, hcursorτ, hinτ, houtτ⟩
  · simpa [hcursorτ, Nat.mul_add, Nat.add_assoc, u] using
      hprefixτ
  · simpa [hcursorτ, Nat.mul_add, Nat.add_assoc, u] using
      htargetτ

end StrongSpernerPurifyDescriptorRowRAM
end FairDivision.FE.Hardness
