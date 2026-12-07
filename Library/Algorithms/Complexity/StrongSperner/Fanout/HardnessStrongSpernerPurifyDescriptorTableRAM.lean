import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyDescriptorRowSetupRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyDescriptorRowRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Counted physical PURIFY descriptor table

The outer loop visits every flattened unary input. Its inner loop
writes the `q` numbered PURIFY gates at that input's consecutive gate
addresses. The exact resulting descriptor prefix ends at the complete
free-root/PURIFY base gate count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyDescriptorTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPurifyDescriptorRowSetupRAM
open StrongSpernerPurifyDescriptorRowRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

def purifyDescriptorTableBody : Com :=
  .seq preparePurifyDescriptorRow
    (.seq emitPurifyDescriptorRow
      (.assign "base.unary"
        (.add (.var "base.unary") (.lit 1))))

def emitAllPurifyDescriptors : Com :=
  .seq (.assign "base.unary" (.lit 0))
    (.while (.lt (.var "base.unary") (.var "base.unary.count")) purifyDescriptorTableBody)

private def PurifyTableInvariant
    (N M q : ℕ)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let n := N * M
  let G := freePurifyCircuit N M q
  ρ.vars "base.unary" ≤ n ∧
    ρ.vars "base.unary.count" = n ∧
    ρ.vars "base.stage.count" = q ∧
    ρ.vars "source.gate.i" =
      (11 + 2 * n) + q * ρ.vars "base.unary" ∧
    DescriptorPrefixes G
      ((11 + 2 * n) + q * ρ.vars "base.unary") ρ ∧
    ρ.vars "base.wireStart" = 12 + 2 * n ∧
    ρ.vars "base.pairWidth" = q * 2 ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitAllPurifyDescriptors_spec
    (N M q B : ℕ)
    (hB : 12 < B)
    (hn : N * M < B)
    (hq : q < B)
    (hstart : 12 + 2 * (N * M) < B)
    (hwidth : q * 2 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B)
    (hrowBounds : ∀ u : Fin (N * M),
      (q * 2) * u.val < B ∧
      (12 + 2 * (N * M)) +
        (q * 2) * u.val < B)
    (hstageBounds : ∀ (u : Fin (N * M))
      (t : Fin q),
      2 * t.val < B ∧
      ((12 + 2 * (N * M)) +
        (q * 2) * u.val) +
          2 * t.val < B ∧
      ((12 + 2 * (N * M)) +
        (q * 2) * u.val) +
          2 * t.val + 1 < B) :
    let G := freePurifyCircuit N M q
    Spec B
      (fun σ =>
        σ.vars "base.unary.count" = N * M ∧
        σ.vars "base.stage.count" = q ∧
        σ.vars "source.gate.i" =
          11 + 2 * (N * M) ∧
        DescriptorPrefixes G
          (11 + 2 * (N * M)) σ ∧
        σ.vars "base.wireStart" =
          12 + 2 * (N * M) ∧
        σ.vars "base.pairWidth" = q * 2)
      emitAllPurifyDescriptors
      (fun σ τ =>
        GateDescriptorArrays G τ ∧
        τ.vars "source.gate.i" =
          (11 + 2 * (N * M)) +
            q * (N * M) ∧
        τ.vars "base.unary" = N * M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((12 + ((53 + 8 + 4) * q + 6) + 4 + 4) *
        (N * M) + 6) := by
  dsimp
  intro σ ⟨hcountσ, hstageCountσ,
    htargetσ, hprefixσ,
    hstartσ, hwidthσ⟩
  let n := N * M
  let G := freePurifyCircuit N M q
  let I := PurifyTableInvariant N M q σ.inp σ.out
  let P := 12 + ((53 + 8 + 4) * q + 6) + 4
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "base.unary" < n)
      purifyDescriptorTableBody
      (fun ρ θ => I θ ∧
        θ.vars "base.unary" =
          ρ.vars "base.unary" + 1) P := by
    intro ρ ⟨⟨hcursorLe, hcountρ,
      hstageCountρ, htargetρ,
      hprefixρ, hstartρ, hwidthρ,
      hinρ, houtρ⟩, hlt⟩
    let u := ρ.vars "base.unary"
    let ui : Fin n := ⟨u, hlt⟩
    let i : Fin N × Fin M :=
      finProdFinEquiv.symm ui
    have hi : (finProdFinEquiv i).val = u := by
      change (finProdFinEquiv (finProdFinEquiv.symm ui)).val = ui.val
      rw [Equiv.apply_symm_apply]
    obtain ⟨hrowProductB, hrowB⟩ :=
      hrowBounds ui
    have hrootB : 12 + 2 * u < B := by
      have h := hstart
      omega
    have htwoU : 2 * u < B := by omega
    obtain ⟨υ, hrSetup, hrootυ,
      hrowυ, hunaryυ, harrυ,
      hinυ, houtυ⟩ :=
      (preparePurifyDescriptorRow_spec
        B n q u hB
        (hlt.trans hn) hstart hwidth
        hrootB htwoU hrowProductB hrowB)
        ρ ⟨rfl, hstartρ, hwidthρ⟩
    have hstageCountυ :
        υ.vars "base.stage.count" = q := by
      rw [hrSetup.frame_var "base.stage.count"
        (by decide)]
      exact hstageCountρ
    have htargetυ : υ.vars "source.gate.i" =
        (11 + 2 * n) + q * u := by
      rw [hrSetup.frame_var "source.gate.i"
        (by decide)]
      exact htargetρ
    have hprefixυ : DescriptorPrefixes G
        ((11 + 2 * n) + q * u) υ := by
      simpa [DescriptorPrefixes, harrυ]
        using hprefixρ
    have hbounds : ∀ t : Fin q,
        2 * t.val < B ∧
        ((12 + (N * M) * 2) +
          (q * 2) * (finProdFinEquiv i).val) +
            2 * t.val < B ∧
        ((12 + (N * M) * 2) +
          (q * 2) * (finProdFinEquiv i).val) +
            2 * t.val + 1 < B := by
      intro t
      simpa [hi, n, Nat.mul_comm]
        using hstageBounds ui t
    obtain ⟨ζ, hrRow, hprefixζ,
      htargetζ, hstageζ, hinζ, houtζ⟩ :=
      (emitPurifyDescriptorRow_spec i
        (by omega) hq hwires hgates
        (by simpa [hi, n,
          Nat.mul_comm] using hrowB)
        hbounds)
        υ ⟨hstageCountυ,
          by simpa [hi, n,
            Nat.mul_comm] using htargetυ,
          by simpa [hi, n,
            Nat.mul_comm] using hrowυ,
          by simpa [hi] using hrootυ,
          by simpa [hi, n,
            Nat.mul_comm] using hprefixυ⟩
    have hnextUnaryB : u + 1 < B := by
      omega
    have hunaryζ : ζ.vars "base.unary" = u := by
      rw [hrRow.frame_var "base.unary"
        (by decide),
        hrSetup.frame_var "base.unary"
          (by decide)]
    have eunary :
        (Expr.var "base.unary").evalB B ζ =
          some u := by
      simpa [hunaryζ] using
        (evalB_var (B := B) (σ := ζ)
          (x := "base.unary")
          (by simpa [hunaryζ] using
            hlt.trans hn))
    have enext :
        (Expr.add (.var "base.unary")
          (.lit 1)).evalB B ζ =
            some (u + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eunary
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hunaryζ,
            Bop.apply_add] using
            hnextUnaryB))
    let θ := ζ.setVar "base.unary" (u + 1)
    have hrUnary : Run B
        (.assign "base.unary"
          (.add (.var "base.unary") (.lit 1)))
        ζ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign enext
    have hrBoth := hrSetup.seq
      (hrRow.seq hrUnary)
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · rw [hrBoth.frame_var "base.unary.count"
          (by decide)]
        exact hcountρ
      · rw [hrBoth.frame_var "base.stage.count"
          (by decide)]
        exact hstageCountρ
      · simpa [θ, hi, n,
          Nat.mul_add, Nat.mul_two, Nat.two_mul] using htargetζ
      · simpa [θ, hi, n,
          Nat.mul_add, Nat.mul_two, Nat.two_mul,
          DescriptorPrefixes] using hprefixζ
      · rw [hrBoth.frame_var "base.wireStart"
          (by decide)]
        exact hstartρ
      · rw [hrBoth.frame_var "base.pairWidth"
          (by decide)]
        exact hwidthρ
      · simpa [θ, hinζ, hinυ] using hinρ
      · simpa [θ, houtζ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [purifyDescriptorTableBody, P, Nat.add_assoc]
        using hrBoth,
      hIθ, by simp [θ, u]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "base.unary" ≤ n :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "base.unary.count" = n :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "base.unary" "base.unary.count"
      I n P hn hle hcount hstep
  have hpre : I (σ.setVar "base.unary" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hstageCountσ
    · simpa [Env.setVar] using htargetσ
    · simpa [Env.setVar,
        DescriptorPrefixes] using hprefixσ
    · simpa [Env.setVar] using hstartσ
    · simpa [Env.setVar] using hwidthσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, htargetτ, hprefixτ,
      _, _, hinτ, houtτ⟩
  have hfinalPrefix : DescriptorPrefixes G
      ((11 + 2 * n) + q * n) τ := by
    simpa [hcursorτ] using hprefixτ
  exact ⟨τ,
    by simpa [emitAllPurifyDescriptors, P]
      using hr,
    by apply descriptorPrefixes_finish G τ
       simpa only [n, Nat.mul_two, Nat.two_mul, Nat.mul_comm q (N * M)] using hfinalPrefix,
    by simpa [hcursorτ] using htargetτ,
    hcursorτ, hinτ, houtτ⟩

end StrongSpernerPurifyDescriptorTableRAM
end FairDivision.FE.Hardness
