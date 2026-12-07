import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerRootCycleCompanionRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyDescriptorRowSetupRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Counted physical free-root descriptor table

After the eleven literal constant records, this fixed outer loop writes
the two NOT records for every flattened unary input. The body computes
addresses, writes both records, and advances the unary and descriptor
cursors.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRootCycleTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPurifyDescriptorRowSetupRAM
open StrongSpernerRootCycleCompanionRAM
open StrongSpernerRootCyclePairRAM
open StrongSpernerDescriptorCellStoreRAM

/-- The fixed body is reused for all unary-input ordinals. -/
def rootCycleTableBody : Com :=
  .seq preparePurifyDescriptorRow
    (.seq prepareRootCycleCompanion
      (.seq emitRootCyclePair
        (.seq
          (.assign "source.gate.i"
            (.add (.var "source.gate.i") (.lit 1)))
          (.assign "base.unary"
            (.add (.var "base.unary") (.lit 1))))))

def emitAllRootCycles : Com :=
  .seq (.assign "base.unary" (.lit 0))
    (.while (.lt (.var "base.unary") (.var "base.unary.count")) rootCycleTableBody)

private def RootTableInvariant
    (N M q : ℕ)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let n := N * M
  let G := freePurifyCircuit N M q
  ρ.vars "base.unary" ≤ n ∧
    ρ.vars "base.unary.count" = n ∧
    ρ.vars "source.gate.i" =
      11 + 2 * ρ.vars "base.unary" ∧
    DescriptorPrefixes G
      (11 + 2 * ρ.vars "base.unary") ρ ∧
    ρ.vars "base.wireStart" = 12 + 2 * n ∧
    ρ.vars "base.pairWidth" = q * 2 ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitAllRootCycles_spec
    (N M q B : ℕ)
    (hB : 12 < B)
    (hn : N * M < B)
    (hstart : 12 + 2 * (N * M) < B)
    (hwidth : q * 2 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B)
    (hrowBounds : ∀ u : Fin (N * M),
      (q * 2) * u.val < B ∧
      (12 + 2 * (N * M)) +
        (q * 2) * u.val < B) :
    let G := freePurifyCircuit N M q
    Spec B
      (fun σ =>
        σ.vars "base.unary.count" = N * M ∧
        σ.vars "source.gate.i" = 11 ∧
        DescriptorPrefixes G 11 σ ∧
        σ.vars "base.wireStart" =
          12 + 2 * (N * M) ∧
        σ.vars "base.pairWidth" = q * 2)
      emitAllRootCycles
      (fun σ τ =>
        DescriptorPrefixes G
          (11 + 2 * (N * M)) τ ∧
        τ.vars "source.gate.i" =
          11 + 2 * (N * M) ∧
        τ.vars "base.unary" = N * M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((12 + 4 + 64 + 4 + 4 + 4) *
        (N * M) + 6) := by
  dsimp
  intro σ ⟨hcountσ, hcursorσ,
    hprefixσ, hstartσ, hwidthσ⟩
  let n := N * M
  let G := freePurifyCircuit N M q
  let I := RootTableInvariant N M q σ.inp σ.out
  let P := 12 + 4 + 64 + 4 + 4
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "base.unary" < n)
      rootCycleTableBody
      (fun ρ θ => I θ ∧
        θ.vars "base.unary" =
          ρ.vars "base.unary" + 1) P := by
    intro ρ ⟨⟨hcursorLe, hcountρ,
      htargetρ, hprefixρ,
      hstartρ, hwidthρ, hinρ, houtρ⟩,
      hlt⟩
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
    have hhighB : 12 + 2 * u + 1 < B := by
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
    have htargetυ : υ.vars "source.gate.i" =
        11 + 2 * u := by
      rw [hrSetup.frame_var "source.gate.i"
        (by decide)]
      exact htargetρ
    have hprefixυ : DescriptorPrefixes G
        (11 + 2 * u) υ := by
      simpa [DescriptorPrefixes, harrυ]
        using hprefixρ
    obtain ⟨κ, hrComp, hrootκ,
      hcompκ, harrκ, hinκ, houtκ⟩ :=
      (prepareRootCycleCompanion_spec
        B u (by omega) hrootB hhighB)
        υ hrootυ
    have htargetκ : κ.vars "source.gate.i" =
        11 + 2 * u := by
      rw [hrComp.frame_var "source.gate.i"
        (by decide)]
      exact htargetυ
    have hprefixκ : DescriptorPrefixes G
        (11 + 2 * u) κ := by
      simpa [DescriptorPrefixes, harrκ]
        using hprefixυ
    obtain ⟨ζ, hrPair, hprefixζ,
      htargetζ, hinζ, houtζ⟩ :=
      (emitRootCyclePair_spec i
        (by omega) hwires hgates)
        κ ⟨by simpa [hi] using htargetκ,
          by simpa [hi] using hrootκ,
          by simpa [hi] using hcompκ,
          by simpa [hi] using hprefixκ⟩
    have htargetζ' : ζ.vars "source.gate.i" =
        11 + 2 * u + 1 := by
      simpa [hi] using htargetζ
    have hnextTargetB :
        11 + 2 * (u + 1) < B := by
      have h := hgates
      omega
    have etarget :
        (Expr.var "source.gate.i").evalB B ζ =
          some (11 + 2 * u + 1) := by
      simpa [htargetζ'] using
        (evalB_var (B := B) (σ := ζ)
          (x := "source.gate.i")
          (by simpa [htargetζ'] using
            (by omega : 11 + 2 * u + 1 < B)))
    have enextTarget :
        (Expr.add (.var "source.gate.i")
          (.lit 1)).evalB B ζ =
            some (11 + 2 * u + 2) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) etarget
          (evalB_lit (by omega : 1 < B))
          (by simpa only [htargetζ',
            Bop.apply_add] using
            (by omega : 11 + 2 * u + 2 < B)))
    let η := ζ.setVar "source.gate.i"
      (11 + 2 * u + 2)
    have hrTarget : Run B
        (.assign "source.gate.i"
          (.add (.var "source.gate.i") (.lit 1)))
        ζ η 4 := by
      simpa [η, Expr.size] using
        Run.assign enextTarget
    have hunaryη : η.vars "base.unary" = u := by
      rw [hrTarget.frame_var "base.unary"
        (by decide),
        hrPair.frame_var "base.unary"
          (by decide),
        hrComp.frame_var "base.unary"
          (by decide),
        hrSetup.frame_var "base.unary"
          (by decide)]
    have eunary :
        (Expr.var "base.unary").evalB B η =
          some u := by
      simpa [hunaryη] using
        (evalB_var (B := B) (σ := η)
          (x := "base.unary")
          (by simpa [hunaryη] using
            hlt.trans hn))
    have enextUnary :
        (Expr.add (.var "base.unary")
          (.lit 1)).evalB B η =
            some (u + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eunary
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hunaryη,
            Bop.apply_add] using
            (by omega : u + 1 < B)))
    let θ := η.setVar "base.unary" (u + 1)
    have hrUnary : Run B
        (.assign "base.unary"
          (.add (.var "base.unary") (.lit 1)))
        η θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign enextUnary
    have hrBoth := hrSetup.seq
      (hrComp.seq (hrPair.seq
        (hrTarget.seq hrUnary)))
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrBoth.frame_var "base.unary.count"
          (by decide)]
        exact hcountρ
      · simp [θ, η, u]
        omega
      · simpa [θ, η, hi,
          DescriptorPrefixes] using hprefixζ
      · rw [hrBoth.frame_var "base.wireStart"
          (by decide)]
        exact hstartρ
      · rw [hrBoth.frame_var "base.pairWidth"
          (by decide)]
        exact hwidthρ
      · simpa [θ, η, hinζ, hinκ, hinυ]
          using hinρ
      · simpa [θ, η, houtζ, houtκ, houtυ]
          using houtρ
    exact ⟨θ,
      by simpa [rootCycleTableBody, P]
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
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using hcursorσ
    · simpa [Env.setVar,
        DescriptorPrefixes] using hprefixσ
    · simpa [Env.setVar] using hstartσ
    · simpa [Env.setVar] using hwidthσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, htargetτ, hprefixτ,
      _, _, hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [emitAllRootCycles, P]
      using hr,
    by simpa [hcursorτ] using hprefixτ,
    by simpa [hcursorτ] using htargetτ,
    hcursorτ, hinτ, houtτ⟩

end StrongSpernerRootCycleTableRAM
end FairDivision.FE.Hardness
