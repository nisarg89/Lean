import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketFlatWordStepRAM
import Mathlib.Tactic

/-!
# Counted rectangular expansion of one descriptor field

This shared IMP+ loop expands one short buyer or good field into the
flat row-major array read by the existing three-value tag selector.
The buyer case uses quotient addresses and the good case uses
remainder addresses.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketFlatWordLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketFlatSourceIndexRAM MarketFlatWordStepRAM
open MarketTagArrayPrefix

/-- Zero the cell cursor and fill every flat address. -/
def expandWordArray (a : Axis)
    (src dst : String) : Com :=
  .seq (.assign "market.cell" (.lit 0))
    (.while
      (.lt (.var "market.cell")
        (.var "market.count"))
      (copyExpandedWord a src dst))

def ExpandInvariant (a : Axis) (src dst : String)
    (source : List ℕ) (N : ℕ) (ρ : Env) : Prop :=
  PrefixFilled (a.targetWords source N)
    (ρ.arrs dst) (ρ.vars "market.cell") ∧
  ρ.arrs src = source ∧
  ρ.vars "market.size" = N ∧
  ρ.vars "market.count" = N * N

theorem expandWordArray_spec
    (a : Axis) (src dst : String)
    (hsrcDst : src ≠ dst)
    (source : List ℕ) (N B : ℕ)
    (hlen : source.length = N)
    (hNB : N * N < B)
    (hword : ∀ w ∈ source, w < B) :
    Spec B
      (fun σ =>
        σ.arrs src = source ∧
        (σ.arrs dst).length = N * N ∧
        σ.vars "market.size" = N ∧
        σ.vars "market.count" = N * N)
      (expandWordArray a src dst)
      (fun σ τ =>
        τ.arrs dst = a.targetWords source N ∧
        τ.arrs src = source ∧
        τ.vars "market.size" = N ∧
        τ.vars "market.count" = N * N ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((11 + (sourceIndexExpr a).size) + 4) *
        (N * N) + 6) := by
  let I := ExpandInvariant a src dst source N
  let K := 11 + (sourceIndexExpr a).size
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "market.cell" < N * N)
      (copyExpandedWord a src dst)
      (fun ρ υ => I υ ∧
        υ.vars "market.cell" =
          ρ.vars "market.cell" + 1)
      K := by
    intro ρ ⟨⟨hprefix, hsrc, hsize,
      hcount⟩, hlt⟩
    let i := ρ.vars "market.cell"
    obtain ⟨υ, hr, hprefixυ, hnext,
      hsrcυ, hsizeυ, _, _⟩ :=
      copyExpandedWord_run a src dst hsrcDst
        source N i B hlen hNB hlt hword
        ρ rfl hsize hsrc hprefix
    have hcountυ : υ.vars "market.count" =
        N * N := by
      rw [hr.frame_var "market.count" (by simp [copyExpandedWord,Com.wvars])]
      exact hcount
    refine ⟨υ, by simpa [K] using hr, ?_, ?_⟩
    · exact ⟨by simpa [i, hnext] using hprefixυ,
        hsrcυ, hsizeυ, hcountυ⟩
    · simpa [i] using hnext
  have hle : ∀ ρ, I ρ →
      ρ.vars "market.cell" ≤ N * N := by
    intro ρ hI
    have h := hI.1.2.1
    simpa [a.targetWords_length source N hlen]
      using h
  have hcount : ∀ ρ, I ρ →
      ρ.vars "market.count" = N * N :=
    fun _ hI => hI.2.2.2
  have hloop := Spec.forRangeZero
    "market.cell" "market.count" I
    (N * N) K hNB hle hcount hstep
  intro σ ⟨hsrc, hdstLen,
    hsize, hcountσ⟩
  have hpre : I (σ.setVar "market.cell" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htargetLen :=
        a.targetWords_length source N hlen
      have hlen' : (σ.arrs dst).length =
          (a.targetWords source N).length := by
        simpa [htargetLen] using hdstLen
      simpa [I, Env.setVar] using
        (PrefixFilled.zero
          (a.targetWords source N)
          (σ.arrs dst) hlen')
    · simpa [I, Env.setVar] using hsrc
    · simpa [I, Env.setVar] using hsize
    · simpa [I, Env.setVar] using hcountσ
  obtain ⟨τ, hr, hIτ, hiτ⟩ := hloop σ hpre
  have hdst : τ.arrs dst =
      a.targetWords source N := by
    apply PrefixFilled.finish
    simpa [a.targetWords_length source N hlen,
      hiτ] using hIτ.1
  refine ⟨τ, ?_, hdst, hIτ.2.1,
    hIτ.2.2.1, hIτ.2.2.2, ?_, ?_⟩
  · simpa [expandWordArray, K, Nat.add_assoc]
      using hr
  · exact hr.frame_inp (by simp [copyExpandedWord,Com.reads])
  · exact hr.out_eq (by simp [copyExpandedWord,Com.NoWrite])

end MarketFlatWordLoopRAM
end FairDivision.FE.Hardness
