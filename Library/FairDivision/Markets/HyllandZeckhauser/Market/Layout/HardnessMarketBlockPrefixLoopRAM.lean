import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixStepRAM
import Mathlib.Tactic

/-!
# Costed full FE market-block prefix array

One fixed IMP+ loop materializes all prefix positions from a numeric
list of local block sizes.  Buyer and listed-good offsets use this same
program with different local lists.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketBlockPrefixLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketBlockPrefixWords
open MarketBlockPrefixStepRAM

variable (populations : List ℕ)

def PrefixInvariant (ρ : Env) : Prop :=
  PrefixFilled (prefixWords populations)
    (ρ.arrs "market.prefix") (ρ.vars "market.i") ∧
  ρ.arrs "market.local" = populations ∧
  ρ.vars "market.count" = populations.length ∧
  ρ.vars "market.acc" =
    prefixSum populations (ρ.vars "market.i") ∧
  ρ.vars "market.i" ≤ populations.length

/-- Initialize, scan, and store the final total at position `n`. -/
def buildBlockPrefixes : Com :=
  .seq (.assign "market.acc" (.lit 0))
    (.seq
      (.seq (.assign "market.i" (.lit 0))
        (.while
          (.lt (.var "market.i") (.var "market.count"))
          prefixStep))
      (.store "market.prefix" (.var "market.i")
        (.var "market.acc")))

theorem buildBlockPrefixes_spec
    (B : ℕ)
    (hN : populations.length + 1 < B)
    (hTotal : prefixSum populations populations.length < B) :
    Spec B
      (fun σ =>
        σ.arrs "market.local" = populations ∧
        (σ.arrs "market.prefix").length =
          populations.length + 1 ∧
        σ.vars "market.count" = populations.length)
      buildBlockPrefixes
      (fun σ τ =>
        τ.arrs "market.local" = populations ∧
        τ.arrs "market.prefix" = prefixWords populations ∧
        τ.vars "market.i" = populations.length ∧
        τ.vars "market.acc" = prefixSum populations populations.length ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (16 * populations.length + 11) := by
  let I := PrefixInvariant populations
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "market.i" < populations.length)
      prefixStep
      (fun ρ υ => I υ ∧
        υ.vars "market.i" = ρ.vars "market.i" + 1)
      12 := by
    intro ρ ⟨⟨hprefix, hlocal, hcount, hacc, _⟩, hlt⟩
    let i : Fin populations.length :=
      ⟨ρ.vars "market.i", hlt⟩
    obtain ⟨υ, hr, hp, hiυ, haccυ, hlocalυ, _, _⟩ :=
      prefixStep_run populations i B hN hTotal ρ
        rfl hacc hlocal hprefix
    have hcountυ : υ.vars "market.count" =
        populations.length := by
      rw [hr.frame_var "market.count" (by decide)]
      exact hcount
    refine ⟨υ, hr, ?_, ?_⟩
    · exact ⟨by simpa [i, hiυ] using hp,
        hlocalυ, hcountυ,
        by simpa [i, hiυ] using haccυ,
        by rw [hiυ]; exact i.isLt⟩
    · simpa [i] using hiυ
  have hle : ∀ ρ, I ρ →
      ρ.vars "market.i" ≤ populations.length := by
    exact fun _ hI => hI.2.2.2.2
  have hcount : ∀ ρ, I ρ →
      ρ.vars "market.count" = populations.length :=
    fun _ hI => hI.2.2.1
  have hloop := Spec.forRangeZero
    "market.i" "market.count" I populations.length 12
    (by omega) hle hcount hstep
  intro σ ⟨hlocal, hlen, hcountσ⟩
  let υ := σ.setVar "market.acc" 0
  have hrAccZero : Run B
      (.assign "market.acc" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := σ)
        (by omega)))
  have hpre : I (υ.setVar "market.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hlen' :
          (υ.arrs "market.prefix").length =
            (prefixWords populations).length := by
        simpa [υ, prefixWords_length] using hlen
      simpa [I, Env.setVar] using
        (PrefixFilled.zero (prefixWords populations)
          (υ.arrs "market.prefix") hlen')
    · simpa [I, υ] using hlocal
    · simpa [I, υ, Env.setVar] using hcountσ
    · simp [I, υ, Env.setVar, prefixSum_zero]
    · simp [υ, Env.setVar]
  obtain ⟨θ, hrLoop, hIθ, hiθ⟩ := hloop υ hpre
  have haccθ : θ.vars "market.acc" =
      prefixSum populations populations.length := by
    simpa only [hiθ] using hIθ.2.2.2.1
  have hiB : populations.length < B := by omega
  have hiEval : (Expr.var "market.i").evalB B θ =
      some populations.length := by
    simpa only [hiθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "market.i") (by simpa only [hiθ] using hiB))
  have haccEval : (Expr.var "market.acc").evalB B θ =
      some (prefixSum populations populations.length) := by
    simpa only [haccθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "market.acc")
        (by simpa only [haccθ] using hTotal))
  have hiArr : populations.length <
      (θ.arrs "market.prefix").length := by
    have hlen := hIθ.1.1
    simp only [prefixWords_length] at hlen
    omega
  let τ := θ.setArr "market.prefix"
    populations.length (prefixSum populations populations.length)
  have hrFinal : Run B
      (.store "market.prefix" (.var "market.i")
        (.var "market.acc")) θ τ 3 := by
    simpa [τ, Expr.size] using
      (Run.store hiEval haccEval hiArr)
  have htarget :
      (prefixWords populations)[populations.length]'(by
        simp [prefixWords_length]) =
        prefixSum populations populations.length := by
    simpa using prefixWords_at populations
      ⟨populations.length, by omega⟩
  have hfilled : PrefixFilled (prefixWords populations)
      (τ.arrs "market.prefix")
      (prefixWords populations).length := by
    have hlt : populations.length <
        (prefixWords populations).length := by
      simp [prefixWords_length]
    have hstep := PrefixFilled.step
      (prefixWords populations)
      (θ.arrs "market.prefix") populations.length
      (by simpa [hiθ] using hIθ.1) hlt
    simpa [τ, Env.setArr, prefixWords_length,
      htarget] using hstep
  have hprefixτ : τ.arrs "market.prefix" =
      prefixWords populations :=
    PrefixFilled.finish _ _ hfilled
  have hlocalτ : τ.arrs "market.local" = populations := by
    rw [hrFinal.frame_arr "market.local" (by decide)]
    exact hIθ.2.1
  refine ⟨τ, ?_, hlocalτ,
    hprefixτ, ?_, ?_, ?_, ?_⟩
  · have hr := hrAccZero.seq (hrLoop.seq hrFinal)
    simpa [buildBlockPrefixes, Nat.add_assoc] using
      hr.mono (by omega)
  · simpa [τ] using hiθ
  · simpa [τ] using haccθ
  · exact (hrFinal.frame_inp (by decide)).trans
      ((hrLoop.frame_inp (by decide)).trans
        (hrAccZero.frame_inp (by decide)))
  · exact (hrFinal.out_eq (by decide)).trans
      ((hrLoop.out_eq (by decide)).trans
        (hrAccZero.out_eq (by decide)))

end MarketBlockPrefixLoopRAM
end FairDivision.FE.Hardness
