import Algorithms.Complexity.WordPrograms.HardnessGraphArrayCopyStepRAM
import Mathlib.Tactic

/-!
# Counted array copy for FE graph phases

The source, transpose, and scanner work arrays may have different
names.  This fixed counted program copies any represented numeric list
between two distinct named arrays, preserving its source and both
tapes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphArrayCopyLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix GraphArrayCopyStepRAM

/-- Initialize the cursor, then copy every entry. -/
def copyArray (src dst : String) : Com :=
  .seq (.assign "copy.i" (.lit 0))
    (.while (.lt (.var "copy.i") (.var "copy.count"))
      (copyStep src dst))

def CopyInvariant (src dst : String)
    (target : List ℕ) (ρ : Env) : Prop :=
  PrefixFilled target (ρ.arrs dst) (ρ.vars "copy.i") ∧
  ρ.arrs src = target ∧
  ρ.vars "copy.count" = target.length

theorem copyArray_spec
    (src dst : String) (hneq : src ≠ dst)
    (target : List ℕ) (B : ℕ)
    (hNB : target.length < B)
    (hword : ∀ w ∈ target, w < B) :
    Spec B
      (fun σ =>
        (σ.arrs dst).length = target.length ∧
        σ.arrs src = target ∧
        σ.vars "copy.count" = target.length)
      (copyArray src dst)
      (fun σ τ =>
        τ.arrs dst = target ∧
        τ.arrs src = target ∧
        τ.vars "copy.i" = target.length ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (12 * target.length + 6) := by
  let I := CopyInvariant src dst target
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "copy.i" < target.length)
      (copyStep src dst)
      (fun ρ υ => I υ ∧
        υ.vars "copy.i" = ρ.vars "copy.i" + 1)
      8 := by
    intro ρ ⟨⟨hprefix, hsrc, hcount⟩, hlt⟩
    let i : Fin target.length := ⟨ρ.vars "copy.i", hlt⟩
    obtain ⟨υ, hr, hp, hiυ, hsrcυ, _, _⟩ :=
      copyStep_run src dst hneq target i B hNB hword
        ρ rfl hsrc hprefix
    have hcountυ : υ.vars "copy.count" =
        target.length := by
      rw [hr.frame_var "copy.count" (by simp [copyStep, Com.wvars])]
      exact hcount
    refine ⟨υ, hr, ?_, ?_⟩
    · exact ⟨by simpa [i, hiυ] using hp,
        hsrcυ, hcountυ⟩
    · simpa [i] using hiυ
  have hle : ∀ ρ, I ρ →
      ρ.vars "copy.i" ≤ target.length :=
    fun _ hI => hI.1.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "copy.count" = target.length :=
    fun _ hI => hI.2.2
  have hloop := Spec.forRangeZero
    "copy.i" "copy.count" I target.length 8
    hNB hle hcount hstep
  intro σ ⟨hlen, hsrc, hcountσ⟩
  have hpre : I (σ.setVar "copy.i" 0) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [I, Env.setVar] using
        (PrefixFilled.zero target (σ.arrs dst) hlen)
    · simpa [I, Env.setVar] using hsrc
    · simpa [I, Env.setVar] using hcountσ
  obtain ⟨τ, hr, hIτ, hiτ⟩ := hloop σ hpre
  have hdst : τ.arrs dst = target := by
    apply PrefixFilled.finish
    simpa only [hiτ] using hIτ.1
  refine ⟨τ, ?_, hdst, hIτ.2.1,
    hiτ, ?_, ?_⟩
  · simpa [copyArray] using hr
  · exact hr.frame_inp (by simp [copyStep, Com.reads])
  · exact hr.out_eq (by simp [copyStep, Com.NoWrite])

end GraphArrayCopyLoopRAM
end FairDivision.FE.Hardness
