import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSegmentCopyStepRAM
import Mathlib.Tactic

/-!
# Copy one local descriptor block into a global market field

The same fixed counted program copies buyer kinds, owners, targets,
good kinds, and good owners. Its source is allowed to have a physical
suffix beyond the logical block, so every vertex can reuse one uniformly
sized scratch array. The destination is the global field array, and
the proof retains its completed prefix.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketSegmentCopyLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketSegmentCopyStepRAM

def copySegment (src dst : String) : Com :=
  .seq (.assign "segment.i" (.lit 0))
    (.while (.lt (.var "segment.i")
      (.var "segment.count"))
      (copySegmentStep src dst))

def SegmentInvariant (src dst : String)
    (target «local» : List ℕ) (base : ℕ)
    (ρ : Env) : Prop :=
  PrefixFilled target (ρ.arrs dst)
      (base + ρ.vars "segment.i") ∧
  SourcePrefix src «local» ρ ∧
  ρ.vars "segment.base" = base ∧
  ρ.vars "segment.count" = «local».length ∧
  ρ.vars "segment.i" ≤ «local».length

theorem copySegment_spec
    (src dst : String) (hneq : src ≠ dst)
    (target «local» : List ℕ) (base B : ℕ)
    (hsegment : TargetSegment target «local» base)
    (hNB : target.length < B)
    (hword : ∀ w ∈ «local», w < B) :
    Spec B
      (fun σ =>
        PrefixFilled target (σ.arrs dst) base ∧
        SourcePrefix src «local» σ ∧
        σ.vars "segment.base" = base ∧
        σ.vars "segment.count" = «local».length)
      (copySegment src dst)
      (fun σ τ =>
        PrefixFilled target (τ.arrs dst)
          (base + «local».length) ∧
        SourcePrefix src «local» τ ∧
        τ.vars "segment.i" = «local».length ∧
        τ.vars "segment.base" = base ∧
        τ.vars "segment.count" = «local».length ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (14 * «local».length + 6) := by
  let I := SegmentInvariant src dst target «local» base
  have hlocalB : «local».length < B := by
    have hle := hsegment.1
    omega
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "segment.i" < «local».length)
      (copySegmentStep src dst)
      (fun ρ υ => I υ ∧
        υ.vars "segment.i" =
          ρ.vars "segment.i" + 1)
      10 := by
    intro ρ ⟨⟨hp, hs, hb, hc, _⟩, hlt⟩
    let i : Fin «local».length :=
      ⟨ρ.vars "segment.i", hlt⟩
    obtain ⟨υ, hr, hpυ, hiυ, hbυ,
      hsυ, _, _⟩ :=
      copySegmentStep_run src dst hneq
        target «local» base hsegment i B
        hNB hword ρ rfl hb hs hp
    have hcυ : υ.vars "segment.count" =
        «local».length := by
      rw [hr.frame_var "segment.count" (by simp [copySegmentStep,Com.wvars])]
      exact hc
    refine ⟨υ, hr, ?_, ?_⟩
    · refine ⟨?_, hsυ, hbυ, hcυ, ?_⟩
      · rw [hiυ]
        exact hpυ
      · rw [hiυ]
        exact Nat.succ_le_of_lt hlt
    · simpa [i] using hiυ
  have hle : ∀ ρ, I ρ →
      ρ.vars "segment.i" ≤ «local».length :=
    fun _ hI => hI.2.2.2.2
  have hcount : ∀ ρ, I ρ →
      ρ.vars "segment.count" = «local».length :=
    fun _ hI => hI.2.2.2.1
  have hloop := Spec.forRangeZero
    "segment.i" "segment.count" I
    «local».length 10 hlocalB hle hcount hstep
  intro σ ⟨hp, hs, hb, hc⟩
  have hpre : I (σ.setVar "segment.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [I, Env.setVar] using hp
    · simpa [I, SourcePrefix, Env.setVar]
        using hs
    · simpa [I, Env.setVar] using hb
    · simpa [I, Env.setVar] using hc
    · simp [Env.setVar]
  obtain ⟨τ, hr, hIτ, hiτ⟩ := hloop σ hpre
  refine ⟨τ, ?_, ?_, hIτ.2.1,
    hiτ, hIτ.2.2.1,
    hIτ.2.2.2.1, ?_, ?_⟩
  · simpa [copySegment] using hr
  · simpa [hiτ] using hIτ.1
  · exact hr.frame_inp (by simp [copySegmentStep,Com.reads])
  · exact hr.out_eq (by simp [copySegmentStep,Com.NoWrite])

end MarketSegmentCopyLoopRAM
end FairDivision.FE.Hardness
