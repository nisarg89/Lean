import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingRawPromised
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHardnessCeiling
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHardnessFairness
import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairCoreFP

/-!
# Exact hardness from the actual promised ordinary-word source

This is the direct implementation parent for the current four exact-rational
fPO hardness claims. The source producer maps EVERY original input to a valid
normalized square table. Replication therefore consumes that actual promise:
no arbitrary-source validity recognizer or grouped-packet reader is needed.

The remaining computational children are precisely the ordinary rational
replication word maps and the ordinary owner-word histogram/count-Q decoder.
Their equations refer to the existing codecs and hold for EVERY canonical
allocation, not just fair or balanced outputs. The mathematical PO lift,
fairness amplification and copy ceiling are the already checked providers.

The reduction retains the ORIGINAL input when calling the old source decoder.
It recomputes the normalized source only for the histogram decoder. Both are
actual FP compositions; no abstract runtime or alternate encoding is assumed.
This conditional parent is not an unconditional hardness certificate.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.CurrentExactHardness.PromisedRaw

open FairDivision FairDivision.FE
open GameTheory.Complexity GameTheory.Complexity.Backend
open FEBlueprint.NormalizedSourceFromExisting

abbrev Word := List Bool

/-- The exact two ordinary-codec workers of the paper construction. Goods
and chores differ only in their entry transformation; both fairness modes
use the SAME instance map and SAME count/Q answer map. -/
structure OrdinaryReplicationPrograms (f : Polynomial ℚ) where
  replicate : Sign → Word → Word
  replicate_mem_FP : ∀ sign, replicate sign ∈ _root_.Complexity.FP
  replicate_on_source : ∀ (sign : Sign) (n : ℕ) (hn : 0 < n)
    (u : Fin n → Fin n → ℚ), Normalized u →
    replicate sign (rationalInstanceBits u) =
      SpernerPublicAllocationRelation.source (replicatedInstance f sign hn u)
  histogram : Word → Word
  histogram_mem_FP : histogram ∈ _root_.Complexity.FP
  histogram_on_owner : ∀ (n : ℕ) (hn : 0 < n)
    (u : Fin n → Fin n → ℚ), Normalized u →
    ∀ A : Allocation n (n * copies f n),
    histogram (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) =
      rationalInstanceBits (aggregate A)

/-- An actual every-answer search reduction from the promised source's
ORIGINAL relation, using ONE canonical table witness together with its
explicit implementation-domain invariant P. The invariant is an actual
producer property, not a restriction on the four final target relations.
The labeled-copy construction and fractional-improvement proof are unchanged. -/
def reductionWithPromise {R : Word → Word → Prop} {f : Polynomial ℚ}
    (upstream : PPADHard R) (source : PromisedRawSourceReduction R f)
    (P : ∀ {n : ℕ}, (Fin n → Fin n → ℚ) → Prop)
    (hOutput : ∀ input, ∃ (n : ℕ) (hn : 0 < n) (u : Fin n → Fin n → ℚ),
      Normalized u ∧ P u ∧ source.reduction.instanceMap input = rationalInstanceBits u)
    (replicate : Sign → Word → Word)
    (replicate_FP : ∀ sign, replicate sign ∈ _root_.Complexity.FP)
    (replicate_eq : ∀ (sign : Sign) (n : ℕ) (hn : 0 < n)
      (u : Fin n → Fin n → ℚ), Normalized u → P u →
      replicate sign (rationalInstanceBits u) =
        SpernerPublicAllocationRelation.source (replicatedInstance f sign hn u))
    (histogram : Word → Word) (histogram_FP : histogram ∈ _root_.Complexity.FP)
    (histogram_eq : ∀ (n : ℕ) (hn : 0 < n) (u : Fin n → Fin n → ℚ),
      Normalized u → ∀ A : Allocation n (n * copies f n),
      histogram (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) =
        rationalInstanceBits (aggregate A))
    (sign : Sign) (mode : Fairness) :
    SearchReduction R (targetRelation sign mode) where
  instanceMap := replicate sign ∘ source.reduction.instanceMap
  instanceMap_mem_FP := _root_.Complexity.mem_FP_comp
    source.reduction.instanceMap_mem_FP (replicate_FP sign)
  decode := fun v => source.reduction.decode ![v 0,
    histogram (_root_.Complexity.pair (source.reduction.instanceMap (v 0)) (v 1))]
  decode_mem_FPn := by
    have hSource : _root_.Complexity.Cobham
        (fun v : Fin 2 → Word => source.reduction.instanceMap (v 0)) :=
      _root_.Complexity.Cobham.comp
        (_root_.Complexity.FP_subset_CobhamFP source.reduction.instanceMap_mem_FP)
        (fun _ => .proj 0)
    have hHistogram : _root_.Complexity.Cobham
        (fun v : Fin 2 → Word => histogram (_root_.Complexity.pair (v 0) (v 1))) :=
      _root_.Complexity.Cobham.cobham_iff_FPn.mpr
        (Hardness.PublicAnswerPairFP.paired_mem_FPn histogram_FP)
    exact _root_.Complexity.Cobham.cobham_iff_FPn.mp
      (_root_.Complexity.Cobham.comp₂
        (_root_.Complexity.Cobham.cobham_iff_FPn.mpr source.reduction.decode_mem_FPn)
        (.proj 0)
        (_root_.Complexity.Cobham.comp₂ hHistogram hSource (.proj 1)))
  sound := by
    intro input answer hTarget
    obtain ⟨n, hn, u, hu, hP, hInput⟩ := hOutput input
    change targetRelation sign mode
      (replicate sign (source.reduction.instanceMap input)) answer at hTarget
    rw [hInput, replicate_eq sign n hn u hu hP] at hTarget
    have hAccepted := (target_on_source sign mode _
      (replicated_allowed f sign hn u hu) answer).mp hTarget
    change ∃ A : Allocation n (n * copies f n),
      answer = allocationBits A ∧
        TargetProperties mode (replicatedInstance f sign hn u) A at hAccepted
    obtain ⟨A, hWord, hA⟩ := hAccepted
    have hCount : histogram
        (_root_.Complexity.pair (source.reduction.instanceMap input) answer) =
        rationalInstanceBits (aggregate A) := by
      rw [hInput, hWord, histogram_eq n hn u hu A]
    change R input (source.reduction.decode ![input,
      histogram (_root_.Complexity.pair (source.reduction.instanceMap input) answer)])
    apply source.reduction.sound input
    rw [hCount, hInput]
    exact Or.inr ⟨n, hn, u, hu, rfl, aggregate A, rfl,
      sourceAnswer_of_target f (source.hardness upstream)
        (ceiling_arithmetic f source.delta_pos) fairness_children sign mode hn u hu A hA⟩

/-- Preserve the original all-normalized programs API unchanged. It is the
True-invariant specialization of the single soundness/composition proof. -/
def reduction {R : Word → Word → Prop} {f : Polynomial ℚ}
    (upstream : PPADHard R) (source : PromisedRawSourceReduction R f)
    (programs : OrdinaryReplicationPrograms f) (sign : Sign) (mode : Fairness) :
    SearchReduction R (targetRelation sign mode) :=
  reductionWithPromise upstream source (fun {_} _ => True)
    (fun input => by
      obtain ⟨n, hn, u, hu, hWord⟩ := source.output_valid input
      exact ⟨n, hn, u, hu, trivial, hWord⟩)
    programs.replicate programs.replicate_mem_FP
    (fun sign n hn u hu _ => programs.replicate_on_source sign n hn u hu)
    programs.histogram programs.histogram_mem_FP programs.histogram_on_owner sign mode

/-- Assemble all FOUR exact rational-fPO targets from one actual promised
source, its upstream hardness, and the two native word workers. No final
hardness conclusion or every-answer soundness theorem is assumed as a child. -/
theorem exact_hardness_from_promised_raw
    {R : Word → Word → Prop} {f : Polynomial ℚ}
    (upstream : PPADHard R) (source : PromisedRawSourceReduction R f)
    (programs : OrdinaryReplicationPrograms f) : ExactHardnessStatement := by
  have each (sign : Sign) (mode : Fairness) : PPADHard (targetRelation sign mode) := by
    intro S hS
    obtain ⟨toOriginal⟩ := upstream S hS
    exact ⟨toOriginal.trans (reduction upstream source programs sign mode)⟩
  exact ⟨each .goods .deletion, each .goods .swap,
    each .chores .deletion, each .chores .swap⟩

end FEBlueprint.CurrentExactHardness.PromisedRaw

#print axioms FEBlueprint.CurrentExactHardness.PromisedRaw.reductionWithPromise
#print axioms FEBlueprint.CurrentExactHardness.PromisedRaw.reduction
#print axioms FEBlueprint.CurrentExactHardness.PromisedRaw.exact_hardness_from_promised_raw
