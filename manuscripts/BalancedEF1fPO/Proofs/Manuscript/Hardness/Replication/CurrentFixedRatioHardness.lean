import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.CurrentPromisedRawHardness
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingRatioInvariant
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.CurrentGoodsReplicationFP
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.CurrentChoresReplicationFP
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentOrdinaryHistogramFP

/-!
# Actual native replication programs on the actual fixed-ratio source

This file discharges the native word-worker children: existing ordinary
headers and copy loops for goods; the exact q-2 lookup on the actual finite
source alphabet for chores; and the full raw-owner histogram/count-Q decoder.
The only remaining assumptions are the actual promised upstream source and
its PPAD hardness. No generic arbitrary-source validator/reader or binary
arithmetic service is postulated.

The reduction is retained as DATA with its canonical allowed/divisible image
promise, so native separate-fairness and simultaneous-fairness relations can
be retargeted without losing that range. The four final restricted interval
relations are exactly CurrentExactHardness.ExactHardnessStatement.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.CurrentExactHardness.FixedRatio

open FairDivision FairDivision.FE
open GameTheory.Complexity GameTheory.Complexity.Backend
open FEBlueprint.NormalizedSourceFromExisting

abbrev Word := List Bool

/-- Same paper table map, with the only sign-dependent entry operation. -/
def replicate (T : ℕ) (c : ℚ) : Sign → Word → Word
  | .goods => GoodsReplication.replicate (Polynomial.X + Polynomial.C c)
  | .chores => ChoresReplication.replicate T (Polynomial.X + Polynomial.C c)

theorem replicate_FP (T : ℕ) (c : ℚ) (hc : 0 ≤ c) (sign : Sign) :
    replicate T c sign ∈ Complexity.FP := by
  cases sign with
  | goods => exact GoodsReplication.linear_replicate_mem_FP c hc
  | chores => exact ChoresReplication.linear_replicate_mem_FP T c hc

theorem replicate_on_source (T : ℕ) (c : ℚ) (sign : Sign) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (hEntries : ∀ i g, u i g ∈ ratioAlphabet T) :
    replicate T c sign (rationalInstanceBits u) = SpernerPublicAllocationRelation.source
      (replicatedInstance (Polynomial.X + Polynomial.C c) sign hn u) := by
  cases sign with
  | goods => exact GoodsReplication.replicate_on_source _ hn u
  | chores => exact ChoresReplication.replicate_on_source T _ hn u hEntries

/-- The actual composite reduction, not only an existential hardness proof.
The fixed alphabet is a producer invariant, never a final-target restriction. -/
def reduction {R : Word → Word → Prop} {T : ℕ} {c : ℚ}
    (upstream : PPADHard R) (hc : 0 ≤ c)
    (source : FixedRatioPromisedRawSourceReduction T R (Polynomial.X + Polynomial.C c))
    (sign : Sign) (mode : Fairness) : SearchReduction R (targetRelation sign mode) :=
  PromisedRaw.reductionWithPromise upstream source.source
    (fun {_} u => ∀ i g, u i g ∈ ratioAlphabet T)
    source.output_ratio_valid
    (replicate T c) (replicate_FP T c hc)
    (fun sign _n hn u _hu hEntries => replicate_on_source T c sign hn u hEntries)
    (OrdinaryHistogram.decode (Polynomial.X + Polynomial.C c))
    (OrdinaryHistogram.linear_decode_mem_FP c hc)
    (fun _n hn u _hu A => OrdinaryHistogram.decode_on_owner _ hn u A)
    sign mode

/-- Retain the actual output-range promise, including literal n-divides-m.
This is what retargeting to the native allocation relations must consume. -/
theorem reduction_image {R : Word → Word → Prop} {T : ℕ} {c : ℚ}
    (upstream : PPADHard R) (hc : 0 ≤ c)
    (source : FixedRatioPromisedRawSourceReduction T R (Polynomial.X + Polynomial.C c))
    (sign : Sign) (mode : Fairness) (input : Word) :
    ∃ I : SpernerPublicAllocationRelation.Instance, Allowed sign I ∧
      (reduction upstream hc source sign mode).instanceMap input =
        SpernerPublicAllocationRelation.source I := by
  obtain ⟨n, hn, u, hu, hEntries, hInput⟩ := source.output_ratio_valid input
  refine ⟨replicatedInstance (Polynomial.X + Polynomial.C c) sign hn u,
    replicated_allowed _ sign hn u hu, ?_⟩
  change replicate T c sign (source.source.reduction.instanceMap input) = _
  rw [hInput, replicate_on_source T c sign hn u hEntries]

/-- All four current exact-rational targets, with every native replication
and histogram worker supplied above. Only upstream source data remain. -/
theorem exact_hardness {R : Word → Word → Prop} {T : ℕ} {c : ℚ}
    (upstream : PPADHard R) (hc : 0 ≤ c)
    (source : FixedRatioPromisedRawSourceReduction T R (Polynomial.X + Polynomial.C c)) :
    ExactHardnessStatement := by
  have each (sign : Sign) (mode : Fairness) : PPADHard (targetRelation sign mode) := by
    intro S hS
    obtain ⟨toOriginal⟩ := upstream S hS
    exact ⟨toOriginal.trans (reduction upstream hc source sign mode)⟩
  exact ⟨each .goods .deletion, each .goods .swap,
    each .chores .deletion, each .chores .swap⟩

/-- Concrete normalization/tolerance constructors discharge even the fixed
ratio source enrichment; the actual OLD source hardness reduction and its
all-original-word valid-output promise remain explicit, as they must. -/
theorem exact_hardness_from_old_promised
    {R : Word → Word → Prop} (upstream : PPADHard R)
    (T : ℕ) (ε : ℝ) (hε : 0 < ε)
    (old : SearchReduction R (Hardness.DivisiblePublicRelations.publicGoodsEF T ε))
    (old_valid : ∀ input,
      Hardness.DivisiblePublicRelations.goodsValid T ε (old.instanceMap input)) :
    ExactHardnessStatement := by
  obtain ⟨c, hc, ⟨source⟩⟩ := exists_linear_fixed_ratio_raw_source T ε hε old old_valid
  exact exact_hardness upstream hc source

end FEBlueprint.CurrentExactHardness.FixedRatio

#print axioms FEBlueprint.CurrentExactHardness.FixedRatio.reduction
#print axioms FEBlueprint.CurrentExactHardness.FixedRatio.reduction_image
#print axioms FEBlueprint.CurrentExactHardness.FixedRatio.exact_hardness_from_old_promised
