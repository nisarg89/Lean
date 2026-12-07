import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExactReplicationLift
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicAllocationRelation
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessReplicatedRationalCounts
import GameTheoryComplexity.PPAD.Defs
import GameTheoryComplexity.Backend.SearchReduction

/-!
# Current exact rational-fPO hardness: an ordinary-codec conditional parent

Manuscript: `thm:tv-source` and `thm:exact-balanced-hardness`, commit
01aad738bb43311e6f71ec684395b92969a950d5. This uses the EXISTING public
rational table and owner encodings, not ComputationalModel's proposed codec.
The output matching uses that same existing `rationalInstanceBits` format.

The external normalized matching hardness, two immediate fairness estimates,
the ceiling arithmetic and the polynomial replication programs are explicit
children. The actual fractional PO transfer is proved in ExactReplicationLift.
The parent below builds every-answer SearchReductions and composes them with
the external source hardness. No final target-hardness assumption occurs.

The genuine class and reduction owners are imported directly after the
parent-authorized declaration-only split. Their original names and definition
bodies are retained. This parent remains unverified until its focused gate.
-/

set_option autoImplicit false

noncomputable section

namespace FEBlueprint.CurrentExactHardness

open FairDivision FairDivision.FE FairDivision.FE.Hardness
open GameTheory.Complexity GameTheory.Complexity.Backend
open FairDivision.FE.SpernerExactToIntegralHardness

inductive Sign where
  | goods
  | chores

inductive Fairness where
  | deletion
  | swap

/-- Exactly the two intervals in the current detailed hardness theorem. -/
def Allowed (sign : Sign) (I : SpernerPublicAllocationRelation.Instance) : Prop :=
  I.n ∣ I.m ∧ match sign with
  | .goods => ∀ i g, 0 ≤ I.values i g ∧ I.values i g ≤ 1
  | .chores => ∀ i g, -2 ≤ I.values i g ∧ I.values i g ≤ -1

abbrev realValues (I : SpernerPublicAllocationRelation.Instance) : Fin I.n → Fin I.m → ℝ :=
  fun i g => (I.values i g : ℝ)

def Fair (mode : Fairness) (I : SpernerPublicAllocationRelation.Instance)
    (A : Allocation I.n I.m) : Prop :=
  match mode with
  | .deletion => IsEF11 (additiveAsBundleValue (realValues I)) A
  | .swap => IsSwapEF (realValues I) A

def TargetProperties (mode : Fairness) (I : SpernerPublicAllocationRelation.Instance)
    (A : Allocation I.n I.m) : Prop :=
  IsBalanced A ∧ IsConstrainedFPO (realValues I) A ∧ Fair mode I A

/-- Ordinary canonical input and owner output. Off-promise or malformed
instances have exactly the explicit empty fallback answer. -/
def targetRelation (sign : Sign) (mode : Fairness)
    (input answer : List Bool) : Prop :=
  match SpernerPublicAllocationRelation.decode input with
  | none => answer = []
  | some I => (¬ Allowed sign I ∧ answer = []) ∨
      (Allowed sign I ∧ ∃ A : Allocation I.n I.m,
        answer = allocationBits A ∧ TargetProperties mode I A)

theorem target_on_source (sign : Sign) (mode : Fairness) (I : SpernerPublicAllocationRelation.Instance)
    (hI : Allowed sign I) (answer : List Bool) :
    targetRelation sign mode (SpernerPublicAllocationRelation.source I) answer ↔
      ∃ A : Allocation I.n I.m,
        answer = allocationBits A ∧ TargetProperties mode I A := by
  simp [targetRelation, hI]

/-- Source normalization allows an all-zero row, as the paper does. -/
def Normalized {n : ℕ} (u : Fin n → Fin n → ℚ) : Prop :=
  (∀ i g, 0 ≤ u i g ∧ u i g ≤ 1) ∧
  ∀ i, (∀ g, u i g = 0) ∨ ∃ g, u i g = 1

/-- The fixed polynomial belongs to the external source theorem, and is
chosen before the agent count or any input table. -/
def delta (f : Polynomial ℚ) (n : ℕ) : ℚ := (f.eval (n : ℚ))⁻¹

def copies (f : Polynomial ℚ) (n : ℕ) : ℕ :=
  ⌈4 * (n : ℚ) / delta f n⌉₊

def sourceValid (input : List Bool) : Prop :=
  ∃ (n : ℕ) (_hn : 0 < n) (u : Fin n → Fin n → ℚ),
    Normalized u ∧ input = rationalInstanceBits u

/-- Real doubly stochastic PO is required even though the output coordinates
are rational. This is the source theorem's exact, not approximate, PO. -/
def SourceAnswer (f : Polynomial ℚ) {n : ℕ}
    (u x : Fin n → Fin n → ℚ) : Prop :=
  IsMatchingPO (fun i g => (u i g : ℝ)) (fun i g => (x i g : ℝ)) ∧
  ∀ i j, crossValue (fun a g => (u a g : ℝ)) (fun a g => (x a g : ℝ)) i j ≤
    (1 + (delta f n : ℝ)) *
      crossValue (fun a g => (u a g : ℝ)) (fun a g => (x a g : ℝ)) i i

/-- The source and its rational matching answer use existing ordinary table
words. No price vector, auxiliary certificate or inflated length is added. -/
def sourceRelation (f : Polynomial ℚ) (input answer : List Bool) : Prop :=
  (¬ sourceValid input ∧ answer = []) ∨
  ∃ (n : ℕ) (_hn : 0 < n) (u : Fin n → Fin n → ℚ),
    Normalized u ∧ input = rationalInstanceBits u ∧
    ∃ x : Fin n → Fin n → ℚ,
      answer = rationalInstanceBits x ∧ SourceAnswer f u x

/-- Precisely the external normalized approximate-EF + exact-PO source
hardness, not a field assuming any of the four target hardness conclusions. -/
structure NormalizedSourceHardness (f : Polynomial ℚ) : Prop where
  delta_pos : ∀ n, 0 < n → 0 < delta f n
  delta_le_one : ∀ n, 0 < n → delta f n ≤ 1
  hard : PPADHard (sourceRelation f)

def shift : Sign → ℚ
  | .goods => 0
  | .chores => 2

/-- The literal paper construction, using the existing public Instance and
existing good/copy ordering. There are exactly n*Q items. -/
def replicatedInstance (f : Polynomial ℚ) (sign : Sign)
    {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ) : SpernerPublicAllocationRelation.Instance where
  n := n
  m := n * copies f n
  positive := hn
  values i h := u i (finProdFinEquiv.symm h).1 - shift sign

theorem replicated_allowed (f : Polynomial ℚ) (sign : Sign)
    {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ) (hu : Normalized u) :
    Allowed sign (replicatedInstance f sign hn u) := by
  refine ⟨dvd_mul_right n (copies f n), ?_⟩
  cases sign with
  | goods =>
      intro i h
      simpa only [replicatedInstance, shift, sub_zero] using
        hu.1 i (finProdFinEquiv.symm h).1
  | chores =>
      intro i h
      have hg := hu.1 i (finProdFinEquiv.symm h).1
      change -2 ≤ u i (finProdFinEquiv.symm h).1 - 2 ∧
        u i (finProdFinEquiv.symm h).1 - 2 ≤ -1
      constructor <;> linarith

/-- No second aggregate implementation: the existing rational copy-count/Q
owner is the decoder's exact output matrix. -/
abbrev aggregate {n Q : ℕ} (A : Allocation n (n * Q)) : Fin n → Fin n → ℚ :=
  ReplicatedRationalCounts.allocation (copied A)

theorem realValues_replicated (f : Polynomial ℚ) (sign : Sign)
    {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ) :
    realValues (replicatedInstance f sign hn u) =
      ExactReplication.copiedValues (Q := copies f n)
        (fun i g => (u i g : ℝ)) (shift sign : ℝ) := by
  funext i h
  simp [realValues, replicatedInstance, ExactReplication.copiedValues]

/-- Separate elementary obligations for the explicitly fixed ceiling. -/
structure CeilingArithmetic (f : Polynomial ℚ) : Prop where
  positive : ∀ n, 0 < n → 0 < copies f n
  large : ∀ (n : ℕ), 0 < n →
    4 * (n : ℝ) ≤ (delta f n : ℝ) * (copies f n : ℝ)

/-- Immediate mathematical children from the paper. The first is a local
bounded-value deletion/exchange estimate. The second is the normalized
matching amplification estimate and contains no copied allocation or fPO. -/
structure FairnessChildren : Prop where
  bundle_envy : ∀ (sign : Sign) (mode : Fairness) (I : SpernerPublicAllocationRelation.Instance)
    (A : Allocation I.n I.m), Allowed sign I → Fair mode I A →
    ∀ i j, additiveValue (realValues I) i (bundle A j) -
      additiveValue (realValues I) i (bundle A i) ≤ 2
  amplification : ∀ (n Q : ℕ) (_hn : 0 < n) (_hQ : 0 < Q) (δ : ℝ),
    0 < δ → δ ≤ 1 → 4 * (n : ℝ) ≤ δ * (Q : ℝ) →
    ∀ (u : Fin n → Fin n → ℚ) (x : Fin n → Fin n → ℝ),
      Normalized u → IsMatchingFractional x →
      AdditiveEF (2 / (Q : ℝ)) (fun i g => (u i g : ℝ)) x →
      ∀ i j, crossValue (fun a g => (u a g : ℝ)) x i j ≤
        (1 + δ) * crossValue (fun a g => (u a g : ℝ)) x i i

/-- Actual polynomial program obligations, pinned to the paper's exact
instance and answer maps on every canonical market/allocation. Off-promise
source words are explicitly decoded to the source fallback. -/
structure ReplicationPrograms (f : Polynomial ℚ) (sign : Sign) (mode : Fairness) where
  instanceMap : List Bool → List Bool
  instanceMap_mem_FP : instanceMap ∈ _root_.Complexity.FP
  decode : (Fin 2 → List Bool) → List Bool
  decode_mem_FPn : _root_.Complexity.Cobham.FPn decode
  instance_on_source : ∀ (n : ℕ) (hn : 0 < n) (u : Fin n → Fin n → ℚ),
    Normalized u → instanceMap (rationalInstanceBits u) =
      SpernerPublicAllocationRelation.source (replicatedInstance f sign hn u)
  decode_on_owner : ∀ (n : ℕ) (hn : 0 < n) (u : Fin n → Fin n → ℚ),
    Normalized u → ∀ A : Allocation n (n * copies f n),
      decode ![rationalInstanceBits u, allocationBits A] = rationalInstanceBits (aggregate A)
  decode_off_source : ∀ input answer, ¬ sourceValid input → decode ![input, answer] = []

/-- Conditional fairness estimates plus the *proved* fractional lift give
an actual source answer for every target allocation, rather than merely
postulating every-answer soundness under another name. -/
theorem sourceAnswer_of_target (f : Polynomial ℚ)
    (hSource : NormalizedSourceHardness f) (hCeil : CeilingArithmetic f)
    (children : FairnessChildren) (sign : Sign) (mode : Fairness)
    {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ) (hu : Normalized u)
    (A : Allocation n (n * copies f n))
    (hA : TargetProperties mode (replicatedInstance f sign hn u) A) :
    SourceAnswer f u (aggregate A) := by
  have hQ := hCeil.positive n hn
  have hQreal : 0 < (copies f n : ℝ) := Nat.cast_pos.mpr hQ
  have hTable :
      (realValues (replicatedInstance f sign hn u) :
        Fin n → Fin (n * copies f n) → ℝ) =
      ExactReplication.copiedValues (n := n) (Q := copies f n)
        (fun i g => (u i g : ℝ)) (shift sign : ℝ) :=
    realValues_replicated f sign hn u
  have hPO : IsMatchingPO (fun i g => (u i g : ℝ)) (aggregateCopies (copied A)) := by
    apply ExactReplication.matchingPO_of_constrainedFPO (n := n) (Q := copies f n)
      hn hQ (fun i g => (u i g : ℝ)) (shift sign : ℝ) A hA.1
    have hActual : IsConstrainedFPO (n := n) (m := n * copies f n)
        (realValues (replicatedInstance f sign hn u)) A := hA.2.1
    exact Eq.mp (congrArg (fun table : Fin n → Fin (n * copies f n) → ℝ =>
      IsConstrainedFPO (n := n) (m := n * copies f n) table A) hTable) hActual
  have hAdd : AdditiveEF (2 / (copies f n : ℝ))
      (fun i g => (u i g : ℝ)) (aggregateCopies (copied A)) := by
    intro i j
    have hActual :
        additiveValue (n := n) (m := n * copies f n)
          (realValues (replicatedInstance f sign hn u)) i (bundle A j) -
        additiveValue (n := n) (m := n * copies f n)
          (realValues (replicatedInstance f sign hn u)) i (bundle A i) ≤ 2 :=
      children.bundle_envy sign mode (replicatedInstance f sign hn u) A
        (replicated_allowed f sign hn u hu) hA.2.2 i j
    have h :
        additiveValue
          (ExactReplication.copiedValues (n := n) (Q := copies f n)
            (fun a g => (u a g : ℝ)) (shift sign : ℝ)) i (bundle A j) -
        additiveValue
          (ExactReplication.copiedValues (n := n) (Q := copies f n)
            (fun a g => (u a g : ℝ)) (shift sign : ℝ)) i (bundle A i) ≤ 2 :=
      Eq.mp (congrArg (fun table : Fin n → Fin (n * copies f n) → ℝ =>
        additiveValue (n := n) (m := n * copies f n) table i (bundle A j) -
          additiveValue (n := n) (m := n * copies f n) table i (bundle A i) ≤ 2)
        hTable) hActual
    rw [ExactReplication.copied_value (n := n) (Q := copies f n) hn hQ
        (fun a g => (u a g : ℝ)) (shift sign : ℝ) A hA.1 i j,
      ExactReplication.copied_value (n := n) (Q := copies f n) hn hQ
        (fun a g => (u a g : ℝ)) (shift sign : ℝ) A hA.1 i i] at h
    apply (le_div_iff₀ hQreal).mpr
    nlinarith only [h]
  have hEF := children.amplification n (copies f n) hn hQ (delta f n : ℝ)
    (by exact_mod_cast hSource.delta_pos n hn)
    (by exact_mod_cast hSource.delta_le_one n hn)
    (hCeil.large n hn) u (aggregateCopies (copied A)) hu hPO.1 hAdd
  simpa only [SourceAnswer, aggregate, ReplicatedRationalCounts.allocation_cast] using
    (show IsMatchingPO (fun i g => (u i g : ℝ)) (aggregateCopies (copied A)) ∧
      ∀ i j, crossValue (fun a g => (u a g : ℝ)) (aggregateCopies (copied A)) i j ≤
        (1 + (delta f n : ℝ)) *
          crossValue (fun a g => (u a g : ℝ)) (aggregateCopies (copied A)) i i from
      ⟨hPO, hEF⟩)

/-- Construct the actual every-answer polynomial reduction. -/
def replicationReduction (f : Polynomial ℚ)
    (hSource : NormalizedSourceHardness f) (hCeil : CeilingArithmetic f)
    (children : FairnessChildren) (sign : Sign) (mode : Fairness)
    (programs : ReplicationPrograms f sign mode) :
    SearchReduction (sourceRelation f) (targetRelation sign mode) where
  instanceMap := programs.instanceMap
  instanceMap_mem_FP := programs.instanceMap_mem_FP
  decode := programs.decode
  decode_mem_FPn := programs.decode_mem_FPn
  sound := by
    intro input answer hTarget
    by_cases hValid : sourceValid input
    · obtain ⟨n, hn, u, hu, rfl⟩ := hValid
      rw [programs.instance_on_source n hn u hu] at hTarget
      have hAccepted :=
        (target_on_source sign mode _ (replicated_allowed f sign hn u hu) answer).mp hTarget
      change ∃ A : Allocation n (n * copies f n),
        answer = allocationBits A ∧
          TargetProperties mode (replicatedInstance f sign hn u) A at hAccepted
      obtain ⟨A, hWord, hA⟩ := hAccepted
      refine Or.inr ⟨n, hn, u, hu, rfl, aggregate A, ?_,
        sourceAnswer_of_target f hSource hCeil children sign mode hn u hu A hA⟩
      rw [hWord, programs.decode_on_owner n hn u hu A]
    · exact Or.inl ⟨hValid, programs.decode_off_source input answer hValid⟩

/-- Exactly the four current detailed hardness conclusions, with the shared
ordinary public codec. No fixed alphabet or approximate target is added. -/
def ExactHardnessStatement : Prop :=
  PPADHard (targetRelation .goods .deletion) ∧
  PPADHard (targetRelation .goods .swap) ∧
  PPADHard (targetRelation .chores .deletion) ∧
  PPADHard (targetRelation .chores .swap)

/-- The headline is genuinely assembled from the external source theorem,
fixed replication arithmetic, fairness lemmas and four polynomial programs. -/
theorem exact_hardness_from_children (f : Polynomial ℚ)
    (hSource : NormalizedSourceHardness f) (hCeil : CeilingArithmetic f)
    (children : FairnessChildren)
    (programs : ∀ sign mode, ReplicationPrograms f sign mode) :
    ExactHardnessStatement := by
  have each (sign : Sign) (mode : Fairness) : PPADHard (targetRelation sign mode) := by
    intro R hR
    obtain ⟨toSource⟩ := hSource.hard R hR
    exact ⟨toSource.trans (replicationReduction f hSource hCeil children sign mode
      (programs sign mode))⟩
  exact ⟨each .goods .deletion, each .goods .swap,
    each .chores .deletion, each .chores .swap⟩

end FEBlueprint.CurrentExactHardness

#print axioms FEBlueprint.CurrentExactHardness.exact_hardness_from_children
