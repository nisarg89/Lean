import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessIntegerWordPromises
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPhysicalCopiedPredicatesCore
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessReplicatedAssignmentWord
import ArithmeticPrograms.Rational.RationalTableReconstruction
import FairDivision.Computation.Optimization.Convexity.PromiseTotalization

/-!
# Intrinsic integral public allocation relations

The definitions and canonical-table interpretation are the same declarations
used by the actual hardness reductions. This semantic module imports only
the allocation predicates, codecs, and promise definitions needed to state
them, so valid-branch totality is independent of the source and owner machines.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.IntegralPublicRelations

open ExpandedPublicSourcePromises

/-- The two separate fairness problems stated in manuscript Section 4. -/
inductive Fairness where
  | ef1
  | swap
  deriving DecidableEq

/-- Goods values and chore costs have separate explicit fairness predicates. -/
def fair {A Q : ℕ} (chores : Bool) (kind : Fairness) (ε : ℝ)
    (u : Fin A → Fin (A*Q) → ℝ) (B : ReplicatedAssignment A Q) : Prop :=
  match chores, kind with
  | false, .ef1 => IsPhysicalCopiedGoodsEF1 ε u B
  | false, .swap => IsPhysicalCopiedGoodsSwap ε u B
  | true, .ef1 => IsPhysicalCopiedChoresEF1 ε (fun i g => -u i g) B
  | true, .swap => IsPhysicalCopiedChoresSwap ε (fun i g => -u i g) B

/-- Exact decoded rectangular allocation relation. Empty/truncated tables or
suffixes do not create additional accepted instances. The sole cast changes
an item dimension using the asserted equality m=A*Q. -/
def accepted (chores : Bool) (kind : Fairness) (ε : ℝ)
    (instanceWord answerWord : List Bool) : Prop :=
  match FairDivision.FE.decodeRationalInstancePrefix instanceWord with
  | none => False
  | some ⟨A,m,(u,suffix)⟩ =>
      suffix = [] ∧ ∃ (hA : 0 < A) (Q : ℕ) (hItems : m = A*Q),
        ∃ B : ReplicatedAssignment A Q,
          decodeReplicatedAssignment? A Q hA answerWord = some B ∧
          IsPhysicalCopiedPO (fun i g => (u i (Fin.cast hItems.symm g) : ℝ)) B ∧
          fair chores kind ε (fun i g => (u i (Fin.cast hItems.symm g) : ℝ)) B

/-- Fixed finite positive integer alphabet, at most three values per row,
exact quotas, PO and goods EF1. -/
def goodsEF1 (T : ℕ) (ε : ℝ) (input answer : List Bool) : Prop :=
  PositiveIntegerThreeValueWord T input ∧ accepted false .ef1 ε input answer

/-- The same positive integer input promise, with goods swap-EF. -/
def goodsSwap (T : ℕ) (ε : ℝ) (input answer : List Bool) : Prop :=
  PositiveIntegerThreeValueWord T input ∧ accepted false .swap ε input answer

/-- Fixed finite negative integer utility alphabet, at most three per row,
exact quotas, PO and EF1 for positive chore costs. -/
def choresEF1 (T : ℕ) (ε : ℝ) (input answer : List Bool) : Prop :=
  NegativeIntegerThreeValueWord T input ∧ accepted true .ef1 ε input answer

/-- The same negative utility input promise, with chore swap-EF. -/
def choresSwap (T : ℕ) (ε : ℝ) (input answer : List Bool) : Prop :=
  NegativeIntegerThreeValueWord T input ∧ accepted true .swap ε input answer

/-- Valid public goods instances include the stated nonnegative error and
positive fixed alphabet scale; malformed/off-promise inputs use the dummy
answer in the totalized problem below. -/
def goodsValid (T : ℕ) (ε : ℝ) (input : List Bool) : Prop :=
  0 < T ∧ 0 ≤ ε ∧ PositiveIntegerThreeValueWord T input

def choresValid (T : ℕ) (ε : ℝ) (input : List Bool) : Prop :=
  0 < T ∧ 0 ≤ ε ∧ NegativeIntegerThreeValueWord T input

/-- Public total search convention; the promised branch is the unchanged
physical goods EF1/PO problem above. -/
def publicGoodsEF1 (T : ℕ) (ε : ℝ) : List Bool → List Bool → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize (goodsValid T ε) (goodsEF1 T ε)

def publicGoodsSwap (T : ℕ) (ε : ℝ) : List Bool → List Bool → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize (goodsValid T ε) (goodsSwap T ε)

def publicChoresEF1 (T : ℕ) (ε : ℝ) : List Bool → List Bool → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize (choresValid T ε) (choresEF1 T ε)

def publicChoresSwap (T : ℕ) (ε : ℝ) : List Bool → List Bool → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize (choresValid T ε) (choresSwap T ε)

/-- On every canonical rectangular table, acceptance has precisely the
ordinary direct quota/PO/fairness statement, without any chosen source
representation. Positive agent count makes its replication factor unique. -/
theorem accepted_on_table {A Q : ℕ} (hA : 0 < A)
    (u : Fin A → Fin (A*Q) → ℚ) (chores : Bool) (kind : Fairness)
    (ε : ℝ) (answer : List Bool) :
    accepted chores kind ε (FairDivision.FE.rationalInstanceBits u) answer ↔
      ∃ B : ReplicatedAssignment A Q,
        decodeReplicatedAssignment? A Q hA answer = some B ∧
        IsPhysicalCopiedPO (fun i g => (u i g : ℝ)) B ∧
        fair chores kind ε (fun i g => (u i g : ℝ)) B := by
  unfold accepted
  rw [show FairDivision.FE.decodeRationalInstancePrefix (FairDivision.FE.rationalInstanceBits u) =
      some ⟨A,A*Q,(u,[])⟩ by
    simpa using FairDivision.FE.decodeRationalInstancePrefix_append u []]
  constructor
  · rintro ⟨_, hA', Q', hItems, B, hDecode, hPO, hFair⟩
    have hQ : Q' = Q := by
      apply Nat.eq_of_mul_eq_mul_left hA
      exact hItems.symm
    subst Q'
    exact ⟨B, by simpa using hDecode, by simpa using hPO, by simpa using hFair⟩
  · rintro ⟨B,hDecode,hPO,hFair⟩
    exact ⟨rfl,hA,Q,rfl,B,hDecode,hPO,hFair⟩

end FairDivision.FE.Hardness.IntegralPublicRelations
