import ComparatorChallenges.AdditamentCoreReference.Model

/-! Reviewed blocking, entropy, ordinal, and computation contracts. -/

set_option autoImplicit false

namespace AdditamentPB
namespace Election

open scoped BigOperators
open Finset

noncomputable section

variable {n m : ℕ} (E : Election n m)

def blocks (W : Finset (Fin m)) (D : Deviation n m) (allowance : Fin n → ℝ)
    (α : ℝ) : Prop :=
  ∀ i, 0 < D.y i →
    E.value i W * D.y i < E.deviationValue W D i ∧
      α * (E.value i W + allowance i) * D.y i ≤ E.deviationValue W D i

def blocksCommittee (W : Finset (Fin m)) (S : Finset (Fin n)) (T : Finset (Fin m))
    (allowance : Fin n → ℝ) (α : ℝ) : Prop :=
  ∀ i ∈ S, E.value i W < E.value i T ∧ α * (E.value i W + allowance i) ≤ E.value i T

def core (q : Quota) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ S T, E.affordableCommittee q S T → ¬ E.blocksCommittee W S T (fun _ => 0) 1

def coreUpToOne (q : Quota) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ S T, E.affordableCommittee q S T → ¬ E.blocksCommittee W S T (fun _ => 1) 1

def additamentCore (q : Quota) (α : ℝ) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ S T, E.affordableCommittee q S T →
      ¬ E.blocksCommittee W S T (fun i => E.favorite i W) α

def additamentCorePlus (q : Quota) (α : ℝ) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ D, E.affordable q D → ¬ E.blocks W D (fun i => E.favorite i W) α

def justifiedCore (q : Quota) (α : ℝ) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ S T, E.affordableCommittee q S T →
      ¬ E.blocksCommittee W S T (fun i => E.favoriteIn i W T) α

def approvalCorePlus (q : Quota) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ D, E.affordable q D → ¬ E.blocks W D (fun _ => 1) 1

def bgpAffordable (q : Quota) (k : ℕ) (D : Deviation n m) : Prop :=
  match q with
  | .hare => (n : ℝ) / (k : ℝ) * (∑ c, D.z c) ≤ ∑ i, D.y i
  | .droop => (n : ℝ) / ((k : ℝ) + 1) * (∑ c, D.z c) < ∑ i, D.y i

/-- The BGP fractional assignment constraints, including the unit upper bounds. -/
def bgpAssignment (k : ℕ) (W : Finset (Fin m)) (q : Quota) : Prop :=
  ∃ (D : Deviation n m) (x : Fin n → Fin m → ℝ),
    bgpAffordable q k D ∧
    (∀ i, D.y i ≤ 1) ∧ (∀ c, D.z c ≤ 1) ∧
    (∀ i c, 0 ≤ x i c ∧ x i c ≤ 1) ∧
    (∀ i, ∀ c ∈ E.approvalSet i, x i c ≤ D.z c) ∧
    (∀ i, ∀ c ∈ E.approvalSet i ∩ W, x i c ≤ D.y i) ∧
    ∀ i, (∑ c ∈ E.approvalSet i, x i c) =
      (((E.approvalSet i ∩ W).card : ℝ) + 1) * D.y i

/-- Approval core+ in BGP's assignment formulation, with the specified quota. -/
def bgpCorePlus (q : Quota) (k : ℕ) (W : Finset (Fin m)) : Prop :=
  W.card ≤ k ∧ ¬ E.bgpAssignment k W q

def lindahl1 (α : ℝ) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧ ∃ price : Fin n → Fin m → ℝ,
    (∀ i c, 0 ≤ price i c) ∧
    (∀ i, ∑ c ∈ W, price i c ≤ 1) ∧
    (∀ c ∈ W, ∑ i, price i c = E.rate .droop * E.cost c) ∧
    (∀ c ∉ W, ∑ i, price i c ≤ E.rate .droop * E.cost c) ∧
    ∀ i T, E.value i W < E.value i T →
      α * (E.value i W + E.favoriteIn i W T) ≤ E.value i T →
        1 < ∑ c ∈ T, price i c

end

end Election
end AdditamentPB

namespace AdditamentPB

open Finset

variable {n m : ℕ} {E : Election n m} {q : ℝ} {W : Finset (Fin m)}
  {t κ : Fin n → ℝ}

/-- Each voter spends one unit across the committee and a positive-size reserve. -/
structure PaymentSystem (E : Election n m) (q : ℝ) (W : Finset (Fin m))
    (t : Fin n → ℝ) where
  payment : Fin n → Fin m → ℝ
  reserve : Fin n → ℝ
  reserveSize_pos : ∀ i, 0 < t i
  payment_nonneg : ∀ i c, 0 ≤ payment i c
  payment_outside : ∀ i c, c ∉ W → payment i c = 0
  reserve_nonneg : ∀ i, 0 ≤ reserve i
  budget : ∀ i, reserve i + ∑ c ∈ W, payment i c = 1
  cap : ∀ c ∈ W, ∑ i, payment i c ≤ q * E.cost c
  payment_le : ∀ i c, c ∈ W → payment i c ≤ (reserve i / t i) * E.utility i c

end AdditamentPB

namespace AdditamentPB

open Finset Set

variable {ι : Type*} [DecidableEq ι] {W : Finset ι} {u p p' : ι → ℝ} {t t' : ℝ}

/-- The weighted rate via a finite maximum over binding sets. -/
noncomputable def clipRate (W : Finset ι) (u p : ι → ℝ) (t : ℝ) : ℝ :=
  W.powerset.sup' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset W)⟩
    (fun J => (1 - ∑ c ∈ W \ J, p c) / (t + ∑ c ∈ J, u c))

noncomputable def clipPayment (W : Finset ι) (u p : ι → ℝ) (t : ℝ) (c : ι) : ℝ :=
  if c ∈ W then min (p c) (u c * clipRate W u p t) else 0

noncomputable def clipLoad (W : Finset ι) (u p : ι → ℝ) (t r : ℝ) : ℝ :=
  t * r + ∑ c ∈ W, min (p c) (u c * r)

end AdditamentPB

namespace AdditamentPB

open Finset

variable {ι : Type*} [DecidableEq ι] {W : Finset ι} {u p : ι → ℝ}

noncomputable def entropyConstant : ℝ := 3 / (Real.pi ^ 2 - 6)

noncomputable def harmonicExtension (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + x))

noncomputable def residual (W : Finset ι) (u p : ι → ℝ) (s : ℝ) : ℝ :=
  clipRate W u p (1 + s)

noncomputable def harmonicUtility (W : Finset ι) (u p : ι → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / ((k : ℝ) + 1) - residual W u p k)

noncomputable def entropyGain (W : Finset ι) (u p : ι → ℝ) (v : ℝ) : ℝ :=
  ∑' k : ℕ, (residual W u p k - residual W u p (k + v))

end AdditamentPB

namespace AdditamentPB

open Finset

variable {n m : ℕ} {E : Election n m} {W : Finset (Fin m)} {c : Fin m}

abbrev OrdinaryPayments (E : Election n m) (W : Finset (Fin m)) :=
  PaymentSystem E (E.rate .hare) W (fun _ => 1)

namespace Election

noncomputable def totalHarmonic (E : Election n m) (W : Finset (Fin m))
    (p : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i, harmonicUtility W (E.utility i) (p i)

noncomputable def harmonicEntropy (E : Election n m) (W : Finset (Fin m)) : ℝ :=
  sSup (Set.range (fun P : OrdinaryPayments E W => E.totalHarmonic W P.payment))

noncomputable def harmonicScore (E : Election n m) (W : Finset (Fin m)) : ℝ :=
  E.harmonicEntropy W - E.rate .hare * E.costOf W

/-- The objective over all committees, including infeasible ones, has a maximum-cost tie break. -/
def HarmonicWinner (E : Election n m) (W : Finset (Fin m)) : Prop :=
  ∀ Z, E.harmonicScore Z ≤ E.harmonicScore W ∧
    (E.harmonicScore Z = E.harmonicScore W → E.costOf Z ≤ E.costOf W)

noncomputable def harmonicLevel (E : Election n m) (W : Finset (Fin m)) (i : Fin n) : ℝ :=
  max 1 (1 / (entropyConstant * E.value i W + E.favorite i W))

end Election

end AdditamentPB

namespace AdditamentPB.Ordinal

open Finset

abbrev Profile := MetricDistortion.Profile

variable {n m : ℕ}

/-- Voters who rank the outsider above every candidate in the set. -/
def opposition (P : Profile n m) (H : Finset (Fin m)) (c : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ h ∈ H, (P i h : ℕ) < (P i c : ℕ)

/-- A nonempty set with opposition strictly below the stated fraction. -/
def Undominated (P : Profile n m) (δ : ℝ) (H : Finset (Fin m)) : Prop :=
  H.Nonempty ∧ ∀ c ∉ H, ((opposition P H c).card : ℝ) < δ * (n : ℝ)

/-- Distance in rank from the first choice, whose rank distance is zero. -/
def rankDistance (P : Profile n m) (i : Fin n) (c : Fin m) : ℕ :=
  m - 1 - (P i c).val

end AdditamentPB.Ordinal

open scoped BigOperators
open OAI.Optimization.LinearProgramming

namespace AdditamentPB

variable {n m : ℕ}

structure RationalElection (n m : ℕ) where
  voters_pos : 0 < n
  candidates_pos : 0 < m
  cost : Fin m → ℕ
  cost_pos : ∀ c, 0 < cost c
  budget : ℕ
  budget_pos : 0 < budget
  utility : Fin n → Fin m → ℚ
  utility_nonneg : ∀ i c, 0 ≤ utility i c
  utility_le_one : ∀ i c, utility i c ≤ 1
  utility_attains_one : ∀ i, ∃ c, utility i c = 1

namespace RationalElection

noncomputable def toElection (E : RationalElection n m) : Election n m where
  voters_pos := E.voters_pos
  candidates_pos := E.candidates_pos
  cost c := E.cost c
  cost_pos c := by exact_mod_cast E.cost_pos c
  budget := E.budget
  budget_pos := by exact_mod_cast E.budget_pos
  utility i c := E.utility i c
  utility_nonneg i c := by exact_mod_cast E.utility_nonneg i c
  utility_le_one i c := by exact_mod_cast E.utility_le_one i c
  utility_attains_one i := by
    obtain ⟨c, hc⟩ := E.utility_attains_one i
    exact ⟨c, by exact_mod_cast hc⟩

def unitCosts (E : RationalElection n m) : Prop := ∀ c, E.cost c = 1

def costList (E : RationalElection n m) : List ℕ := (List.finRange m).map E.cost

def ramInput (E : RationalElection n m) : List ℚ :=
  (E.budget : ℚ) :: (E.costList.map fun c => (c : ℚ)) ++
    (List.finRange n).flatMap fun i => (List.finRange m).map (E.utility i)

def inputBits (E : RationalElection n m) : ℕ :=
  2 + n.log2 + m.log2 + RAM.totalBits E.ramInput

def ramStart (E : RationalElection n m) : RAM.State ℚ :=
  RAM.start [n, m] E.ramInput

end RationalElection

/-- The branch instructions and arithmetic of the RAM give a single uniform
algorithm. A successful halt has tag zero and leaves a 0/1 indicator vector
for the returned committee in data registers 0 through m-1. -/
def RAMReturns (p : RAM.Program) (E : RationalElection n m) (steps : ℕ)
    (tr : Fin (steps + 1) → RAM.State ℚ) (W : Finset (Fin m)) : Prop :=
  RAM.Trace p E.ramStart steps tr ∧
    (tr (Fin.last steps)).output = some 0 ∧
    ∀ c : Fin m, (tr (Fin.last steps)).data c.val = if c ∈ W then 1 else 0

/-- A full executable run uses fixed code and produces the committee it certifies.
The two input-size bounds apply to every intermediate state, including the
initial input and the returned indicator vector. -/
def ComputesSimultaneousQuotas : Prop :=
  ∃ (p : RAM.Program) (operationC operationD sizeC sizeD : ℕ),
    ∀ {n m : ℕ} (E : RationalElection n m),
      ∃ (W : Finset (Fin m)) (steps : ℕ) (tr : Fin (steps + 1) → RAM.State ℚ),
        RAMReturns p E steps tr W ∧
        E.toElection.additamentCorePlus .hare 1 W ∧
        E.toElection.additamentCore .droop 1 W ∧
        steps ≤ RAM.polyBound operationC operationD (E.inputBits + E.budget) ∧
        (∀ k, RAM.scalarBound (RAM.polyBound sizeC sizeD (E.inputBits + E.budget)) (tr k) ∧
          ∀ a, ((tr k).index a).log2 ≤
            RAM.polyBound sizeC sizeD (E.inputBits + E.budget)) ∧
        (E.unitCosts →
          steps ≤ RAM.polyBound operationC operationD (n + m) ∧
          ∀ k, RAM.scalarBound (RAM.polyBound sizeC sizeD E.inputBits) (tr k) ∧
            ∀ a, ((tr k).index a).log2 ≤ RAM.polyBound sizeC sizeD E.inputBits)

end AdditamentPB
