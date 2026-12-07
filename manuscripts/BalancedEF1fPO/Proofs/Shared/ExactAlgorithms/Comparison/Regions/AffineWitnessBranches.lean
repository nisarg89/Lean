import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Fixed positive-part branches in a computational KKM witness region

Every divergence is affine once the sign of each positive-part argument is
recorded at the query. These definitions keep coefficients independent of
the numerical query coordinates. They are pure arithmetic; computing the
branch choices and bounding their bit lengths are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational affine expression in the variable weight coordinates. -/
structure RationalAffine (n : ℕ) where
  constant : ℚ
  coefficient : Fin n → ℚ

def RationalAffine.eval {n : ℕ}
    (a : RationalAffine n) (w : Fin n → ℚ) : ℚ :=
  a.constant + ∑ i : Fin n, a.coefficient i * w i

def RationalAffine.add {n : ℕ}
    (a b : RationalAffine n) : RationalAffine n :=
  ⟨a.constant + b.constant, fun i => a.coefficient i + b.coefficient i⟩

def RationalAffine.neg {n : ℕ}
    (a : RationalAffine n) : RationalAffine n :=
  ⟨-a.constant, fun i => -a.coefficient i⟩

def RationalAffine.sub {n : ℕ}
    (a b : RationalAffine n) : RationalAffine n :=
  a.add b.neg

def RationalAffine.smul {n : ℕ}
    (a : RationalAffine n) (r : ℚ) : RationalAffine n :=
  ⟨r * a.constant, fun i => r * a.coefficient i⟩

def RationalAffine.zero (n : ℕ) : RationalAffine n :=
  ⟨0, fun _ => 0⟩

theorem RationalAffine.eval_add {n : ℕ}
    (a b : RationalAffine n) (w : Fin n → ℚ) :
    (a.add b).eval w = a.eval w + b.eval w := by
  simp [RationalAffine.eval, RationalAffine.add,
    add_mul, Finset.sum_add_distrib]
  ring

theorem RationalAffine.eval_neg {n : ℕ}
    (a : RationalAffine n) (w : Fin n → ℚ) :
    a.neg.eval w = -a.eval w := by
  simp [RationalAffine.eval, RationalAffine.neg,
    Finset.sum_neg_distrib]
  ring

theorem RationalAffine.eval_sub {n : ℕ}
    (a b : RationalAffine n) (w : Fin n → ℚ) :
    (a.sub b).eval w = a.eval w - b.eval w := by
  rw [RationalAffine.sub, RationalAffine.eval_add,
    RationalAffine.eval_neg]
  ring

theorem RationalAffine.eval_smul {n : ℕ}
    (r : ℚ) (a : RationalAffine n) (w : Fin n → ℚ) :
    (a.smul r).eval w = r * a.eval w := by
  change r * a.constant +
      (∑ i : Fin n, (r * a.coefficient i) * w i) =
        r * (a.constant + ∑ i : Fin n, a.coefficient i * w i)
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem RationalAffine.eval_zero {n : ℕ}
    (w : Fin n → ℚ) :
    (RationalAffine.zero n).eval w = 0 := by
  simp [RationalAffine.zero, RationalAffine.eval]

/-- A constant affine expression. -/
def RationalAffine.const (n : ℕ) (r : ℚ) : RationalAffine n :=
  ⟨r, fun _ => 0⟩

theorem RationalAffine.eval_const {n : ℕ}
    (r : ℚ) (w : Fin n → ℚ) :
    (RationalAffine.const n r).eval w = r := by
  simp [RationalAffine.const, RationalAffine.eval]

/-- The FE baseline welfare weight `ρ + (1-nρ)wᵢ`, as an affine form
whose coefficients depend only on the instance parameters. -/
def membershipWeightAffine (n : ℕ) (ρ : ℚ)
    (i : Fin n) : RationalAffine n :=
  ⟨ρ, fun j => if j = i then 1 - (n : ℚ) * ρ else 0⟩

theorem membershipWeightAffine_eval (n : ℕ) (ρ : ℚ)
    (i : Fin n) (w : Fin n → ℚ) :
    (membershipWeightAffine n ρ i).eval w =
      ρ + (1 - (n : ℚ) * ρ) * w i := by
  simp [membershipWeightAffine, RationalAffine.eval]

/-- The exact shifted-flow argument used in Section 4 before taking its
positive part; `fᵢⱼ` is a fixed integer residual cast to rationals. -/
def shiftedFlowArgumentAffine {n : ℕ}
    (ρ γ δ : ℚ) (f : Fin n → Fin n → ℚ)
    (i j : Fin n) : RationalAffine n :=
  ((membershipWeightAffine n ρ i).smul (f i j)).add
    (((membershipWeightAffine n ρ j).sub
      (membershipWeightAffine n ρ i)).smul γ) |>.add
        (RationalAffine.const n (-4 * δ))

theorem shiftedFlowArgumentAffine_eval {n : ℕ}
    (ρ γ δ : ℚ) (f : Fin n → Fin n → ℚ)
    (i j : Fin n) (w : Fin n → ℚ) :
    (shiftedFlowArgumentAffine ρ γ δ f i j).eval w =
      (ρ + (1 - (n : ℚ) * ρ) * w i) * f i j +
        γ * ((ρ + (1 - (n : ℚ) * ρ) * w j) -
          (ρ + (1 - (n : ℚ) * ρ) * w i)) - 4 * δ := by
  simp [shiftedFlowArgumentAffine, RationalAffine.eval_add,
    RationalAffine.eval_sub, RationalAffine.eval_smul,
    RationalAffine.eval_const, membershipWeightAffine_eval]
  ring

/-- The affine expression selected by a Boolean sign branch. -/
def RationalAffine.positiveBranch {n : ℕ}
    (a : RationalAffine n) (positive : Bool) : RationalAffine n :=
  if positive then a else RationalAffine.zero n

/-- A fixed sign choice makes the positive part exactly affine on its
recorded halfspace, including when the argument is zero. -/
theorem RationalAffine.positiveBranch_sound {n : ℕ}
    (a : RationalAffine n) (positive : Bool) (w : Fin n → ℚ)
    (hsign : if positive then 0 ≤ a.eval w else a.eval w ≤ 0) :
    (a.positiveBranch positive).eval w = max (a.eval w) 0 := by
  cases positive with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsign
      simp [RationalAffine.positiveBranch, RationalAffine.eval_zero,
        max_eq_right hsign]
  | true =>
      simp only [↓reduceIte] at hsign
      simp [RationalAffine.positiveBranch, max_eq_left hsign]

/-- Finite sum of rational affine forms. -/
def RationalAffine.sum {n k : ℕ}
    (a : Fin k → RationalAffine n) : RationalAffine n :=
  ⟨∑ r : Fin k, (a r).constant,
    fun i => ∑ r : Fin k, (a r).coefficient i⟩

theorem RationalAffine.eval_sum {n k : ℕ}
    (a : Fin k → RationalAffine n) (w : Fin n → ℚ) :
    (RationalAffine.sum a).eval w =
      ∑ r : Fin k, (a r).eval w := by
  change (∑ r : Fin k, (a r).constant) +
      (∑ i : Fin n, (∑ r : Fin k, (a r).coefficient i) * w i) =
        ∑ r : Fin k, ((a r).constant +
          ∑ i : Fin n, (a r).coefficient i * w i)
  rw [Finset.sum_add_distrib]
  apply congrArg (fun z : ℚ => (∑ r : Fin k, (a r).constant) + z)
  calc
    (∑ i : Fin n, (∑ r : Fin k, (a r).coefficient i) * w i) =
        ∑ i : Fin n, ∑ r : Fin k, (a r).coefficient i * w i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
    _ = ∑ r : Fin k, ∑ i : Fin n,
          (a r).coefficient i * w i := Finset.sum_comm

/-- All shifted fairness flows after the signs are fixed. -/
def shiftedFlowBranchAffine {n : ℕ}
    (ρ γ δ : ℚ) (f : Fin n → Fin n → ℚ)
    (branch : Fin n → Fin n → Bool) (i j : Fin n) :
    RationalAffine n :=
  if i = j then RationalAffine.zero n else
    (shiftedFlowArgumentAffine ρ γ δ f i j).positiveBranch
      (branch i j)

/-- The recorded halfspace constraints make each selected branch equal
to the manuscript's shifted positive-part flow. -/
theorem shiftedFlowBranchAffine_sound {n : ℕ}
    (ρ γ δ : ℚ) (f : Fin n → Fin n → ℚ)
    (branch : Fin n → Fin n → Bool) (w : Fin n → ℚ)
    (hsign : ∀ i j, i ≠ j →
      if branch i j then
        0 ≤ (shiftedFlowArgumentAffine ρ γ δ f i j).eval w
      else
        (shiftedFlowArgumentAffine ρ γ δ f i j).eval w ≤ 0)
    (i j : Fin n) :
    (shiftedFlowBranchAffine ρ γ δ f branch i j).eval w =
      if i = j then 0 else
        max ((shiftedFlowArgumentAffine ρ γ δ f i j).eval w) 0 := by
  by_cases hij : i = j
  · simp [shiftedFlowBranchAffine, hij, RationalAffine.eval_zero]
  · simp only [shiftedFlowBranchAffine, hij, ↓reduceIte]
    exact RationalAffine.positiveBranch_sound _ _ _ (hsign i j hij)

/-- Outgoing minus incoming shifted flow remains an affine expression on
a fixed sign branch. -/
def shiftedDivergenceAffine {n : ℕ}
    (ρ γ δ : ℚ) (f : Fin n → Fin n → ℚ)
    (branch : Fin n → Fin n → Bool) (i : Fin n) :
    RationalAffine n :=
  (RationalAffine.sum
    (fun j : Fin n => shiftedFlowBranchAffine ρ γ δ f branch i j)).sub
    (RationalAffine.sum
      (fun j : Fin n => shiftedFlowBranchAffine ρ γ δ f branch j i))

theorem shiftedDivergenceAffine_eval {n : ℕ}
    (ρ γ δ : ℚ) (f : Fin n → Fin n → ℚ)
    (branch : Fin n → Fin n → Bool) (w : Fin n → ℚ)
    (hsign : ∀ i j, i ≠ j →
      if branch i j then
        0 ≤ (shiftedFlowArgumentAffine ρ γ δ f i j).eval w
      else
        (shiftedFlowArgumentAffine ρ γ δ f i j).eval w ≤ 0)
    (i : Fin n) :
    (shiftedDivergenceAffine ρ γ δ f branch i).eval w =
      (∑ j : Fin n, if i = j then 0 else
        max ((shiftedFlowArgumentAffine ρ γ δ f i j).eval w) 0) -
      (∑ j : Fin n, if j = i then 0 else
        max ((shiftedFlowArgumentAffine ρ γ δ f j i).eval w) 0) := by
  rw [shiftedDivergenceAffine, RationalAffine.eval_sub,
    RationalAffine.eval_sum, RationalAffine.eval_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;>
    intro j _ <;> exact shiftedFlowBranchAffine_sound
      ρ γ δ f branch w hsign _ _

end FairDivision.FE
