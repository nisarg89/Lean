import FairDivision.Markets.Matching.WeightMap
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.AffineSystem

/-! Closed affine branch constraints for minimum and maximum in the fixed-point decoder. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

inductive ClipBranch
  | lower
  | interior
  | upper
  deriving DecidableEq

def chooseClipBranch (lo hi value : ℚ) : ClipBranch :=
  if value < lo then .lower else if hi < value then .upper else .interior

def RationalAffine.shift {n : ℕ} (f : RationalAffine n) (t : ℚ) : RationalAffine n :=
  ⟨f.coefficient, f.constant + t⟩

def RationalAffine.literal (n : ℕ) (t : ℚ) : RationalAffine n :=
  ⟨fun _ => 0, t⟩

def branchRegion {n : ℕ} (b : ClipBranch) (lo hi : ℚ)
    (a : RationalAffine n) : Fin 2 → RationalAffine n :=
  match b with
  | .lower => Fin.cons (a.shift (-lo)) (Fin.cons (.literal n 0) Fin.elim0)
  | .interior => Fin.cons (a.neg.shift lo) (Fin.cons (a.shift (-hi)) Fin.elim0)
  | .upper => Fin.cons (a.neg.shift hi) (Fin.cons (.literal n 0) Fin.elim0)

def branchValue {n : ℕ} (b : ClipBranch) (lo hi : ℚ)
    (a : RationalAffine n) : RationalAffine n :=
  match b with
  | .lower => .literal n lo
  | .interior => a
  | .upper => .literal n hi

@[simp]
theorem RationalAffine.eval_shift {n : ℕ} (f : RationalAffine n) (t : ℚ)
    (x : Fin n → ℚ) : (f.shift t).eval x = f.eval x + t := by
  simp [RationalAffine.eval, RationalAffine.shift, add_assoc]

@[simp]
theorem RationalAffine.eval_neg {n : ℕ} (f : RationalAffine n)
    (x : Fin n → ℚ) : f.neg.eval x = -f.eval x := by
  simp [RationalAffine.eval, RationalAffine.neg, neg_mul, Finset.sum_neg_distrib, add_comm]

@[simp]
theorem RationalAffine.eval_literal {n : ℕ} (t : ℚ) (x : Fin n → ℚ) :
    (RationalAffine.literal n t).eval x = t := by
  simp [RationalAffine.eval, RationalAffine.literal]

@[simp]
theorem RationalAffine.evalReal_shift {n : ℕ} (f : RationalAffine n) (t : ℚ)
    (x : Fin n → ℝ) : (f.shift t).evalReal x = f.evalReal x + t := by
  simp [RationalAffine.evalReal, RationalAffine.shift, add_assoc]

@[simp]
theorem RationalAffine.evalReal_neg {n : ℕ} (f : RationalAffine n)
    (x : Fin n → ℝ) : f.neg.evalReal x = -f.evalReal x := by
  simp [RationalAffine.evalReal, RationalAffine.neg, neg_mul, Finset.sum_neg_distrib, add_comm]

@[simp]
theorem RationalAffine.evalReal_literal {n : ℕ} (t : ℚ) (x : Fin n → ℝ) :
    (RationalAffine.literal n t).evalReal x = t := by
  simp [RationalAffine.evalReal, RationalAffine.literal]

theorem chooseClipBranch_in_region {n : ℕ} (lo hi : ℚ) (a : RationalAffine n)
    (x : Fin n → ℚ) :
    ∀ i, (branchRegion (chooseClipBranch lo hi (a.eval x)) lo hi a i).eval x ≤ 0 := by
  intro i
  unfold chooseClipBranch
  split_ifs with hlow hhigh
  · fin_cases i <;> (simp [branchRegion]; try linarith)
  · fin_cases i <;> (simp [branchRegion]; try linarith)
  · fin_cases i <;> simp [branchRegion] <;> linarith

theorem branchValue_eq_clip {n : ℕ} (lo hi : ℚ) (hlo : lo ≤ hi)
    (a : RationalAffine n) (b : ClipBranch) (x : Fin n → ℝ)
    (hx : ∀ i, (branchRegion b lo hi a i).evalReal x ≤ 0) :
    (branchValue b lo hi a).evalReal x = clip (lo : ℝ) (hi : ℝ) (a.evalReal x) := by
  have h0 := hx (0 : Fin 2)
  have h1 := hx (1 : Fin 2)
  have hle : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hlo
  cases b with
  | lower =>
    have ha : a.evalReal x ≤ (lo : ℝ) := by
      simp [branchRegion] at h0
      linarith
    simp [branchValue, clip, max_eq_left ha, min_eq_right hle]
  | interior =>
    have hal : (lo : ℝ) ≤ a.evalReal x := by
      simp [branchRegion] at h0
      linarith
    have hah : a.evalReal x ≤ (hi : ℝ) := by
      simp [branchRegion] at h1
      linarith
    simp [branchValue, clip, max_eq_right hal, min_eq_right hah]
  | upper =>
    have ha : (hi : ℝ) ≤ a.evalReal x := by
      simp [branchRegion] at h0
      linarith
    simp [branchValue, clip, max_eq_right (hle.trans ha), min_eq_left ha]

end FairDivision.FE.MixedManna.DivisibleMembership
