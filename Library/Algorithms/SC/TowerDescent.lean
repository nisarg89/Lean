module

public import Algorithms.SC.TowerTrace
import all Algorithms.SC.TowerOrder
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein

/-! Descent of an explicit numerator bound by one additive extension. -/
public section
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth TauCeti

@[expose] def clearing (n : ℕ) : ℕ := 128 * (128 ^ n)^2

theorem clearingStep (n : ℕ) : clearing n + 127 * 128^(n+1) ≤ clearing (n+1) := by
  have hp : 1 ≤ 128 ^ n := Nat.one_le_pow n 128 (by decide)
  unfold clearing
  rw [pow_succ (128 : ℕ) n]
  nlinarith

variable {K : Type*} [Field K] {n : ℕ}

scoped instance stepAlgebra : Algebra (fullField K 128 n) (fullField K 128 (n+1)) :=
  fullFieldAlgebra (Nat.le_succ n)

scoped instance stepTower :
    IsScalarTower K (fullField K 128 n) (fullField K 128 (n+1)) :=
  fullField_isScalarTower (Nat.le_succ n)

theorem mapBranch (K : Type*) [Field K] (n : ℕ) :
    algebraMap (fullField K 128 n) (fullField K 128 (n+1)) (branch K n) =
      branch K (n+1) := by
  unfold branch
  rw [map_add, map_pow, gen_castSucc]
  rfl

variable [Fintype K] (hc : Fintype.card K = 128^2)

@[expose] def Controlled (n b : ℕ) (z : fullField K 128 n) : Prop :=
  z ≠ 0 → -(b : ℤ) ≤ (fullFieldInftyPlace K hc n).ord z ∧
    ∀ Q : Place K (fullField K 128 n), Q ≠ fullFieldInftyPlace K hc n →
      (clearing n : ℤ) * Q.ord (branch K n) ≤ Q.ord z

private theorem conjugateOrders (Q : Place K (fullField K 128 (n+1)))
    (σ : fullField K 128 (n+1) ≃ₐ[fullField K 128 n] fullField K 128 (n+1)) :
    let R := Q.map (σ.restrictScalars K).symm
    (R = fullFieldInftyPlace K hc (n+1) ↔ Q = fullFieldInftyPlace K hc (n+1)) ∧
    R.ord (branch K (n+1)) = Q.ord (branch K (n+1)) := by
  intro R
  have hfix : ∀ u : fullField K 128 n,
      R.ord (algebraMap (fullField K 128 n) (fullField K 128 (n+1)) u) =
      Q.ord (algebraMap (fullField K 128 n) (fullField K 128 (n+1)) u) := by
    intro u
    unfold R
    rw [Place.ord_map]
    exact congrArg Q.ord (σ.commutes u)
  constructor
  · rw [eq_fullFieldInftyPlace_iff_ord_gen_zero_neg, eq_fullFieldInftyPlace_iff_ord_gen_zero_neg]
    have h := hfix (gen K 128 n 0)
    rw [gen_castSucc] at h
    exact iff_of_eq (congrArg (fun a : ℤ => a < 0) h)
  · rw [← mapBranch, hfix]

private theorem stepCost (Q : Place K (fullField K 128 (n+1)))
    (hq : Q ≠ fullFieldInftyPlace K hc (n+1)) (i : ℕ) (hi : i ≤ 127)
    {z : fullField K 128 (n+1)} (hne : z ≠ 0)
    (hz : (clearing (n+1) : ℤ) * Q.ord (branch K (n+1)) ≤ Q.ord z) :
    (clearing n : ℤ) * Q.ord (branch K (n+1)) ≤
      Q.ord (z * (-gen K 128 (n+1) (Fin.last (n+1))) ^ i) := by
  rw [Q.ord_mul hne (pow_ne_zero _ (neg_ne_zero.mpr (genNonzero _))), Q.ord_pow, Q.ord_neg]
  have hp := (finiteBranch hc Q hq).1
  have hg := orderGenBound Q (Fin.last (n+1))
  rw [abs_of_nonneg hp] at hg
  have hm := neg_le_of_abs_le hg
  have hclear : (clearing n : ℤ) + 127 * 128 ^ (n+1) ≤ clearing (n+1) := by
    exact_mod_cast clearingStep n
  have he := mul_le_mul_of_nonneg_right hclear hp
  have hi' : (i : ℤ) ≤ 127 := by exact_mod_cast hi
  have h1 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg i)
  have h2 := mul_le_mul_of_nonneg_right hi' (mul_nonneg (by positivity : (0:ℤ) ≤ 128^(n+1)) hp)
  rw [add_mul,mul_assoc] at he
  rw [mul_neg] at h1
  omega

theorem traceControlled {b : ℕ} {z : fullField K 128 (n+1)}
    (hz : Controlled hc (n+1) b z) (i : ℕ) (hi : i ≤ 127) :
    Controlled hc n ((b+127)/128)
      (Algebra.trace (fullField K 128 n) (fullField K 128 (n+1))
        (z * (-gen K 128 (n+1) (Fin.last (n+1))) ^ i)) := by
  let F := fullField K 128 n
  let L := fullField K 128 (n+1)
  let _ : FiniteDimensional F L := fullField_finiteDimensional_succ K hc n
  let _ : IsGalois F L := stepGalois hc n
  let y := gen K 128 (n+1) (Fin.last (n+1))
  let w := z * (-y)^i
  let t := Algebra.trace F L w
  have hnz : w ≠ 0 → z ≠ 0 := fun h => left_ne_zero_of_mul h
  intro ht
  constructor
  · let P := fullFieldInftyPlace K hc (n+1)
    have hu : -(b : ℤ) - 127 ≤ P.ord (algebraMap F L t) := by
      apply ordTrace P (z := w) (F := F) ht
      intro σ hw
      rw [(conjugateOrders hc P σ).1.mpr rfl]
      have hzn := hnz hw
      unfold w y
      rw [P.ord_mul hzn (pow_ne_zero _ (neg_ne_zero.mpr (genNonzero _))), P.ord_pow,
        P.ord_neg, ord_fullFieldInftyPlace_gen_last]
      have h : -(b : ℤ) ≤ P.ord z := (hz hzn).1
      omega
    have hr : Place.ramificationIdx F P = 128 :=
      (Place.isTotallyRamified_iff F |>.mp
        (isTotallyRamified_fullFieldInftyPlace_succ K hc n)).trans (fullField_succ_finrank K hc n)
    have hq : P.restrict K F = fullFieldInftyPlace K hc n :=
      restrict_fullFieldInftyPlace K hc (Nat.le_succ n)
    rw [Place.ord_algebraMap_restrict K F P, hr, hq] at hu
    change -(↑((b+127)/128) : ℤ) ≤ (fullFieldInftyPlace K hc n).ord t
    omega
  · intro Q hq
    obtain ⟨R,hR⟩ := Place.restrict_surjective_of_finiteDimensional
      (fullField_isFunctionField K hc n) (fullField_isFunctionField K hc (n+1)) Q
    change R.restrict K F = Q at hR
    have hr : R ≠ fullFieldInftyPlace K hc (n+1) := by
      intro he
      apply hq
      rw [← hR,he]
      exact restrict_fullFieldInftyPlace K hc (Nat.le_succ n)
    have hu : (clearing n : ℤ) * R.ord (branch K (n+1)) ≤ R.ord (algebraMap F L t) := by
      apply ordTrace R (z := w) (F := F) ht
      intro σ hw
      obtain ⟨h1,h2⟩ := conjugateOrders hc R σ
      rw [← h2]
      have he := mt h1.mp hr
      exact stepCost hc _ he i hi (hnz hw) ((hz (hnz hw)).2 _ he)
    have he : (0 : ℤ) < Place.ramificationIdx F R := by exact_mod_cast Place.ramificationIdx_pos F R
    rw [← mapBranch, Place.ord_algebraMap_restrict K F R, Place.ord_algebraMap_restrict K F R,
      hR, mul_left_comm] at hu
    exact (mul_le_mul_iff_right₀ he).mp hu

end SantaClaus.Tower
