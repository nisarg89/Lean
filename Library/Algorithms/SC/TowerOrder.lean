module

public import PaperLib.FieldTheory.FunctionField.GarciaStichtenothTower
public import PaperLib.FieldTheory.FunctionField.GoppaCode
import all Papers.arxiv_1807_01166.GarciaStichtenothGenus
import TauCeti.FieldTheory.FunctionField.Place.Degree

/-! Bounds on the finite poles of every generator of the Garcia–Stichtenoth tower.
A single polynomial in the initial variable clears all those poles. -/
public section
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth TauCeti TauCeti.AlgebraicGeometry

/-- A nonzero section with just the pole mP cannot have order above m elsewhere. -/
theorem ord_le_of_section {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : IsFunctionField K F) {P Q : Place K F} (hP : P.degree = 1) (hne : Q ≠ P)
    {m : ℕ} {f : F} (hf : f ≠ 0)
    (hs : f ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P)) : Q.ord f ≤ m := by
  by_contra! h
  let D : Divisor K F := (m : ℤ) • WeilDivisor.ofPoint P - Q.ord f • WeilDivisor.ofPoint Q
  have hdeg : Divisor.degree D < 0 := by
    have hq : (1 : ℤ) ≤ Q.degree := by exact_mod_cast Q.one_le_degree_of_isFunctionField hF
    have hh : Q.ord f ≤ Q.ord f * (Q.degree : ℤ) := le_mul_of_one_le_right (by omega) hq
    unfold D
    rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_zsmul,
      Divisor.degree_ofPoint, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one]
    omega
  have hmem : f ∈ riemannRochSpace D := by
    refine (mem_riemannRochSpace_iff_neg_le_ord hf).mpr fun R => ?_
    unfold D
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul (Q.ord f)]
    by_cases hr : R = Q
    · subst R
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne,
        WeilDivisor.coeff_ofPoint_self, mul_zero, mul_one]
      omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hr, mul_zero, sub_zero]
      exact (mem_riemannRochSpace_iff_neg_le_ord hf).mp hs R
  rw [riemannRochSpace_eq_bot_of_degree_neg hF hdeg, Submodule.mem_bot] at hmem
  exact hf hmem

variable {K : Type*} [Field K] {n : ℕ}

def branch (K : Type*) [Field K] (n : ℕ) : fullField K 128 n :=
  gen K 128 n 0 ^ 128 + gen K 128 n 0

theorem genNonzero (i : Fin (n+1)) : gen K 128 n i ≠ 0 := by
  exact Papers.arxiv_1807_01166.gen_ne_zero (by decide : 2 ≤ 128) i

theorem additiveNonzero (i : Fin (n+1)) : gen K 128 n i ^ 128 + gen K 128 n i ≠ 0 := by
  rw [Papers.arxiv_1807_01166.pow_add_self_eq_mul _ (by decide : 1 ≤ 128)]
  exact mul_ne_zero (genNonzero i)
    (Papers.arxiv_1807_01166.gen_pow_sub_one_add_one_ne_zero (by decide : 2 ≤ 128) i)

theorem branchNonzero : branch K n ≠ 0 := by
  exact additiveNonzero 0

private theorem orderAddCases {F : Type*} [Field F] [Algebra K F] (Q : Place K F)
    {x : F} (hx : x ≠ 0) (h : Q.ord x ≠ 0) :
    Q.ord (x ^ 128 + x) = min (128 * Q.ord x) (Q.ord x) := by
  have hn : Q.ord (x ^ 128) ≠ Q.ord x := by rw [Q.ord_pow]; omega
  rw [Q.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hx) hx hn, Q.ord_pow]
  norm_num

private theorem orderAddStep (Q : Place K (fullField K 128 n)) (i : Fin n) :
    |Q.ord (gen K 128 n i.succ ^ 128 + gen K 128 n i.succ)| ≤
      128 * |Q.ord (gen K 128 n i.castSucc ^ 128 + gen K 128 n i.castSucc)| := by
  let x := gen K 128 n i.castSucc
  have hx : x ≠ 0 := genNonzero _
  have hden : x ^ (128 - 1) + 1 ≠ 0 :=
    Papers.arxiv_1807_01166.gen_pow_sub_one_add_one_ne_zero (by decide : 2 ≤ 128) _
  have heq : gen K 128 n i.succ ^ 128 + gen K 128 n i.succ = x ^ 128 / (x ^ (128 - 1) + 1) :=
    Papers.arxiv_1807_01166.gen_step_eq (by decide : 2 ≤ 128) i.isLt
  have ho : Q.ord (x ^ 128 + x) = Q.ord x + Q.ord (x ^ (128 - 1) + 1) := by
    rw [Papers.arxiv_1807_01166.pow_add_self_eq_mul _ (by decide : 1 ≤ 128), Q.ord_mul hx hden]
  rw [heq, Q.ord_div (pow_ne_zero _ hx) hden, Q.ord_pow]
  change |(↑(128 : ℕ) : ℤ) * Q.ord x - Q.ord (x ^ (128 - 1) + 1)| ≤ 128 * |Q.ord (x ^ 128 + x)|
  rw [abs_eq_max_neg, abs_eq_max_neg]
  by_cases h : Q.ord x = 0
  · omega
  · have := orderAddCases Q hx h
    omega

theorem orderAddBound (Q : Place K (fullField K 128 n)) (i : Fin (n+1)) :
    |Q.ord (gen K 128 n i ^ 128 + gen K 128 n i)| ≤
      128 ^ i.val * |Q.ord (branch K n)| := by
  induction i using Fin.induction with
  | zero => simp [branch]
  | succ i ih =>
    refine (orderAddStep Q i).trans ?_
    rw [Fin.val_succ, pow_succ' (128:ℤ), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

theorem orderGenBound (Q : Place K (fullField K 128 n)) (i : Fin (n+1)) :
    |Q.ord (gen K 128 n i)| ≤ 128 ^ n * |Q.ord (branch K n)| := by
  have ha : |Q.ord (gen K 128 n i)| ≤ |Q.ord (gen K 128 n i ^ 128 + gen K 128 n i)| := by
    by_cases h : Q.ord (gen K 128 n i) = 0
    · rw [h,abs_zero]; exact abs_nonneg _
    rw [orderAddCases Q (genNonzero i) h, abs_eq_max_neg, abs_eq_max_neg]
    omega
  exact ha.trans ((orderAddBound Q i).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.le_of_lt_succ i.isLt)) (abs_nonneg _)))

variable [Fintype K] (hc : Fintype.card K = 128 ^ 2)

theorem infinityBranch (n : ℕ) :
    (fullFieldInftyPlace K hc n).ord (branch K n) = -(128 * 128 ^ n : ℤ) := by
  have h := ord_fullFieldInftyPlace_gen_zero K hc n
  push_cast at h
  have hp : (0 : ℤ) < 128 ^ n := by positivity
  unfold branch
  rw [orderAddCases _ (genNonzero _) (by rw [h]; omega), h]
  omega

theorem finiteBranch (Q : Place K (fullField K 128 n)) (hq : Q ≠ fullFieldInftyPlace K hc n) :
    0 ≤ Q.ord (branch K n) ∧ Q.ord (branch K n) ≤ 128 * 128 ^ n := by
  have hr : ∀ P : Place K (fullField K 128 n), P ≠ fullFieldInftyPlace K hc n →
      0 ≤ P.ord (branch K n) := by
    intro P hp
    have hx := not_lt.mp (mt (eq_fullFieldInftyPlace_iff_ord_gen_zero_neg K hc n P).mpr hp)
    apply P.mem_integers_iff_ord_nonneg.mp
    have hi := P.mem_integers_iff_ord_nonneg.mpr hx
    exact add_mem (pow_mem hi _) hi
  refine ⟨hr Q hq, ?_⟩
  have hs : branch K n ∈ riemannRochSpace
      ((↑(128 * 128 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint (fullFieldInftyPlace K hc n)) := by
    refine (mem_riemannRochSpace_zsmul_ofPoint_iff branchNonzero).mpr ⟨?_,hr⟩
    rw [infinityBranch]
    push_cast
    exact le_rfl
  exact_mod_cast ord_le_of_section (fullField_isFunctionField K hc n)
    (degree_fullFieldInftyPlace K hc n) hq branchNonzero hs

end SantaClaus.Tower
