import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Interval.Finset.Fin

/-! The uniform mean length of a finite ternary prefix code. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.PrefixCode

open scoped BigOperators

def uniformMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a : α, f a) / (Fintype.card α : ℝ)

/-- Kraft's inequality and Jensen give the base-three logarithm of the number of inputs. -/
theorem uniformMean_length_ge_log {α : Type*} [Fintype α] [Nonempty α]
    (code : α → List (Fin 3)) (hinj : Function.Injective code)
    (hprefix : InformationTheory.IsPrefixFree (Set.range code)) :
    Real.log (Fintype.card α : ℝ) / Real.log 3 ≤
      uniformMean (fun a => ((code a).length : ℝ)) := by
  classical
  let N : ℝ := Fintype.card α
  let len : α → ℝ := fun a => (code a).length
  let x : α → ℝ := fun a => len a * (-Real.log 3)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hprefix' : InformationTheory.IsPrefixFree
      (↑(Finset.univ.image code) : Set (List (Fin 3))) := by
    simpa using hprefix
  have hK : (∑ a : α, (1 / (3 : ℝ)) ^ (code a).length) ≤ 1 := by
    have hK' := hprefix'.finsetSum_one_div_card_pow_length_le_one
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)] at hK'
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hK'
  have hweights : (∑ _ : α, 1 / N) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    change N * (1 / N) = 1
    field_simp
  have hJ : Real.exp (∑ a : α, (1 / N) * x a) ≤
      ∑ a : α, (1 / N) * Real.exp (x a) := by
    simpa only [smul_eq_mul] using
      (strictConvexOn_exp.convexOn.map_sum_le (t := Finset.univ) (w := fun _ : α => 1 / N)
        (p := x) (fun _ _ => by positivity) hweights (fun _ _ => Set.mem_univ _))
  have hexp (a : α) : Real.exp (x a) = (1 / (3 : ℝ)) ^ (code a).length := by
    change Real.exp (((code a).length : ℝ) * (-Real.log 3)) = _
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hmean : (∑ a : α, (1 / N) * x a) = uniformMean len * (-Real.log 3) := by
    change (∑ a : α, (1 / N) * (len a * (-Real.log 3))) = _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.mul_sum, uniformMean]
    simp only [div_eq_mul_inv, one_mul, N, mul_comm ((Fintype.card α : ℝ)⁻¹)]
  rw [hmean] at hJ
  simp_rw [hexp] at hJ
  rw [← Finset.mul_sum] at hJ
  have hw : 0 ≤ 1 / N := by positivity
  have h : Real.exp (uniformMean len * (-Real.log 3)) ≤ 1 / N :=
    hJ.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hK hw)
  have hE : Real.exp (-Real.log N) = 1 / N := by
    rw [Real.exp_neg, Real.exp_log hN, one_div]
  rw [← hE] at h
  have h' := Real.exp_le_exp.mp h
  change Real.log N / Real.log 3 ≤ uniformMean len
  apply (div_le_iff₀ hlog).2
  linarith only [h', show uniformMean len * (-Real.log 3) =
    -(uniformMean len * Real.log 3) from mul_neg _ _]

end FairDivision.Cake.PrefixCode
