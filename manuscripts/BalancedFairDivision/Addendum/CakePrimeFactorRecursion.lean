import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakePrimeFactorRecursion

open Set

universe u

structure Recorder (Cake : Type u) [TopologicalSpace Cake]
    (feasible : Cake → ℝ → Prop) (lower upper : ℝ) where
  score : Cake × ℝ → ℝ
  continuousOn_score : ContinuousOn score (univ ×ˢ Icc lower upper)
  lower_neg : ∀ cake, score (cake, lower) < 0
  upper_pos : ∀ cake, 0 < score (cake, upper)
  feasible_of_zero : ∀ cake threshold, threshold ∈ Icc lower upper →
    score (cake, threshold) = 0 → feasible cake threshold

def baseRecorder {Cake : Type u} [TopologicalSpace Cake]
    {feasible : Cake → ℝ → Prop} {lower upper : ℝ}
    (value : Cake → ℝ) (continuousValue : Continuous value)
    (lower_lt : ∀ cake, lower < value cake) (lt_upper : ∀ cake, value cake < upper)
    (singleton : ∀ cake, feasible cake (value cake)) : Recorder Cake feasible lower upper where
  score := fun point => point.2 - value point.1
  continuousOn_score := (continuous_snd.sub (continuousValue.comp continuous_fst)).continuousOn
  lower_neg cake := sub_neg.mpr (lower_lt cake)
  upper_pos cake := sub_pos.mpr (lt_upper cake)
  feasible_of_zero cake threshold _ zero := by
    change threshold - value cake = 0 at zero
    rw [sub_eq_zero.mp zero]
    exact singleton cake

variable {Cake : ℕ → Type u} [∀ n, TopologicalSpace (Cake n)]
variable {feasible : ∀ n, Cake n → ℝ → Prop} {lower upper : ℝ}

def PrimeExtension (Cake : ℕ → Type u) [∀ n, TopologicalSpace (Cake n)]
    (feasible : ∀ n, Cake n → ℝ → Prop) (lower upper : ℝ) (total : ℕ) : Type u :=
  ∀ {a p : ℕ}, 0 < a → p.Prime → a * p ∣ total →
    Recorder (Cake a) (feasible a) lower upper →
    Recorder (Cake (a * p)) (feasible (a * p)) lower upper

def buildRecorder {total : ℕ} (base : Recorder (Cake 1) (feasible 1) lower upper)
    (extend : PrimeExtension Cake feasible lower upper total)
    (n : ℕ) (positive : 0 < n) (divides : n ∣ total) :
    Recorder (Cake n) (feasible n) lower upper := by
  by_cases one : n = 1
  · subst n
    exact base
  · have prime : n.minFac.Prime := Nat.minFac_prime one
    have factor : n.minFac ∣ n := Nat.minFac_dvd n
    have quotientPos : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd positive factor) prime.pos
    have mulEq : n / n.minFac * n.minFac = n := Nat.div_mul_cancel factor
    have productDivides : n / n.minFac * n.minFac ∣ total := by
      rw [mulEq]
      exact divides
    have quotientDivides : n / n.minFac ∣ total :=
      dvd_trans (Nat.dvd_mul_right (n / n.minFac) n.minFac) productDivides
    exact cast (congrArg (fun index => Recorder (Cake index) (feasible index) lower upper) mulEq)
      (extend quotientPos prime productDivides
        (buildRecorder base extend (n / n.minFac) quotientPos quotientDivides))
termination_by n
decreasing_by exact Nat.div_lt_self positive prime.one_lt

theorem Recorder.exists_feasible {Domain : Type u} [TopologicalSpace Domain]
    {feasible : Domain → ℝ → Prop} (recorder : Recorder Domain feasible lower upper)
    (cake : Domain) (ordered : lower ≤ upper) :
    ∃ threshold ∈ Icc lower upper, feasible cake threshold := by
  have continuousSlice : ContinuousOn (fun threshold => recorder.score (cake, threshold))
      (Icc lower upper) :=
    recorder.continuousOn_score.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ member => ⟨mem_univ _, member⟩)
  obtain ⟨threshold, member, zero⟩ := intermediate_value_Icc ordered continuousSlice
    (show (0 : ℝ) ∈ Icc (recorder.score (cake, lower)) (recorder.score (cake, upper)) from
      ⟨(recorder.lower_neg cake).le, (recorder.upper_pos cake).le⟩)
  exact ⟨threshold, member, recorder.feasible_of_zero cake threshold member zero⟩

theorem exists_feasible_whole_cake {n : ℕ} (positive : 0 < n)
    (whole : Cake n) (ordered : lower ≤ upper)
    (value : Cake 1 → ℝ) (continuousValue : Continuous value)
    (lower_lt : ∀ cake, lower < value cake) (lt_upper : ∀ cake, value cake < upper)
    (singleton : ∀ cake, feasible 1 cake (value cake))
    (extend : PrimeExtension Cake feasible lower upper n) :
    ∃ threshold ∈ Icc lower upper, feasible n whole threshold :=
  (buildRecorder (baseRecorder value continuousValue lower_lt lt_upper singleton)
    extend n positive (dvd_refl n)).exists_feasible whole ordered


end FairDivision.BF.Addendum.CakePrimeFactorRecursion
