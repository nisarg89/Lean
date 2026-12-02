import FairDivision.Finite.ProjectedAllocation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.IdenticalItemsClassMixture

private theorem class_mixture_fin {n : ℕ} (total : Fin n → ℝ)
    (hn : 2 ≤ n) (hnonneg : ∀ c, 0 ≤ total c) (hcap : ∀ c, total c ≤ 1)
    (htotal : ∑ c, total c = 2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (owner : Ω → Fin 2 → Fin n),
      (∀ outcome, 0 ≤ w outcome) ∧ (∑ outcome, w outcome) = 1 ∧
      (∀ outcome, 0 < w outcome → owner outcome 0 ≠ owner outcome 1) ∧
      ∀ (g : Fin 2) (c : Fin n),
        (∑ outcome, w outcome * (if owner outcome g = c then 1 else 0)) = total c / 2 := by
  classical
  have hnpos : 0 < n := by omega
  let x : Fin n → Fin 2 → ℝ := fun c _ => total c / 2
  have hx : IsBalancedFractional x := by
    refine ⟨fun c _ => div_nonneg (hnonneg c) (by norm_num), fun g => ?_, fun c => ?_⟩
    · simp only [x, div_eq_mul_inv, ← Finset.sum_mul, htotal]
      norm_num
    · have hrow : (∑ g : Fin 2, x c g) = total c := by
        rw [Fin.sum_univ_two]
        exact add_halves (total c)
      rw [hrow]
      by_cases heq : n = 2
      · subst n
        have hsum : total 0 + total 1 = 2 := by simpa [Fin.sum_univ_two] using htotal
        have hzero := hcap 0
        have hone := hcap 1
        constructor <;> fin_cases c <;> norm_num <;> linarith
      · have hdiv : 2 / n = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]
        exact ⟨by simpa using hnonneg c, by simpa using hcap c⟩
  obtain ⟨w, hw, hsum, hmatrix⟩ := exists_slot_perm_decomposition hnpos x hx
  refine ⟨_, inferInstance, w, slotPermAllocation hnpos, hw, hsum, ?_, ?_⟩
  · intro σ hpos heq
    have hbalanced := slotPermAllocation_balanced hnpos σ
      (positive_weight_perm_respects_dummy hnpos x w hw hmatrix σ hpos)
      (slotPermAllocation hnpos σ 0)
    have hcard : (bundle (slotPermAllocation hnpos σ) (slotPermAllocation hnpos σ 0)).card = 2 := by
      have hfull : bundle (slotPermAllocation hnpos σ) (slotPermAllocation hnpos σ 0) =
          Finset.univ := by
        ext g
        fin_cases g <;> simp [bundle, heq]
      simp [hfull]
    rw [hcard] at hbalanced
    have hupper : upperSize n 2 ≤ 1 := by
      by_cases heq : n = 2
      · subst n; decide
      · have hdiv : 2 / n = 0 := Nat.div_eq_of_lt (by omega)
        simp only [upperSize, hdiv, zero_add]
        split <;> omega
    have hfloor : 2 / n ≤ 1 := by
      unfold upperSize at hupper
      omega
    omega
  · intro g c
    let column := assignmentColumnEquiv n 2 hnpos (.inl g)
    have hentry (σ : Equiv.Perm (AssignmentSlot n 2)) (offset : Fin (2 / n) ⊕ Unit) :
        σ.permMatrix ℝ (c, offset) column = if (c, offset) = σ.symm column then 1 else 0 := by
      have hmatrixEntry : σ.permMatrix ℝ (c, offset) column =
          if σ (c, offset) = column then 1 else 0 := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
      simpa only [σ.eq_symm_apply] using hmatrixEntry
    have hcolumn (σ : Equiv.Perm (AssignmentSlot n 2)) :
        (∑ offset : Fin (2 / n) ⊕ Unit, σ.permMatrix ℝ (c, offset) column) =
          if slotPermAllocation hnpos σ g = c then 1 else 0 := by
      simp only [hentry]
      change _ = if (σ.symm column).1 = c then 1 else 0
      obtain ⟨owner, offset⟩ := σ.symm column
      by_cases howner : owner = c
      · subst owner; simp [Prod.mk.injEq]
      · simp [Prod.mk.injEq, howner, Ne.symm howner]
    calc
      _ = ∑ σ, w σ * (∑ offset : Fin (2 / n) ⊕ Unit, σ.permMatrix ℝ (c, offset) column) := by
        simp only [hcolumn]
      _ = ∑ offset : Fin (2 / n) ⊕ Unit, ∑ σ, w σ * σ.permMatrix ℝ (c, offset) column := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ offset : Fin (2 / n) ⊕ Unit, squareExpandedMatrix hnpos x (c, offset) column := by
        apply Finset.sum_congr rfl
        intro offset _
        simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          congrArg (fun M : Matrix (AssignmentSlot n 2) (AssignmentSlot n 2) ℝ =>
            M (c, offset) column) hmatrix
      _ = total c / 2 := by
        simpa only [column, squareExpandedMatrix, Equiv.symm_apply_apply, x] using
          expanded_real_agent_sum x hx c g

theorem exists_class_mixture {Class : Type*} [Fintype Class] [DecidableEq Class]
    (total : Class → ℝ) (hnonneg : ∀ c, 0 ≤ total c) (hcap : ∀ c, total c ≤ 1)
    (htotal : ∑ c, total c = 2) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (owner : Ω → Fin 2 → Class),
      (∀ outcome, 0 ≤ w outcome) ∧ (∑ outcome, w outcome) = 1 ∧
      (∀ outcome, 0 < w outcome → owner outcome 0 ≠ owner outcome 1) ∧
      ∀ (g : Fin 2) (c : Class),
        (∑ outcome, w outcome * (if owner outcome g = c then 1 else 0)) = total c / 2 := by
  classical
  have hcard : (2 : ℝ) ≤ Fintype.card Class := calc
    _ = ∑ c, total c := htotal.symm
    _ ≤ ∑ _ : Class, (1 : ℝ) := Finset.sum_le_sum (fun c _ => hcap c)
    _ = _ := by simp
  let e := Fintype.equivFin Class
  have hsum : (∑ c, total (e.symm c)) = 2 := (Equiv.sum_comp e.symm total).trans htotal
  obtain ⟨Ω, inst, w, owner, hw, hmass, hdistinct, hmarg⟩ := class_mixture_fin
    (fun c => total (e.symm c)) (by exact_mod_cast hcard)
    (fun c => hnonneg _) (fun c => hcap _) hsum
  refine ⟨Ω, inst, w, fun o g => e.symm (owner o g), hw, hmass, ?_, ?_⟩
  · intro o ho heq
    exact hdistinct o ho (e.symm.injective heq)
  · intro g c
    simpa only [Equiv.symm_apply_eq, Equiv.symm_apply_apply] using hmarg g (e c)

def classTotal {Item Class : Type*} [Fintype Item] [DecidableEq Class]
    (classOf : Item → Class) (x : Item → ℝ) (c : Class) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => classOf a = c), x a

def pairIndicator {Item : Type*} [DecidableEq Item] (pair : Item × Item) (a : Item) : ℝ :=
  (if pair.1 = a then 1 else 0) + (if pair.2 = a then 1 else 0)

def crossClassPairIndicators {Item Class : Type*} [DecidableEq Item]
    (classOf : Item → Class) : Set (Item → ℝ) :=
  {v | ∃ pair : Item × Item, classOf pair.1 ≠ classOf pair.2 ∧ pairIndicator pair = v}

private theorem product_marginal {Item : Type*} [Fintype Item] [DecidableEq Item]
    (left right : Item → ℝ) (target : Item) :
    (∑ a, ∑ b, left a * right b * pairIndicator (a, b) target) =
      left target * (∑ b, right b) + (∑ a, left a) * right target := by
  calc
    _ = (∑ a, left a * (if a = target then 1 else 0)) * (∑ b, right b) +
        (∑ a, left a) * (∑ b, right b * (if b = target then 1 else 0)) := by
      simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      unfold pairIndicator
      ring
    _ = _ := by simp [mul_ite]

universe u v

variable {Item : Type u} {Class : Type v} [Fintype Item] [Fintype Class]
  [DecidableEq Item] [DecidableEq Class]

theorem exists_cross_class_pair_mixture (classOf : Item → Class) (x : Item → ℝ)
    (hx : ∀ a, 0 ≤ x a) (hcap : ∀ c, classTotal classOf x c ≤ 1)
    (hsum : ∑ a, x a = 2) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (w : Ω → ℝ) (pair : Ω → Item × Item),
      (∀ o, 0 ≤ w o) ∧ (∑ o, w o) = 1 ∧
      (∀ o, 0 < w o → classOf (pair o).1 ≠ classOf (pair o).2) ∧
      ∑ o, w o • pairIndicator (pair o) = x := by
  classical
  let total := classTotal classOf x
  have htotal_nonneg (c : Class) : 0 ≤ total c := Finset.sum_nonneg (fun a _ => hx a)
  have htotal_sum : (∑ c, total c) = 2 :=
    (Finset.sum_fiberwise_of_maps_to (by simp) x).trans hsum
  obtain ⟨Ω, inst, w, owner, hw, hmass, hdistinct, hmarg⟩ :=
    exists_class_mixture total htotal_nonneg hcap htotal_sum
  let conditional (c : Class) (a : Item) := if classOf a = c then x a / total c else 0
  have hcond_nonneg (c : Class) (a : Item) : 0 ≤ conditional c a := by
    exact ite_nonneg (div_nonneg (hx a) (htotal_nonneg c)) le_rfl
  have hcond_sum (c : Class) (hc : 0 < total c) : (∑ a, conditional c a) = 1 := by
    change (∑ a, if classOf a = c then x a / total c else 0) = 1
    rw [← Finset.sum_filter]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change total c * (total c)⁻¹ = 1
    exact mul_inv_cancel₀ hc.ne'
  have howner_pos (o : Ω) (ho : 0 < w o) (g : Fin 2) : 0 < total (owner o g) := by
    have hle : w o ≤ total (owner o g) / 2 := by
      rw [← hmarg g (owner o g)]
      have hle := Finset.single_le_sum (f := fun z => w z *
        (if owner z g = owner o g then (1 : ℝ) else 0))
        (fun z _ => mul_nonneg (hw z) (ite_nonneg zero_le_one le_rfl)) (Finset.mem_univ o)
      simpa using hle
    linarith
  let weight (out : Ω × (Item × Item)) :=
    w out.1 * (conditional (owner out.1 0) out.2.1 * conditional (owner out.1 1) out.2.2)
  refine ⟨Ω × (Item × Item), inferInstance, weight, Prod.snd, ?_, ?_, ?_, ?_⟩
  · intro out
    exact mul_nonneg (hw out.1) (mul_nonneg (hcond_nonneg _ _) (hcond_nonneg _ _))
  · rw [Fintype.sum_prod_type, ← hmass]
    apply Finset.sum_congr rfl
    intro o _
    by_cases hz : w o = 0
    · simp [weight, hz]
    · have ho := (hw o).lt_of_ne' hz
      change (∑ pair : Item × Item, w o *
        (conditional (owner o 0) pair.1 * conditional (owner o 1) pair.2)) = _
      rw [← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
        hcond_sum _ (howner_pos o ho 0), hcond_sum _ (howner_pos o ho 1)]
      simp only [mul_one]
  · intro out hpos
    have ho : 0 < w out.1 := by
      by_contra! hn
      have hz := le_antisymm hn (hw out.1)
      simp [weight, hz] at hpos
    have hl : classOf out.2.1 = owner out.1 0 := by
      by_contra hn
      simp [weight, conditional, hn] at hpos
    have hr : classOf out.2.2 = owner out.1 1 := by
      by_contra hn
      simp [weight, conditional, hn] at hpos
    change classOf out.2.1 ≠ classOf out.2.2
    simpa only [hl, hr] using hdistinct out.1 ho
  · funext target
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hmoment (o : Ω) :
        (∑ pair : Item × Item, weight (o, pair) * pairIndicator pair target) =
          w o * (conditional (owner o 0) target + conditional (owner o 1) target) := by
      by_cases hz : w o = 0
      · simp [weight, hz]
      · have ho := (hw o).lt_of_ne' hz
        calc
          _ = w o * (∑ pair : Item × Item, conditional (owner o 0) pair.1 *
              conditional (owner o 1) pair.2 * pairIndicator pair target) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro pair _
            dsimp only [weight]
            ring
          _ = _ := by
            rw [Fintype.sum_prod_type, product_marginal, hcond_sum _ (howner_pos o ho 0),
              hcond_sum _ (howner_pos o ho 1), mul_one, one_mul]
    have hhalf (g : Fin 2) : (∑ o, w o * conditional (owner o g) target) = x target / 2 := by
      let c := classOf target
      calc
        _ = (∑ o, w o * (if owner o g = c then 1 else 0)) * (x target / total c) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro o _
          by_cases heq : owner o g = c
          · simp [conditional, heq, c]
          · simp [conditional, heq, Ne.symm heq, c]
        _ = _ := by
          rw [hmarg]
          by_cases hz : total c = 0
          · have hle : x target ≤ total c := Finset.single_le_sum (fun a _ => hx a)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            have hzero : x target = 0 := le_antisymm (hz ▸ hle) (hx target)
            simp [hz, hzero]
          · calc
              _ = (x target / 2) * (total c / total c) := by ring
              _ = _ := by rw [div_self hz, mul_one]
    calc
      _ = ∑ o, w o * (conditional (owner o 0) target + conditional (owner o 1) target) := by
        apply Finset.sum_congr rfl
        intro o _
        simpa only [Fintype.sum_prod_type] using hmoment o
      _ = (∑ o, w o * conditional (owner o 0) target) +
          (∑ o, w o * conditional (owner o 1) target) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ = _ := by rw [hhalf 0, hhalf 1, add_halves]

theorem mem_convexHull_crossClassPairIndicators (classOf : Item → Class) (x : Item → ℝ)
    (hx : ∀ a, 0 ≤ x a) (hcap : ∀ c, classTotal classOf x c ≤ 1)
    (hsum : ∑ a, x a = 2) : x ∈ convexHull ℝ (crossClassPairIndicators classOf) := by
  classical
  obtain ⟨Ω, inst, w, pair, hw, hmass, hdistinct, hmean⟩ :=
    exists_cross_class_pair_mixture classOf x hx hcap hsum
  rw [← hmean, ← Fintype.sum_subset (s := {o | w o ≠ 0})
    fun o ho => Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_smul ho⟩]
  exact (convex_convexHull ℝ _).sum_mem (fun o _ => hw o)
    (by rwa [Finset.sum_filter_ne_zero]) fun o ho =>
      subset_convexHull ℝ _ ⟨pair o, hdistinct o ((hw o).lt_of_ne' (Finset.mem_filter.mp ho).2), rfl⟩


end FairDivision.BF.Addendum.IdenticalItemsClassMixture
