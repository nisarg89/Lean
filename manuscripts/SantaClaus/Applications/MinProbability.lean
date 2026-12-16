import Algorithms.SC.RandomDeadline
import Algorithms.SC.Scheduling
import Algorithms.SC.Steiner

/-! A constant margin below the rejection threshold gives a uniform
reciprocal success bound for the expected-cost and probability guarantees. -/
noncomputable section
namespace SantaClaus.MinGroup
open scoped Classical

variable {M : RandomMachine} {x : Word} {Z : Type} [Fintype Z]
  {emit : Z → Word} {valid : Z → Prop} {cost : Z → ℝ} {P Q : Word → Prop}
  {δ γ limit target : ℝ} {a : ℕ}

def Chance (a : ℕ) (γ δ : ℝ) : Prop :=
  0 < a ∧ 1/(a:ℝ) ≤ γ ∧ (0 < δ → 1/(a:ℝ) ≤ δ)

theorem chance (δ : ℝ) (hp : 0 < γ) : ∃ a, Chance a γ δ := by
  let p := if 0 < δ then min γ δ else γ
  have hpos : 0 < p := by unfold p; split <;> positivity
  obtain ⟨a,ha⟩ := exists_nat_ge (1/p)
  have ha' : (0:ℝ) < a := lt_of_lt_of_le (by positivity) ha
  have hq : 1/(a:ℝ) ≤ p := by
    rw [div_le_iff₀ ha',mul_comm]
    exact (div_le_iff₀ hpos).mp ha
  refine ⟨a,by exact_mod_cast ha',hq.trans ?_,fun h => hq.trans ?_⟩
  · unfold p
    split
    · exact min_le_left _ _
    · exact le_rfl
  · simpa only [p,ite_eq_left h] using min_le_right γ δ

-- uses: mass_union mass_nonneg
theorem wider (M : RandomMachine) (x : Word) (h : ∀ z, P z → Q z) :
    Mass M x P ≤ Mass M x Q := by
  have part := mass_union M x P (fun z => Q z ∧ ¬ P z) (fun _ a b => b.2 a)
  have e : (fun z => P z ∨ Q z ∧ ¬P z) = Q := by
    funext z
    apply propext
    specialize h z
    tauto
  rw [e] at part
  exact (le_add_of_nonneg_right (mass_nonneg M x _)).trans_eq part.symm

-- uses: mass_partition mass_nonneg
theorem rejected (hi : Function.Injective emit) (hc : ∀ z, 0 ≤ cost z)
    (reject : ∀ z, valid z → ¬P (emit z) → limit ≤ cost z) :
    Mass M x (fun w => (∃ z, valid z ∧ w = emit z) ∧ ¬P w) * limit ≤
      ∑ z, Mass M x (· = emit z) * cost z := by
  let s := Finset.univ.filter fun z => valid z ∧ ¬ P (emit z)
  have eq : (fun w => (∃ z, valid z ∧ w = emit z) ∧ ¬P w) =
      (fun w => ∃ z ∈ s, w = emit z) := by
    funext w
    apply propext
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hp⟩
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hp⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨_,hv,hp⟩ := Finset.mem_filter.mp hz
      exact ⟨⟨z,hv,rfl⟩,hp⟩
  rw [eq,mass_partition M x s (fun z w => w = emit z)
    (fun _ _ _ _ _ a b => hi (a.symm.trans b)),Finset.sum_mul]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => mul_nonneg (mass_nonneg _ _ _) (hc i)))
  refine Finset.sum_le_sum fun i h => ?_
  obtain ⟨_,hv,hp⟩ := Finset.mem_filter.mp h
  exact mul_le_mul_of_nonneg_left (reject i hv hp) (mass_nonneg _ _ _)

-- uses: wider rejected mass_union
theorem accept (hi : Function.Injective emit) (hc : ∀ z, 0 ≤ cost z)
    (reject : ∀ z, valid z → ¬P (emit z) → limit ≤ cost z)
    (honest : Mass M x (fun w => ∃ z, valid z ∧ w = emit z) = 1)
    (alg : (δ = 0 ∧ (∑ z, Mass M x (· = emit z) * cost z) ≤ target) ∨
      (0 < δ ∧ δ ≤ Mass M x (fun w => ∃ z, valid z ∧ w = emit z ∧ cost z ≤ target)))
    (hp : 0 < γ) (ha : Chance a γ δ)
    (hl : 0 < limit) (margin : target ≤ (1-γ)*limit) :
    1/(a:ℝ) ≤ Mass M x P := by
  rcases alg with ⟨_,he⟩ | ⟨hδ,hpδ⟩
  · let F (w : Word) := ∃ z, valid z ∧ w = emit z
    have split := mass_union M x (fun w => F w ∧ P w) (fun w => F w ∧ ¬ P w)
      (fun _ a b => b.2 a.2)
    have eq : (fun w => (F w ∧ P w) ∨ (F w ∧ ¬P w)) = F := by
      funext w
      apply propext
      by_cases h : P w <;> simp [h]
    change Mass M x F = 1 at honest
    rw [eq,honest] at split
    have hbad : Mass M x (fun w => F w ∧ ¬ P w) ≤ 1-γ := by
      apply le_of_mul_le_mul_right _ hl
      exact (rejected hi hc reject).trans (he.trans margin)
    apply ha.2.1.trans
    apply le_trans _ (wider M x (P := fun w => F w ∧ P w) (fun _ h => h.2))
    linarith only [split,hbad]
  · apply (ha.2.2 hδ).trans
    apply hpδ.trans
    apply wider
    rintro _ ⟨z,hv,rfl,hc'⟩
    by_contra hbad
    have hh := (reject z hv hbad).trans (hc'.trans margin)
    nlinarith only [hh,mul_pos hp hl]

omit [Fintype Z] in
-- uses: wider mass_le_one
theorem sound (honest : Mass M x (fun w => ∃ z, valid z ∧ w = emit z) = 1)
    (h : ∀ z, valid z → Q (emit z)) : Mass M x Q = 1 := by
  apply le_antisymm (mass_le_one _ _ _)
  rw [← honest]
  apply wider
  rintro _ ⟨z,hv,rfl⟩
  exact h z hv

-- uses: tab_injective natBits_injective
theorem sched_injective (s : ScheduleInput) : Function.Injective (schedOut s) := by
  intro a b h
  funext i
  exact Fin.ext (natBits_injective (congrFun (tab_injective h) i))

-- uses: tab_injective
theorem arc_injective (g : DSTInput) : Function.Injective (arcBits g) := by
  intro a b h
  apply Finset.ext
  rintro ⟨i,j⟩
  have hh := congrFun (tab_injective (congrFun (tab_injective h) i)) j
  simpa using hh

theorem cost_nonneg (s : ScheduleInput) (a : Schedule s) : 0 ≤ (makespan s a:ℝ) := by
  have h : (0:ℚ) ≤ makespan s a := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  exact_mod_cast h

end SantaClaus.MinGroup
