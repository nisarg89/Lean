import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model
import Mathlib.Analysis.Convex.Birkhoff

/-! Slot expansion for arbitrary integer lower and upper quotas. Mandatory slots
accept only real items. Optional slots share each agent's remaining real mass. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval

open Matrix

abbrev SlotKind (l k : ℕ) := Fin l ⊕ Fin k
abbrev Slot (n l k : ℕ) := Fin n × SlotKind l k
abbrev Column (n m l k : ℕ) := Fin m ⊕ Fin (n * (l + k) - m)

noncomputable def slotLoad (l k : ℕ) (s : ℝ) : SlotKind l k → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => (s - l) / k)

noncomputable def slotTable {n m : ℕ} (l k : ℕ) (x : Fin n → Fin m → ℝ)
    (a : Slot n l k) : Column n m l k → ℝ :=
  Sum.elim (fun g => (slotLoad l k (∑ j, x a.1 j) a.2 / (∑ j, x a.1 j)) * x a.1 g)
    (fun _ => (1 - slotLoad l k (∑ j, x a.1 j) a.2) / ((n*(l+k)-m : ℕ) : ℝ))

theorem slotLoad_bounds (l k : ℕ) (s : ℝ) (hl : (l : ℝ) ≤ s)
    (hh : s ≤ (l : ℝ) + k) (u : SlotKind l k) :
    0 ≤ slotLoad l k s u ∧ slotLoad l k s u ≤ 1 := by
  cases u with
  | inl a => simp [slotLoad]
  | inr b =>
    have hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt b.isLt
    change 0 ≤ (s - l) / k ∧ (s - l) / k ≤ 1
    exact ⟨div_nonneg (sub_nonneg.mpr hl) hk.le, (div_le_iff₀ hk).mpr (by linarith)⟩

theorem sum_slotLoad (l k : ℕ) (s : ℝ) (hl : (l : ℝ) ≤ s)
    (hh : s ≤ (l : ℝ) + k) : ∑ u, slotLoad l k s u = s := by
  simp only [SlotKind, Fintype.sum_sum_type, slotLoad, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  by_cases hk : k = 0
  · subst k
    simp at hh ⊢
    exact le_antisymm hl hh
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
    ring

private theorem total_mass {n m : ℕ} {lo hi : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : FractionalFeasible lo hi x) : ∑ i, ∑ g, x i g = (m : ℝ) := by
  rw [Finset.sum_comm]
  simp [hx.2.1]

private theorem items_le_slots {n m l k : ℕ} {x : Fin n → Fin m → ℝ}
    (hx : FractionalFeasible (l : ℝ) ((l : ℝ) + k) x) : m ≤ n * (l+k) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hx.2.2 i).2)
  rw [total_mass hx] at h
  exact_mod_cast (by simpa [mul_add] using h : (m : ℝ) ≤ n * ((l : ℝ)+k))

private theorem row_entry_zero {n m : ℕ} {lo hi : ℝ} {x : Fin n → Fin m → ℝ}
    (hx : FractionalFeasible lo hi x) (i : Fin n) (g : Fin m)
    (hz : ∑ j, x i j = 0) : x i g = 0 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := x i)
    (fun t _ => hx.1 i t) (Finset.mem_univ g)
  exact le_antisymm (hz ▸ h) (hx.1 _ _)

theorem slotTable_bistochastic {n m l k : ℕ} (x : Fin n → Fin m → ℝ)
    (hx : FractionalFeasible (l : ℝ) ((l : ℝ) + k) x) :
    (∀ s c, 0 ≤ slotTable l k x s c) ∧
    (∀ s, ∑ c, slotTable l k x s c = 1) ∧
    (∀ c, ∑ s, slotTable l k x s c = 1) ∧
    ∀ i g, (∑ u : SlotKind l k, slotTable l k x (i,u) (.inl g)) = x i g := by
  classical
  let mass (i : Fin n) : ℝ := ∑ j, x i j
  let load (a : Slot n l k) : ℝ := slotLoad l k (mass a.1) a.2
  let D := n*(l+k)-m
  have hb (a : Slot n l k) : 0 ≤ load a ∧ load a ≤ 1 :=
    slotLoad_bounds _ _ _ (hx.2.2 a.1).1 (hx.2.2 a.1).2 a.2
  have hsum (i : Fin n) : ∑ u, load (i,u) = mass i :=
    sum_slotLoad _ _ _ (hx.2.2 i).1 (hx.2.2 i).2
  have hsumAll : (∑ a, load a) = (m : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hsum]
    exact total_mass hx
  have hD : (D : ℝ) = (n : ℝ) * ((l : ℝ) + k) - m := by
    simp [D, Nat.cast_sub (items_le_slots hx)]
  have hrem : (∑ a, (1 - load a)) = (D : ℝ) := by
    rw [Finset.sum_sub_distrib, hsumAll, hD]
    simp [Slot, SlotKind]
  have hrowReal (a : Slot n l k) :
      (∑ g : Fin m, slotTable l k x a (.inl g)) = load a := by
    change (∑ g, load a / mass a.1 * x a.1 g) = load a
    rw [← Finset.mul_sum]
    change load a / mass a.1 * mass a.1 = load a
    by_cases hz : mass a.1 = 0
    · have hle := Finset.single_le_sum (s := Finset.univ) (f := fun u => load (a.1,u))
          (fun u _ => (hb (a.1,u)).1) (Finset.mem_univ a.2)
      rw [hsum, hz] at hle
      have hz' : load a = 0 := le_antisymm hle (hb a).1
      simp [hz']
    · exact div_mul_cancel₀ _ hz
  have hreal (i : Fin n) (g : Fin m) :
      (∑ u : SlotKind l k, slotTable l k x (i,u) (.inl g)) = x i g := by
    change (∑ u, load (i,u) / mass i * x i g) = x i g
    rw [← Finset.sum_mul, ← Finset.sum_div, hsum]
    by_cases hz : mass i = 0
    · simp [row_entry_zero hx i g hz]
    · simp [hz]
  refine ⟨?_, ?_, ?_, hreal⟩
  · intro a c
    cases c with
    | inl g =>
      exact mul_nonneg (div_nonneg (hb a).1 (Finset.sum_nonneg fun g _ => hx.1 _ g)) (hx.1 _ _)
    | inr d =>
      exact div_nonneg (sub_nonneg.mpr (hb a).2) (Nat.cast_nonneg _)
  · intro a
    rw [Fintype.sum_sum_type, hrowReal]
    change load a + (∑ _ : Fin D, (1-load a) / D) = 1
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    by_cases hd : (D : ℝ) = 0
    · have hp := Finset.single_le_sum (s := Finset.univ) (f := fun b => 1 - load b)
          (fun b _ => sub_nonneg.mpr (hb b).2) (Finset.mem_univ a)
      rw [hrem, hd] at hp
      simp [hd]
      linarith [(hb a).2]
    · field_simp
      ring
  · intro c
    cases c with
    | inl g =>
      rw [Fintype.sum_prod_type]
      simp_rw [hreal]
      exact hx.2.1 g
    | inr d =>
      change (∑ a, (1 - load a) / D) = 1
      rw [← Finset.sum_div, hrem]
      apply div_self
      exact_mod_cast (Nat.zero_lt_of_lt d.isLt).ne'


/-- A slot permutation avoiding mandatory-to-dummy edges projects to a
complete allocation satisfying the stated integer bounds. -/
theorem perm_feasible {n m l k : ℕ} (f : Slot n l k ≃ Column n m l k)
    (h : ∀ (i : Fin n) (u : Fin l) (d : Fin (n*(l+k)-m)), f (i,.inl u) ≠ .inr d) :
    IntegralFeasible (l : ℤ) ((l : ℤ) + k) (fun g => (f.symm (.inl g)).1) := by
  classical
  let A : Allocation n m := fun g => (f.symm (.inl g)).1
  intro i
  have owner (g : bundle A i) : (f.symm (.inl g.val)).1 = i :=
    (Finset.mem_filter.mp g.property).2
  let F (g : bundle A i) : SlotKind l k := (f.symm (.inl g.val)).2
  have hF : Function.Injective F := by
    intro g j he
    have hpair : f.symm (.inl g.val) = f.symm (.inl j.val) :=
      Prod.ext ((owner g).trans (owner j).symm) he
    exact Subtype.ext (Sum.inl.inj (f.symm.injective hpair))
  have hupper := Fintype.card_le_of_injective F hF
  have hreal (u : Fin l) : ∃ g : Fin m, f (i,.inl u) = .inl g := by
    cases he : f (i,.inl u) with
    | inl g => exact ⟨g, rfl⟩
    | inr d => exact (h i u d he).elim
  choose g hg using hreal
  have hslot (u) : f.symm (.inl (g u)) = (i,.inl u) := by rw [← hg u, f.symm_apply_apply]
  let G (u : Fin l) : bundle A i := ⟨g u, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, congrArg Prod.fst (hslot u)⟩⟩
  have hG : Function.Injective G := by
    intro u a he
    have hg' : g u = g a := congrArg Subtype.val he
    have hpair : (i,Sum.inl (β := Fin k) u) = (i,.inl a) := by
      rw [← hslot u, ← hslot a, hg']
    exact Sum.inl.inj (congrArg Prod.snd hpair)
  have hlower := Fintype.card_le_of_injective G hG
  simp only [SlotKind, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hlower hupper
  exact ⟨by exact_mod_cast hlower, by exact_mod_cast hupper⟩

/-- Projecting the real-item column of a permutation assigns its entire
unit to the owner of its unique occupied slot. -/
theorem perm_project {n m l k : ℕ} (f : Slot n l k ≃ Column n m l k)
    (i : Fin n) (g : Fin m) :
    (∑ u : SlotKind l k, if f (i,u) = .inl g then (1 : ℝ) else 0) =
      integralFractional (fun j => (f.symm (.inl j)).1) i g := by
  classical
  have huh (u : SlotKind l k) : f (i,u) = .inl g ↔ (i,u) = f.symm (.inl g) :=
    f.eq_symm_apply.symm
  simp_rw [huh]
  unfold integralFractional
  cases he : f.symm (.inl g) with
  | mk j a =>
    by_cases hij : j = i
    · subst j
      simp [he]
    · simp [he, Prod.mk.injEq, hij, Ne.symm hij]

/-- Convex combinations preserve complete columns and both interval bounds. -/
theorem fractionalFeasible_convex (n m : ℕ) (lo hi : ℝ) :
    Convex ℝ {x : Fin n → Fin m → ℝ | FractionalFeasible lo hi x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i g => add_nonneg (mul_nonneg ha (hx.1 i g)) (mul_nonneg hb (hy.1 i g)), ?_, ?_⟩
  · intro g
    change ∑ i, (a*x i g + b*y i g) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1, hy.2.1]
    simpa using hab
  · intro i
    change lo ≤ ∑ g, (a*x i g + b*y i g) ∧ (∑ g, (a*x i g + b*y i g)) ≤ hi
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨h₁,h₂⟩ := hx.2.2 i
    obtain ⟨h₃,h₄⟩ := hy.2.2 i
    constructor
    · calc
        lo = a*lo+b*lo := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₃ hb)
    · calc
        _ ≤ a*hi+b*hi := add_le_add (mul_le_mul_of_nonneg_left h₂ ha) (mul_le_mul_of_nonneg_left h₄ hb)
        _ = hi := by rw [← add_mul, hab, one_mul]

/-- Every interval-feasible point is an exact convex combination of feasible
integral assignments. The decomposition is over real probabilities. -/
theorem mem_integralHull_nat {n m l k : ℕ} (x : Fin n → Fin m → ℝ)
    (hx : FractionalFeasible (l : ℝ) ((l : ℝ) + k) x) :
    x ∈ convexHull ℝ (integralFractional '' {A : Allocation n m |
      IntegralFeasible (l : ℤ) ((l : ℤ) + k) A}) := by
  classical
  let S := Slot n l k
  let e : Column n m l k ≃ S := Fintype.equivOfCardEq (by
    simp only [Column, S, Slot, SlotKind, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h := items_le_slots hx
    omega)
  let M : Matrix S S ℝ := fun a b => slotTable l k x a (e.symm b)
  obtain ⟨hn, hr, hc, hproj⟩ := slotTable_bistochastic x hx
  have hm : M ∈ doublyStochastic ℝ S := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun a b => hn a (e.symm b), fun a => ?_, fun b => hc (e.symm b)⟩
    change (∑ b, slotTable l k x a (e.symm b)) = 1
    rw [Equiv.sum_comp e.symm, hr]
  obtain ⟨w, hw, hsum, hB⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  let f (σ : Equiv.Perm S) : Slot n l k ≃ Column n m l k := σ.trans e.symm
  let A (σ : Equiv.Perm S) : Allocation n m := fun g => ((f σ).symm (.inl g)).1
  have hentry (s : S) (c : Column n m l k) :
      (∑ σ, w σ * (if f σ s = c then (1 : ℝ) else 0)) = slotTable l k x s c := by
    have h := congrArg (fun Z : Matrix S S ℝ => Z s (e c)) hB
    have hperm (σ : Equiv.Perm S) : σ.permMatrix ℝ s (e c) =
        (if f σ s = c then 1 else 0) := by
      have hiff : e c = σ s ↔ e.symm (σ s) = c := by
        constructor
        · intro he
          rw [← he, e.symm_apply_apply]
        · intro he
          rw [← he, e.apply_symm_apply]
      have heq : σ s = e c ↔ e.symm (σ s) = c := eq_comm.trans hiff
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_some, f, Equiv.trans_apply, heq]
      split_ifs <;> simp_all
    simpa only [M, e.symm_apply_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hperm] using h
  have hA (σ : Equiv.Perm S) (hσ : w σ ≠ 0) :
      IntegralFeasible (l : ℤ) ((l : ℤ) + k) (A σ) := by
    apply perm_feasible (f σ)
    intro i u d he
    let s : S := (i,.inl u)
    let c : Column n m l k := .inr d
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun τ => w τ * (if f τ s = c then (1 : ℝ) else 0))
      (fun τ _ => mul_nonneg (hw τ) (by split <;> norm_num)) (Finset.mem_univ σ)
    rw [hentry] at h
    have hσ' : 0 < w σ := lt_of_le_of_ne (hw σ) (Ne.symm hσ)
    change f σ s = c at he
    simp [he, s, c, slotTable, slotLoad] at h
    exact hσ'.not_ge h
  have hproject : (∑ σ, w σ • integralFractional (A σ)) = x := by
    funext i g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ∑ σ, ∑ u : SlotKind l k, w σ * (if f σ (i,u) = .inl g then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [← Finset.mul_sum, perm_project]
      _ = ∑ u : SlotKind l k, ∑ σ, w σ * (if f σ (i,u) = .inl g then 1 else 0) := Finset.sum_comm
      _ = ∑ u : SlotKind l k, slotTable l k x (i,u) (.inl g) := by simp_rw [hentry]
      _ = x i g := hproj i g
  rw [← hproject]
  rw [← finsum_eq_sum_of_fintype]
  apply (convex_convexHull ℝ _).finsum_mem hw (by rwa [finsum_eq_sum_of_fintype])
  intro σ hσ
  exact subset_convexHull ℝ _ ⟨A σ, hA σ hσ, rfl⟩

theorem integralHull (n m : ℕ) (lo hi : ℤ) :
    {x : Fin n → Fin m → ℝ | FractionalFeasible lo hi x} =
      convexHull ℝ (integralFractional '' {A : Allocation n m | IntegralFeasible lo hi A}) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    cases n with
    | zero =>
      cases m with
      | zero =>
        let A : Allocation 0 0 := Fin.elim0
        have hf : IntegralFeasible lo hi A := fun i => Fin.elim0 i
        exact subset_convexHull ℝ _ ⟨A, hf, Subsingleton.elim _ _⟩
      | succ m =>
        have hc := hx.2.1 (0 : Fin (m+1))
        simp at hc
    | succ n =>
      have hnon (i : Fin (n+1)) : 0 ≤ ∑ g, x i g := Finset.sum_nonneg (fun g _ => hx.1 i g)
      have hle : lo ≤ hi := by exact_mod_cast ((hx.2.2 0).1.trans (hx.2.2 0).2)
      have hh : 0 ≤ hi := by exact_mod_cast ((hnon 0).trans (hx.2.2 0).2)
      let l := lo.toNat
      let k := hi.toNat-lo.toNat
      have heq : (l : ℤ) + k = hi := by dsimp [l,k]; omega
      have hreal : (l : ℝ) + k = (hi : ℝ) := by exact_mod_cast heq
      have hl (i : Fin (n+1)) : (l : ℝ) ≤ ∑ g, x i g := by
        by_cases hp : 0 ≤ lo
        · have hz : (l : ℤ) = lo := by dsimp [l]; omega
          have hr : (l : ℝ) = (lo : ℝ) := by exact_mod_cast hz
          exact hr ▸ (hx.2.2 i).1
        · have hz : l = 0 := by dsimp [l]; omega
          simpa [hz] using hnon i
      have hxl : FractionalFeasible (l : ℝ) ((l : ℝ) + k) x :=
        ⟨hx.1, hx.2.1, fun i => ⟨hl i, hreal.symm ▸ (hx.2.2 i).2⟩⟩
      apply convexHull_mono ?_ (mem_integralHull_nat x hxl)
      rintro y ⟨A, hA, rfl⟩
      refine ⟨A, fun i => ?_, rfl⟩
      have h := hA i
      have hll : lo ≤ (l : ℤ) := by dsimp [l]; omega
      exact ⟨hll.trans h.1, h.2.trans_eq heq⟩
  · apply convexHull_min _ (fractionalFeasible_convex n m lo hi)
    rintro x ⟨A, hA, rfl⟩
    exact (integralFractional_feasible_iff lo hi A).mpr hA

/-- The finite support decomposition upgrades an integral welfare maximum
to a maximum against every real fractional competitor in the interval. -/
theorem exists_integral_welfare_max {n m : ℕ} (hn : 0 < n) (lo hi : ℤ)
    (ha : Admissible n m lo hi) (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) :
    ∃ A, IntegralFeasible lo hi A ∧ ∀ x, FractionalFeasible lo hi x →
      Optimization.weightedWelfare v w x ≤ Optimization.weightedWelfare v w (integralFractional A) := by
  classical
  let W := Optimization.weightedWelfare v w
  let T := Finset.univ.filter fun A : Allocation n m => IntegralFeasible lo hi A
  obtain ⟨B, hb⟩ := exists_integralFeasible hn lo hi ha
  have hT : T.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  obtain ⟨A, hA, hmax⟩ := T.exists_max_image (fun a => W (integralFractional a)) hT
  refine ⟨A, (Finset.mem_filter.mp hA).2, fun x hx => ?_⟩
  have hW : IsLinearMap ℝ W := by
    constructor
    · intro x y
      simp [W, Optimization.weightedWelfare, fractionalValue, add_mul, mul_add, Finset.sum_add_distrib]
    · intro c x
      have hc (i) : fractionalValue v (c • x) i = c * fractionalValue v x i := by
        simp [fractionalValue, Finset.mul_sum, mul_assoc]
      change (∑ i, w i * fractionalValue v (c • x) i) = c * ∑ i, w i * fractionalValue v x i
      simp_rw [hc]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hconv : Convex ℝ (W ⁻¹' Set.Iic (W (integralFractional A))) :=
    (convex_Iic _).is_linear_preimage hW
  have hx' : x ∈ convexHull ℝ (integralFractional '' {a : Allocation n m | IntegralFeasible lo hi a}) :=
    integralHull n m lo hi ▸ hx
  apply convexHull_min ?_ hconv hx'
  rintro z ⟨a,ha,rfl⟩
  exact hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)

end FairDivision.FE.MixedManna.Interval
