import OAI.Optimization.LinearProgramming.PriceGame.MarketAugmentSolver
import Mathlib.Tactic

/-! A maximum-weight allowed permutation via a unit signed expert market. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedMatchingSolver

open OAI.Optimization.LinearProgramming.PriceGame.Market

variable {k : ℕ}

def bonus (k R : ℕ) : ℤ := 2*(k : ℤ)*R+1

def market (allowed : Fin k → Fin k → Bool) (weight : Fin k → Fin k → ℤ) (R : ℕ) :
    Augment.Input (k+k) k where
  positive e := (finSumFinEquiv.symm e : Fin k ⊕ Fin k).elim (fun _ => true) (fun _ => false)
  available e j := (finSumFinEquiv.symm e : Fin k ⊕ Fin k).elim (fun i => allowed i j) (fun i => decide (i=j))
  intercept e j := (finSumFinEquiv.symm e : Fin k ⊕ Fin k).elim (fun i => (bonus k R + weight i j : ℤ)) (fun _ => 0)

def choice (allowed : Fin k → Fin k → Bool) (weight : Fin k → Fin k → ℤ) (R : ℕ) (i : Fin k) : Fin k :=
  let f := ((market allowed weight R).solve (fun _ => 1)).flow
  ((List.finRange k).find? (fun j => decide (0 < f (finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin k)) (some j)))).getD i

private abbrev Left (i : Fin k) : Fin (k+k) := finSumFinEquiv (.inl i : Fin k ⊕ Fin k)
private abbrev Right (j : Fin k) : Fin (k+k) := finSumFinEquiv (.inr j : Fin k ⊕ Fin k)

private theorem split_sum {α : Type} [AddCommMonoid α] (f : Fin (k+k) → α) :
    ∑ e, f e = (∑ i : Fin k, f (Left i)) + ∑ j : Fin k, f (Right j) := by
  rw [← (finSumFinEquiv : Fin k ⊕ Fin k ≃ _).sum_comp f, Fintype.sum_sum_type]

private theorem unit_row {α : Type} [Fintype α] [DecidableEq α] (a : α → ℕ) (hs : ∑ z, a z = 1) :
    ∃ z, ∀ t, a t = if t = z then 1 else 0 := by
  classical
  have nz : ∃ z, a z ≠ 0 := by
    by_contra! h
    simp [h] at hs
  obtain ⟨z,hz⟩ := nz
  have erase := Finset.sum_erase_add (Finset.univ : Finset α) a (Finset.mem_univ z)
  rw [hs] at erase
  refine ⟨z, fun t => ?_⟩
  by_cases ht : t = z
  · subst t; simp; omega
  · rw [if_neg ht]
    have term := Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ht,Finset.mem_univ t⟩)
    omega

private def route (a b : Fin k → Option (Fin k)) (e : Fin (k+k)) : Option (Fin k) :=
  (finSumFinEquiv.symm e : Fin k ⊕ Fin k).elim a b

private def flow (a b : Fin k → Option (Fin k)) (e : Fin (k+k)) (o : Option (Fin k)) : ℕ :=
  if o = route a b e then 1 else 0

private theorem route_left (a b : Fin k → Option (Fin k)) (i : Fin k) :
    route a b (Left i) = a i := by simp [route, Left]
private theorem route_right (a b : Fin k → Option (Fin k)) (i : Fin k) :
    route a b (Right i) = b i := by simp only [route, Right, Equiv.symm_apply_apply, Sum.elim_inr]

private def gain (w : Fin k → Fin k → ℤ) (a : Fin k → Option (Fin k)) : ℤ :=
  ∑ i, (a i).elim 0 (w i)

private def served (a : Fin k → Option (Fin k)) : ℕ := (Finset.univ.filter fun i => a i ≠ none).card

private theorem gain_bounds (w : Fin k → Fin k → ℤ) (a : Fin k → Option (Fin k)) (R : ℕ)
    (bound : ∀ i j, |w i j| ≤ R) : -((k*R : ℕ) : ℤ) ≤ gain w a ∧ gain w a ≤ ((k*R : ℕ) : ℤ) := by
  have each (i : Fin k) : -(R : ℤ) ≤ (a i).elim 0 (w i) ∧ (a i).elim 0 (w i) ≤ R := by
    cases h : a i with
    | none => simp
    | some j => exact abs_le.mp (bound i j)
  constructor
  · simpa [gain] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (each i).1)
  · simpa [gain] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (each i).2)

private theorem value_route (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ)
    (a b : Fin k → Option (Fin k)) :
    Optimum.value (market av w R).intercept (flow a b) =
      ((bonus k R * served a + gain w a : ℤ) : ℚ) := by
  classical
  unfold Optimum.value
  rw [split_sum]
  have row (e : Fin (k+k)) : (∑ o, Optimum.arcWeight (market av w R).intercept e o * (flow a b e o : ℚ)) =
      Optimum.arcWeight (market av w R).intercept e (route a b e) := by
    simp [flow, mul_ite]
  simp_rw [row, route_left, route_right]
  have l (i : Fin k) : Optimum.arcWeight (market av w R).intercept (Left i) (a i) =
      (((if a i ≠ none then bonus k R else 0) + (a i).elim 0 (w i) : ℤ) : ℚ) := by
    cases h : a i <;> simp [Optimum.arcWeight, market,Left]
  have r (j : Fin k) : Optimum.arcWeight (market av w R).intercept (Right j) (b j) = 0 := by
    cases h : b j <;> simp only [Optimum.arcWeight, market, Right, Equiv.symm_apply_apply, Sum.elim_inr]
  simp_rw [l,r]
  simp [gain,served,Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => a i ≠ none), (bonus k R : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _; split <;> simp_all
    _ = _ := by simp [mul_comm]

private theorem flow_rep (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ)
    (f : Fin (k+k) → Option (Fin k) → ℕ)
    (feas : Optimum.Feasible (market av w R).positive (fun _ => 1) (market av w R).accepts f) :
    ∃ a b : Fin k → Option (Fin k), f = flow a b := by
  choose z hz using fun e => unit_row (f e) (feas.row e)
  refine ⟨fun i => z (Left i), fun j => z (Right j), ?_⟩
  funext e t
  obtain ⟨e,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin k ≃ _).surjective e
  cases e with
  | inl i => simpa only [flow, route_left] using hz (Left i) t
  | inr j => simpa only [flow, route_right] using hz (Right j) t

private def hits (a : Fin k → Option (Fin k)) (j : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun i => a i = some j

private theorem column (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ)
    (a b : Fin k → Option (Fin k)) (j : Fin k) :
    (∑ e, Optimum.sign (market av w R).positive e * (flow a b e (some j) : ℚ)) =
      ((hits a j).card : ℚ) - (hits b j).card := by
  rw [split_sum]
  simp only [Optimum.sign, market, flow, route_left, route_right, Left, Right, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, one_mul, neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1 <;> simp [hits, eq_comm]

private theorem perfect_flow (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ)
    (p : Equiv.Perm (Fin k)) (allow : ∀ i, av i (p i) = true) :
    Optimum.Feasible (market av w R).positive (fun _ => 1) (market av w R).accepts
      (flow (fun i => some (p i)) (fun j => some j)) := by
  constructor
  · intro e; simp [flow]
  · intro e j barred
    obtain ⟨e,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin k ≃ _).surjective e
    cases e with
    | inl i =>
      change ¬(market av w R).available (Left i) j = true at barred
      simp only [market, Left, Equiv.symm_apply_apply, Sum.elim_inl] at barred
      have ne : j ≠ p i := fun e => barred (e ▸ allow i)
      simp only [flow, route_left, Option.some.injEq, ite_eq_right ne]
    | inr i =>
      change ¬(market av w R).available (Right i) j = true at barred
      simp only [market, Right, Equiv.symm_apply_apply, Sum.elim_inr, decide_eq_true_eq] at barred
      simp only [flow, route_right, Option.some.injEq, ite_eq_right (Ne.symm (show i ≠ j from barred))]
  · intro j
    rw [column]
    have hj : hits (fun i => some (p i)) j = {p.symm j} := by
      ext i; simp [hits, p.apply_eq_iff_eq_symm_apply]
    have hid : hits (fun i : Fin k => some i) j = {j} := by ext i; simp [hits]
    rw [hj,hid]
    simp

private theorem chosen_allowed (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ)
    (a b : Fin k → Option (Fin k))
    (feas : Optimum.Feasible (market av w R).positive (fun _ => 1) (market av w R).accepts (flow a b)) :
    (∀ i j, a i = some j → av i j = true) ∧ (∀ i j, b i = some j → i = j) := by
  constructor
  · intro i j edge
    by_contra ne
    have zero := feas.unavailable (Left i) j (by
      simpa only [Augment.Input.accepts, market, Left, Equiv.symm_apply_apply, Sum.elim_inl] using ne)
    simp only [flow, route_left, edge, ite_true] at zero
    omega
  · intro i j edge
    by_contra ne
    have zero := feas.unavailable (Right i) j (by
      simpa only [Augment.Input.accepts, market, Right, Equiv.symm_apply_apply, Sum.elim_inr, decide_eq_true_eq] using ne)
    simp only [flow, route_right, edge, ite_true] at zero
    omega

private theorem at_most_one (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ)
    (a b : Fin k → Option (Fin k))
    (feas : Optimum.Feasible (market av w R).positive (fun _ => 1) (market av w R).accepts (flow a b))
    (j : Fin k) : (hits a j).card ≤ 1 := by
  have balance := feas.good j
  rw [column] at balance
  have eq : (hits a j).card = (hits b j).card := by exact_mod_cast (sub_eq_zero.mp balance)
  rw [eq]
  have subset : hits b j ⊆ {j} := by
    intro i hi; simpa only [Finset.mem_singleton] using (chosen_allowed av w R a b feas).2 i j (Finset.mem_filter.mp hi).2
  simpa using Finset.card_le_card subset

private theorem served_full (p : Equiv.Perm (Fin k)) : served (fun i => some (p i)) = k := by simp [served]

private theorem all_served (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ)
    (bound : ∀ i j, |w i j| ≤ R) (a b : Fin k → Option (Fin k))
    (p : Equiv.Perm (Fin k)) (allow : ∀ i, av i (p i) = true)
    (actual : ((market av w R).solve (fun _ => 1)).flow = flow a b) : served a = k := by
  let full : Fin k → Option (Fin k) := fun i => some (p i)
  have optimal := (market av w R).solve_optimal (fun _ => 1) _ (perfect_flow av w R p allow)
  rw [actual,value_route,value_route,served_full] at optimal
  have score : bonus k R * k + gain w full ≤ bonus k R * served a + gain w a := by exact_mod_cast optimal
  have lower := (gain_bounds w full R bound).1
  have upper := (gain_bounds w a R bound).2
  have small : served a ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  by_contra ne
  have missing : (served a : ℤ)+1 ≤ k := by omega
  have positive : 0 ≤ bonus k R := by unfold bonus; positivity
  have gap := mul_le_mul_of_nonneg_left missing positive
  dsimp only [bonus] at gap score
  push_cast at lower upper
  nlinarith only [gap,score,lower,upper]

private theorem selected_eq (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ)
    (a b : Fin k → Option (Fin k)) (actual : ((market av w R).solve (fun _ => 1)).flow = flow a b)
    (full : served a = k) (i : Fin k) : a i = some (choice av w R i) := by
  have all : (Finset.univ.filter fun x => a x ≠ none) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [served] using full)
  have mem : i ∈ (Finset.univ.filter fun x => a x ≠ none) := by rw [all]; simp
  have h : a i ≠ none := (Finset.mem_filter.mp mem).2
  cases eq : a i with
  | none => contradiction
  | some j =>
    unfold choice
    rw [actual]
    have scan : (List.finRange k).find? (fun t => decide (0 < flow a b (Left i) (some t))) = some j := by
      cases hs : (List.finRange k).find? (fun t => decide (0 < flow a b (Left i) (some t))) with
      | none =>
        have absent := List.find?_eq_none.mp hs j (by simp)
        have yes : flow a b (Left i) (some j) = 1 := by simp only [flow, route_left, eq, ite_true]
        simp only [yes, Nat.zero_lt_one, decide_true, Bool.true_eq] at absent
        contradiction
      | some t =>
        have tested := List.find?_some hs
        by_cases same : t = j
        · subst t; rfl
        · have no : flow a b (Left i) (some t) = 0 := by
            simp only [flow, route_left, eq, Option.some.injEq, ite_eq_right same]
          change decide (0 < flow a b (Left i) (some t)) = true at tested
          rw [no] at tested
          contradiction
    simp only [scan, Option.getD_some]

/-- The concrete finite scan of the computed optimum returns an allowed optimal bijection, including the empty table. -/
theorem choice_optimal (allowed : Fin k → Fin k → Bool) (weight : Fin k → Fin k → ℤ) (R : ℕ)
    (bound : ∀ i j, |weight i j| ≤ R)
    (existsPerm : ∃ p : Equiv.Perm (Fin k), ∀ i, allowed i (p i) = true) :
    Function.Bijective (choice allowed weight R) ∧
    (∀ i, allowed i (choice allowed weight R i) = true) ∧
    ∀ p : Equiv.Perm (Fin k), (∀ i, allowed i (p i) = true) →
      (∑ i, weight i (p i)) ≤ ∑ i, weight i (choice allowed weight R i) := by
  let I := market allowed weight R
  let qty := fun _ : Fin (k+k) => 1
  let f := (I.solve qty).flow
  have feas := (I.solve_spec qty).feasible
  obtain ⟨a,b,he⟩ := flow_rep allowed weight R f feas
  have realFeas : Optimum.Feasible I.positive qty I.accepts (flow a b) := by rw [← he]; exact feas
  obtain ⟨p,allow⟩ := existsPerm
  have full := all_served allowed weight R bound a b p allow he
  let c := choice allowed weight R
  have selected (i : Fin k) : a i = some (c i) := selected_eq allowed weight R a b he full i
  have inj : Function.Injective c := by
    intro i j same
    apply Finset.card_le_one.mp (at_most_one allowed weight R a b realFeas (c j))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (selected i).trans (congrArg some same)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, selected j⟩
  refine ⟨(Fintype.bijective_iff_injective_and_card c).2 ⟨inj,rfl⟩, ?_, ?_⟩
  · intro i; exact (chosen_allowed allowed weight R a b realFeas).1 i _ (selected i)
  · intro q ok
    have optimal := I.solve_optimal qty _ (perfect_flow allowed weight R q ok)
    change Optimum.value (market allowed weight R).intercept _ ≤ Optimum.value (market allowed weight R).intercept f at optimal
    rw [he, value_route, value_route, served_full, full] at optimal
    have z : bonus k R*k + gain weight (fun i => some (q i)) ≤ bonus k R*k + gain weight a := by exact_mod_cast optimal
    have win := le_of_add_le_add_left z
    simpa only [gain,selected,Option.elim_some] using win

end FairDivision.FE.MixedManna.Interval.BivaluedMatchingSolver

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedMatchingSolver.choice_optimal
