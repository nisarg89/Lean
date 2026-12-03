import ArithmeticPrograms.Arithmetic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic

/- The monadic merge and its comparison bound follow CSLib's merge sort analysis.
CSLib's monadic merge is copyright (c) 2024 Lean FRO, LLC, with authors Kim Morrison
and Eric Wieser. Its comparison-count proof is copyright (c) 2025 Sorrachai
Yingchareonthawornhcai. Both sources are licensed under Apache 2.0.
See lean/third_party/cslib-merge-sort for the license and source links. -/

/-! A comparison-counted merge sort and binary search with early termination on
equality. A completed search reports the greatest threshold strictly below the
target, or `none` when there is none. Duplicates are allowed. -/

set_option autoImplicit false

namespace EF1FPO.FixedAgents

open ArithmeticPrograms

def logAllowance (m : ℕ) : ℕ := 1 + Nat.log2 (m + 1)

theorem logAllowance_pos (m : ℕ) : 0 < logAllowance m := by
  simp [logAllowance]

theorem clog_le_logAllowance (m : ℕ) : Nat.clog 2 (m + 1) ≤ logAllowance m := by
  apply Nat.clog_le_of_le_pow
  simpa [logAllowance, Nat.log2_eq_log_two, Nat.succ_eq_add_one, Nat.add_comm] using
    (Nat.lt_pow_succ_log_self (b := 2) (by decide) (m + 1)).le

namespace ThresholdSearch

variable {R X α : Type} {M : Type → Type} [Monad M]

def merge (le : α → α → M Bool) (xs ys : List α) : M (List α) := do
  match xs, ys with
  | [], _ => return ys
  | _, [] => return xs
  | x :: xt, y :: yt =>
      if ← le x y then
        return x :: (← merge le xt (y :: yt))
      else
        return y :: (← merge le (x :: xt) yt)
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf

private def sortFuel (le : α → α → M Bool) : ℕ → List α → M (List α)
  | 0, xs => pure xs
  | fuel + 1, xs => do
      let middle := xs.length / 2
      let left ← sortFuel le fuel (xs.take middle)
      let right ← sortFuel le fuel (xs.drop middle)
      merge le left right

def sort (le : α → α → M Bool) (xs : List α) : M (List α) :=
  sortFuel le (Nat.clog 2 xs.length) xs

private theorem merge_value (xs ys : List ℚ) :
    (merge Arithmetic.counted.le xs ys).value = xs.merge ys := by
  cases xs with
  | nil => simp [merge]
  | cons x xt =>
      cases ys with
      | nil => simp [merge]
      | cons y yt =>
          rw [merge, List.merge]
          simp only [Counted.value_bind, Arithmetic.counted]
          split
          · have ih := merge_value xt (y :: yt)
            simpa only [Arithmetic.counted, Counted.value_map, Counted.value_bind, Counted.value_pure,
              List.cons.injEq, true_and] using ih
          · have ih := merge_value (x :: xt) yt
            simpa only [Arithmetic.counted, Counted.value_map, Counted.value_bind, Counted.value_pure,
              List.cons.injEq, true_and] using ih
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf

private theorem merge_cost (xs ys : List ℚ) :
    (merge Arithmetic.counted.le xs ys).cost ≤ xs.length + ys.length := by
  cases xs with
  | nil => simp [merge]
  | cons x xt =>
      cases ys with
      | nil => simp [merge]
      | cons y yt =>
          rw [merge]
          simp only [Counted.cost_bind, Arithmetic.counted, List.length_cons]
          split
          · have h := merge_cost xt (y :: yt)
            simp only [Arithmetic.counted, Counted.cost_map, Counted.cost_bind, Counted.cost_pure,
              Nat.add_zero, List.length_cons] at *
            omega
          · have h := merge_cost (x :: xt) yt
            simp only [Arithmetic.counted, Counted.cost_map, Counted.cost_bind, Counted.cost_pure,
              Nat.add_zero, List.length_cons] at *
            omega
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf

private theorem half_lengths_le (xs : List α) (fuel : ℕ) (h : xs.length ≤ 2 ^ (fuel + 1)) :
    (xs.take (xs.length / 2)).length ≤ 2 ^ fuel ∧
      (xs.drop (xs.length / 2)).length ≤ 2 ^ fuel := by
  rw [Nat.pow_succ] at h
  simp only [List.length_take, List.length_drop]
  omega

private theorem sortFuel_correct (fuel : ℕ) (xs : List ℚ) (h : xs.length ≤ 2 ^ fuel) :
    let ys := (sortFuel Arithmetic.counted.le fuel xs).value
    ys.Pairwise (· ≤ ·) ∧ ys.Perm xs := by
  induction fuel generalizing xs with
  | zero =>
      refine ⟨?_, List.Perm.refl _⟩
      cases xs with
      | nil => simp [sortFuel]
      | cons x xt =>
          obtain rfl : xt = [] := List.length_eq_zero_iff.mp (by simpa using h)
          simp [sortFuel]
  | succ fuel ih =>
      have hs := half_lengths_le xs fuel h
      obtain ⟨hlp, hl⟩ := ih _ hs.1
      obtain ⟨hrp, hr⟩ := ih _ hs.2
      simp only [sortFuel, Counted.value_bind, merge_value]
      exact ⟨hlp.merge hrp, (List.merge_perm_append _).trans
        ((hl.append hr).trans (List.take_append_drop _ _ ▸ List.Perm.refl _))⟩

theorem sort_correct (xs : List ℚ) :
    let ys := (sort Arithmetic.counted.le xs).value
    ys.Pairwise (· ≤ ·) ∧ ys.Perm xs := by
  exact sortFuel_correct _ xs (Nat.le_pow_clog (by decide) _)

private theorem sortFuel_cost (fuel : ℕ) (xs : List ℚ) (h : xs.length ≤ 2 ^ fuel) :
    (sortFuel Arithmetic.counted.le fuel xs).cost ≤ xs.length * fuel := by
  induction fuel generalizing xs with
  | zero => simp [sortFuel]
  | succ fuel ih =>
      have hs := half_lengths_le xs fuel h
      have hl := ih _ hs.1
      have hr := ih _ hs.2
      have hlLen := (sortFuel_correct _ _ hs.1).2.length_eq
      have hrLen := (sortFuel_correct _ _ hs.2).2.length_eq
      simp only [sortFuel, Counted.cost_bind]
      apply (Nat.add_le_add hl (Nat.add_le_add hr (merge_cost _ _))).trans
      rw [hlLen, hrLen, ← Nat.add_assoc, ← Nat.add_mul]
      have hlen : (xs.take (xs.length / 2)).length + (xs.drop (xs.length / 2)).length = xs.length := by
        rw [← List.length_append, List.take_append_drop]
      rw [hlen, Nat.mul_succ]

theorem sort_cost (xs : List ℚ) :
    (sort Arithmetic.counted.le xs).cost ≤ xs.length * Nat.clog 2 xs.length := by
  exact sortFuel_cost _ xs (Nat.le_pow_clog (by decide) _)

private theorem listMatches_of_extends {s t : Script.Memory} (h : s.Extends t)
    {xs : List Register} {ys : List ℚ} (hm : List.Forall₂ s.HasValue xs ys) :
    List.Forall₂ t.HasValue xs ys :=
  List.Forall₂.imp (fun _ _ hxy => hxy.of_extends h) hm

private theorem merge_refines (s : Script.Memory) (xs us : List Register) (ys vs : List ℚ)
    (h : List.Forall₂ s.HasValue xs ys) (hc : List.Forall₂ s.HasValue us vs) :
    Script.Refines (fun t => List.Forall₂ t.HasValue) s
      (merge Script.operations.le xs us) (merge Arithmetic.counted.le ys vs) := by
  cases h with
  | nil =>
      simpa only [merge] using Script.Refines.pure hc
  | @cons x y xt yt hxy ht =>
      cases hc with
      | nil =>
          simpa only [merge] using Script.Refines.pure (List.Forall₂.cons hxy ht)
      | @cons u v ut vt huv hw =>
          rw [merge, merge]
          refine (Script.compare_refines .le hxy huv).bind ?_
          intro t a b he hab
          subst b
          cases a with
          | false =>
              refine (merge_refines t (x :: xt) ut (y :: yt) vt
                (listMatches_of_extends he (.cons hxy ht)) (listMatches_of_extends he hw)).bind ?_
              intro w r q ht hrq
              exact Script.Refines.pure (.cons (huv.of_extends (he.trans ht)) hrq)
          | true =>
              refine (merge_refines t xt (u :: ut) yt (v :: vt)
                (listMatches_of_extends he ht) (listMatches_of_extends he (.cons huv hw))).bind ?_
              intro w r q ht hrq
              exact Script.Refines.pure (.cons (hxy.of_extends (he.trans ht)) hrq)
termination_by xs.length + us.length
decreasing_by all_goals simp_wf

private theorem sortFuel_refines (fuel : ℕ) (s : Script.Memory) (xs : List Register) (ys : List ℚ)
    (h : List.Forall₂ s.HasValue xs ys) :
    Script.Refines (fun t => List.Forall₂ t.HasValue) s
      (sortFuel Script.operations.le fuel xs) (sortFuel Arithmetic.counted.le fuel ys) := by
  induction fuel generalizing s xs ys with
  | zero => exact Script.Refines.pure h
  | succ fuel ih =>
      simp only [sortFuel, ← h.length_eq]
      refine (ih s _ _ (List.forall₂_take _ h)).bind ?_
      intro t l₁ l₂ ht hl
      refine (ih t _ _ (List.forall₂_drop _ (listMatches_of_extends ht h))).bind ?_
      intro u r₁ r₂ hu hr
      exact merge_refines u l₁ r₁ l₂ r₂ (listMatches_of_extends hu hl) hr

theorem sort_refines (s : Script.Memory) (xs : List Register) (ys : List ℚ)
    (h : List.Forall₂ s.HasValue xs ys) :
    Script.Refines (fun t => List.Forall₂ t.HasValue) s
      (sort Script.operations.le xs) (sort Arithmetic.counted.le ys) := by
  simpa only [sort, ← h.length_eq] using sortFuel_refines (Nat.clog 2 xs.length) s xs ys h

private def locateFuel (query : R → M (Sum X Bool)) :
    ℕ → List R → Option R → M (Sum X (Option R))
  | 0, _, lo => pure (.inr lo)
  | fuel + 1, xs, lo => do
      let middle := xs.length / 2
      match xs.drop middle with
      | [] => return .inr lo
      | pivot :: right =>
          match ← query pivot with
          | .inl out => return .inl out
          | .inr true => locateFuel query fuel right (some pivot)
          | .inr false => locateFuel query fuel (xs.take middle) lo

/-- `true` means the midpoint lies below the target. An early output is a full solution. -/
def locate (query : R → M (Sum X Bool)) (xs : List R) (lo : Option R := none) :
    M (Sum X (Option R)) :=
  locateFuel query (Nat.clog 2 (xs.length + 1)) xs lo

private def Located {X : Type} (valid : X → Prop) (target : ℝ) (xs : List ℚ) (lo : Option ℚ) :
    Sum X (Option ℚ) → Prop
  | .inl out => valid out
  | .inr cut =>
      (∀ p ∈ cut, (p : ℝ) < target ∧ (p ∈ xs ∨ p ∈ lo)) ∧
      (∀ x ∈ xs, (x : ℝ) ≠ target ∧ ((x : ℝ) < target ↔ ∃ p ∈ cut, x ≤ p)) ∧
      (∀ x ∈ lo, ∃ p ∈ cut, x ≤ p)

private theorem locateFuel_correct {X : Type} (query : ℚ → Counted (Sum X Bool))
    (valid : X → Prop) (target : ℝ) (fuel : ℕ) (xs : List ℚ) (lo : Option ℚ)
    (capacity : xs.length + 1 ≤ 2 ^ fuel) (sorted : xs.Pairwise (· ≤ ·))
    (ordered : ∀ p ∈ lo, ∀ x ∈ xs, p ≤ x) (below : ∀ p ∈ lo, (p : ℝ) < target)
    (query_spec : ∀ x ∈ xs, match (query x).value with
      | .inl out => valid out
      | .inr b => (x : ℝ) ≠ target ∧ (b = true ↔ (x : ℝ) < target)) :
    Located valid target xs lo (locateFuel query fuel xs lo).value := by
  induction fuel generalizing xs lo with
  | zero =>
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by simpa using capacity)
      exact ⟨fun p hp => ⟨below p hp, Or.inr hp⟩, by simp, fun x hx => ⟨x, hx, le_rfl⟩⟩
  | succ fuel ih =>
      generalize hl : xs.take (xs.length / 2) = left
      have hleft : left.length = xs.length / 2 := by
        simp [← hl, Nat.div_le_self]
      have hparts := List.take_append_drop (xs.length / 2) xs
      rw [hl] at hparts
      cases hd : xs.drop (xs.length / 2) with
      | nil =>
          rw [hd] at hparts
          have hlen := congrArg List.length hparts
          simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen
          have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
          rw [hnil]
          exact ⟨fun p hp => ⟨below p hp, Or.inr hp⟩, by simp, fun x hx => ⟨x, hx, le_rfl⟩⟩
      | cons q right =>
          rw [hd] at hparts
          have hlx : ∀ x ∈ left, x ∈ xs := fun x hx => hparts ▸ List.mem_append_left _ hx
          have hrx : ∀ x ∈ q :: right, x ∈ xs := fun x hx => hparts ▸ List.mem_append_right _ hx
          have hq : q ∈ xs := hrx _ (by simp)
          have hlen : left.length + (right.length + 1) = xs.length := by
            simpa only [List.length_append, List.length_cons] using congrArg List.length hparts
          have leftcap : left.length + 1 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at capacity; omega
          have rightcap : right.length + 1 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at capacity; omega
          have hs : (left ++ q :: right).Pairwise (· ≤ ·) := hparts ▸ sorted
          rw [List.pairwise_append, List.pairwise_cons] at hs
          have hlq : ∀ x ∈ left, x ≤ q := fun x hx => hs.2.2 _ hx _ (by simp)
          have hqr : ∀ x ∈ right, q ≤ x := hs.2.1.1
          have hpairL := hs.1
          have hpairR := hs.2.1.2
          have spec := query_spec q hq
          simp only [locateFuel, hd, Counted.value_bind]
          cases hquery : (query q).value with
          | inl out => simpa [hquery, Located] using spec
          | inr b =>
              simp only [hquery] at spec
              cases b with
              | false =>
                  have hqgt : target < (q : ℝ) := by
                    have hn : ¬ (q : ℝ) < target := fun hh => Bool.noConfusion (spec.2.mpr hh)
                    exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm spec.1)
                  have hh := ih left lo leftcap hpairL (fun p hp x hx => ordered p hp x (hlx x hx))
                    below (fun x hx => query_spec x (hlx x hx))
                  rw [hl]
                  cases hrec : (locateFuel query fuel left lo).value with
                  | inl out => simpa [Located, hrec] using hh
                  | inr cut =>
                      simp only [hrec, Located] at hh ⊢
                      refine ⟨fun p hp => ⟨(hh.1 p hp).1, (hh.1 p hp).2.imp (hlx p) id⟩, ?_, hh.2.2⟩
                      intro x hx
                      rw [← hparts, List.mem_append] at hx
                      rcases hx with hx | hx
                      · exact hh.2.1 x hx
                      · have hqx : q ≤ x := by
                          rcases List.mem_cons.mp hx with rfl | hxr
                          · exact le_rfl
                          · exact hqr x hxr
                        have hgt : target < (x : ℝ) := hqgt.trans_le (Rat.cast_le.mpr hqx)
                        have hn : ¬ ∃ p ∈ cut, x ≤ p := by
                          rintro ⟨p, hp, hxp⟩
                          have hxp' : (x : ℝ) ≤ p := Rat.cast_le.mpr hxp
                          exact (not_lt_of_ge hxp') ((hh.1 p hp).1.trans hgt)
                        exact ⟨ne_of_gt hgt, iff_of_false (not_lt_of_ge hgt.le) hn⟩
              | true =>
                  have hqlt := spec.2.mp rfl
                  have hh := ih right (some q) rightcap hpairR
                    (fun p hp x hx => by
                      have he : q = p := by simpa using hp
                      exact he ▸ hqr x hx)
                    (fun p hp => by
                      have he : q = p := by simpa using hp
                      exact he ▸ hqlt)
                    (fun x hx => query_spec x (hrx x (by simp [hx])))
                  cases hrec : (locateFuel query fuel right (some q)).value with
                  | inl out => simpa [Located, hrec] using hh
                  | inr cut =>
                      simp only [hrec, Located] at hh ⊢
                      obtain ⟨p₀, hp₀, hp₀q⟩ := hh.2.2 q (by simp)
                      refine ⟨?_, ?_, fun x hx => ⟨p₀, hp₀, (ordered x hx q hq).trans hp₀q⟩⟩
                      · intro p hp
                        refine ⟨(hh.1 p hp).1, Or.inl ?_⟩
                        rcases (hh.1 p hp).2 with hpr | hpq
                        · exact hrx p (by simp [hpr])
                        · have he : q = p := by simpa using hpq
                          exact he ▸ hq
                      · intro x hx
                        rw [← hparts, List.mem_append, List.mem_cons] at hx
                        rcases hx with hxl | rfl | hxr
                        · have hxq := hlq x hxl
                          have hlt : (x : ℝ) < target := (Rat.cast_le.mpr hxq).trans_lt hqlt
                          exact ⟨ne_of_lt hlt, iff_of_true hlt ⟨p₀, hp₀, hxq.trans hp₀q⟩⟩
                        · exact ⟨spec.1, iff_of_true hqlt ⟨p₀, hp₀, hp₀q⟩⟩
                        · exact hh.2.1 x hxr

theorem locate_correct {X : Type} (query : ℚ → Counted (Sum X Bool))
    (valid : X → Prop) (target : ℝ) (xs : List ℚ) (lo : Option ℚ)
    (sorted : xs.Pairwise (· ≤ ·))
    (ordered : ∀ p ∈ lo, ∀ x ∈ xs, p ≤ x) (below : ∀ p ∈ lo, (p : ℝ) < target)
    (query_spec : ∀ x ∈ xs, match (query x).value with
      | .inl out => valid out
      | .inr b => (x : ℝ) ≠ target ∧ (b = true ↔ (x : ℝ) < target)) :
    match (locate query xs lo).value with
    | .inl out => valid out
    | .inr cut =>
        (∀ p ∈ cut, (p : ℝ) < target ∧ (p ∈ xs ∨ p ∈ lo)) ∧
        (∀ x ∈ xs, (x : ℝ) ≠ target ∧
          ((x : ℝ) < target ↔ ∃ p ∈ cut, x ≤ p)) := by
  have h := locateFuel_correct query valid target _ xs lo (Nat.le_pow_clog (by decide) _) sorted
    ordered below query_spec
  change Located valid target xs lo (locate query xs lo).value at h
  cases ho : (locate query xs lo).value with
  | inl out => simpa [ho, Located] using h
  | inr cut =>
      have hh : Located valid target xs lo (.inr cut) := by simpa [ho] using h
      exact ⟨hh.1, hh.2.1⟩

private theorem locateFuel_cost {X : Type} {query : ℚ → Counted (Sum X Bool)} (fuel : ℕ)
    (xs : List ℚ) (lo : Option ℚ) (C : ℕ) (query_cost : ∀ x ∈ xs, (query x).cost ≤ C) :
    (locateFuel query fuel xs lo).cost ≤ fuel * C := by
  induction fuel generalizing xs lo with
  | zero => simp [locateFuel]
  | succ fuel ih =>
      simp only [locateFuel]
      cases hd : xs.drop (xs.length / 2) with
      | nil => simp
      | cons q right =>
          have hq : q ∈ xs := List.mem_of_mem_drop (by rw [hd]; simp)
          have hc := query_cost q hq
          simp only [Counted.cost_bind, Nat.succ_mul]
          cases (query q).value with
          | inl out => simp; omega
          | inr b =>
              cases b with
              | false =>
                  have hh := ih (xs.take (xs.length / 2)) lo
                    (fun x hx => query_cost x (List.mem_of_mem_take hx))
                  exact Nat.add_le_add hc hh |>.trans (by omega)
              | true =>
                  have hh := ih right (some q) (fun x hx =>
                    query_cost x (List.mem_of_mem_drop (i := xs.length / 2) (by simp [hd, hx])))
                  exact Nat.add_le_add hc hh |>.trans (by omega)

theorem locate_cost {X : Type} {query : ℚ → Counted (Sum X Bool)} (xs : List ℚ)
    (lo : Option ℚ) (C : ℕ) (query_cost : ∀ x ∈ xs, (query x).cost ≤ C) :
    (locate query xs lo).cost ≤ Nat.clog 2 (xs.length + 1) * C := by
  exact locateFuel_cost _ xs lo C query_cost

def OptionMatches (s : Script.Memory) : Option Register → Option ℚ → Prop
  | none, none => True
  | some r, some q => s.HasValue r q
  | _, _ => False

def SearchMatches {X Y : Type} (P : Script.Memory → X → Y → Prop)
    (s : Script.Memory) : Sum X (Option Register) → Sum Y (Option ℚ) → Prop
  | .inl r, .inl q => P s r q
  | .inr r, .inr q => OptionMatches s r q
  | _, _ => False

private theorem optionMatches_of_extends {s t : Script.Memory} (h : s.Extends t)
    {r : Option Register} {q : Option ℚ} (hm : OptionMatches s r q) : OptionMatches t r q := by
  cases r <;> cases q <;> try exact hm
  exact Script.Memory.HasValue.of_extends hm h

private theorem locateFuel_refines {X Y : Type} (s : Script.Memory)
    (P : Script.Memory → X → Y → Prop) (qs : Register → Script (Sum X Bool))
    (qt : ℚ → Counted (Sum Y Bool)) (fuel : ℕ) (xs : List Register) (ys : List ℚ)
    (lr : Option Register) (lq : Option ℚ) (hlo : OptionMatches s lr lq)
    (hxs : List.Forall₂ s.HasValue xs ys)
    (h : ∀ t, s.Extends t → ∀ r q, t.HasValue r q →
      Script.Refines (fun u a b => match a, b with
        | .inl x, .inl y => P u x y
        | .inr x, .inr y => x = y
        | _, _ => False) t (qs r) (qt q)) :
    Script.Refines (SearchMatches P) s (locateFuel qs fuel xs lr) (locateFuel qt fuel ys lq) := by
  induction fuel generalizing s xs ys lr lq with
  | zero => exact Script.Refines.pure hlo
  | succ fuel ih =>
      simp only [locateFuel, ← hxs.length_eq]
      have hs := List.forall₂_drop (xs.length / 2) hxs
      generalize hx : xs.drop (xs.length / 2) = xr at hs ⊢
      generalize hy : ys.drop (xs.length / 2) = yr at hs ⊢
      cases hs with
      | nil => exact Script.Refines.pure hlo
      | @cons r q rs ts hp ht =>
          refine (h s (Script.Memory.Extends.refl s) r q hp).bind ?_
          intro u a b hu hab
          cases a with
          | inl a =>
              cases b with
              | inl b => exact Script.Refines.pure hab
              | inr b => exact False.elim hab
          | inr a =>
              cases b with
              | inl b => exact False.elim hab
              | inr b =>
                  have hab' : a = b := hab
                  subst b
                  cases a with
                  | false =>
                      exact ih u _ _ lr lq (optionMatches_of_extends hu hlo)
                        (List.forall₂_take _ (listMatches_of_extends hu hxs))
                        (fun t ht r q hv => h t (hu.trans ht) r q hv)
                  | true =>
                      exact ih u rs ts (some r) (some q) (hp.of_extends hu)
                        (listMatches_of_extends hu ht) (fun t ht r q hv => h t (hu.trans ht) r q hv)

theorem locate_refines {X Y : Type} (s : Script.Memory)
    (P : Script.Memory → X → Y → Prop) (qs : Register → Script (Sum X Bool))
    (qt : ℚ → Counted (Sum Y Bool)) (xs : List Register) (ys : List ℚ)
    (lr : Option Register) (lq : Option ℚ) (hlo : OptionMatches s lr lq)
    (hxs : List.Forall₂ s.HasValue xs ys)
    (h : ∀ t, s.Extends t → ∀ r q, t.HasValue r q →
      Script.Refines (fun u a b => match a, b with
        | .inl x, .inl y => P u x y
        | .inr x, .inr y => x = y
        | _, _ => False) t (qs r) (qt q)) :
    Script.Refines (SearchMatches P) s (locate qs xs lr) (locate qt ys lq) := by
  simpa only [locate, ← hxs.length_eq] using
    locateFuel_refines s P qs qt (Nat.clog 2 (xs.length + 1)) xs ys lr lq hlo hxs h

end ThresholdSearch

end EF1FPO.FixedAgents
