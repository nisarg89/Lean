import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedCounts
import FairDivision.Finite.ProjectedAllocation

/-! A square perfect-assignment model for the signed bivalued problem. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedAssignment

open BivaluedCounts

variable {n m : ℕ}

abbrev Left (n m : ℕ) := Fin m ⊕ ((Fin n × Fin (upperSize n m + 1)) ⊕ Fin (n*upperSize n m-m))
abbrev Right (n m : ℕ) := Fin n × Option (Bool × Fin (upperSize n m))
abbrev Matching (n m : ℕ) := Left n m ≃ Right n m

def Allowed (H : Fin n → Finset (Fin m)) : Left n m → Right n m → Prop
  | .inl g, (i, some (b,_)) => b = decide (g ∈ H i)
  | .inl _, (_, none) => False
  | .inr (.inl (i,_)), (j,_) => i = j
  | .inr (.inr _), (_,s) => s = none

def Valid (H : Fin n → Finset (Fin m)) (p : Matching n m) := ∀ a, Allowed H a (p a)

def owner (p : Matching n m) : Allocation n m := fun g => (p (.inl g)).1

def slotCost (s : Option (Bool × Fin (upperSize n m))) : ℤ :=
  s.elim 0 (fun z => 2*(z.2.val : ℤ)+1)

def cost (p : Matching n m) : ℤ := ∑ g : Fin m, slotCost (n := n) (m := m) (p (.inl g)).2

def primary (H : Fin n → Finset (Fin m)) (t : Fin n → ℤ) (D : ℤ) (A : Allocation n m) : ℤ :=
  ∑ g : Fin m, (t (A g) + if g ∈ H (A g) then D else 0)

def profit (H : Fin n → Finset (Fin m)) (t : Fin n → ℤ) (D : ℤ) (p : Matching n m) : ℤ :=
  ((m*upperSize n m+1 : ℕ) : ℤ) * primary H t D (owner p) - cost p

private theorem room (hn : 0 < n) : m ≤ n*upperSize n m := by
  have h := Nat.mod_add_div m n
  have lt := Nat.mod_lt m hn
  unfold upperSize
  split <;> simp only [Nat.add_zero, Nat.mul_add, Nat.mul_one] <;> omega

private theorem private_row (H : Fin n → Finset (Fin m)) (p : Matching n m) (hp : Valid H p)
    (z : Fin n × Fin (upperSize n m+1)) : (p (.inr (.inl z))).1 = z.1 := by
  have h := hp (.inr (.inl z))
  rcases he : p (.inr (.inl z)) with ⟨i,s⟩
  rw [he] at h
  exact h.symm

private theorem global_selector (H : Fin n → Finset (Fin m)) (p : Matching n m) (hp : Valid H p)
    (z : Fin (n*upperSize n m-m)) : (p (.inr (.inr z))).2 = none := by
  have h := hp (.inr (.inr z))
  rcases he : p (.inr (.inr z)) with ⟨i,s⟩
  rw [he] at h
  exact h

private def globals (p : Matching n m) (i : Fin n) : Finset (Fin (n*upperSize n m-m)) :=
  Finset.univ.filter fun z => (p (.inr (.inr z))).1 = i

private theorem row_count (H : Fin n → Finset (Fin m)) (p : Matching n m) (hp : Valid H p) (i : Fin n) :
    (bundle (owner p) i).card + (upperSize n m+1) + (globals p i).card = 2*upperSize n m+1 := by
  have eq := p.sum_comp (fun s : Right n m => if s.1=i then (1:ℕ) else 0)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, private_row H p hp] at eq
  have rows {α : Type} [Fintype α] : (∑ j : Fin n, ∑ _a : α, if j = i then (1:ℕ) else 0) =
      Fintype.card α := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  rw [rows, rows] at eq
  simp [globals, bundle, owner, add_assoc] at eq ⊢
  convert eq using 4
  ext x
  simp
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private theorem at_most_one_global (H : Fin n → Finset (Fin m)) (p : Matching n m)
    (hp : Valid H p) (i : Fin n) : (globals p i).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have e : p (.inr (.inr a)) = p (.inr (.inr b)) := Prod.ext
    ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    ((global_selector H p hp a).trans (global_selector H p hp b).symm)
  simpa using p.injective e

theorem square (hn : 0 < n) : Fintype.card (Left n m) = n*(2*upperSize n m+1) ∧
    Fintype.card (Right n m) = n*(2*upperSize n m+1) := by
  have sum : m + (n*upperSize n m - m) = n*upperSize n m := by have := room (m := m) hn; omega
  simp only [Left, Right, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool]
  constructor
  · nlinarith only [sum]
  · trivial

theorem balanced_of_valid (hn : 0 < n) (H : Fin n → Finset (Fin m)) (p : Matching n m)
    (hp : Valid H p) : IsBalanced (owner p) := by
  intro i
  have count := row_count H p hp i
  have one := at_most_one_global H p hp i
  have le : (globals p i).card ≤ n*upperSize n m-m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  by_cases divisible : m % n = 0
  · have exactSize : n*upperSize n m = m := by
      have h := Nat.mod_add_div m n
      simp [upperSize, divisible] at h ⊢
      exact h
    left
    have zero : (globals p i).card = 0 := by omega
    rw [zero, Nat.add_zero] at count
    have upper : upperSize n m = m/n := by simp [upperSize, divisible]
    omega
  · have upper : upperSize n m = m/n + 1 := by simp [upperSize, divisible]
    omega

private theorem min_odd_cost {k : ℕ} (S : Finset (Fin k)) :
    (S.card : ℤ)^2 ≤ ∑ r ∈ S, (2*(r.val : ℤ)+1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S upper ih =>
    have ha : a ∉ S := fun h => (lt_irrefl a) (upper a h)
    have bound : S.card ≤ a.val := (Finset.card_le_card (show S ⊆ Finset.Iio a from
      fun x hx => Finset.mem_Iio.mpr (upper x hx))).trans_eq (Fin.card_Iio _)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.cast_add, Nat.cast_one]
    have bound' : (S.card : ℤ) ≤ a.val := by exact_mod_cast bound
    nlinarith

private theorem penalty_range (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) :
    0 ≤ penalty H A ∧ penalty H A ≤ ((m * upperSize n m : ℕ) : ℤ) := by
  have total : (∑ i, ((bundle A i).card : ℤ)) = (m : ℤ) := by exact_mod_cast sum_bundle_card A
  unfold penalty
  constructor
  · apply Finset.sum_nonneg
    intro i _
    positivity
  · rw [Nat.cast_mul, ← total, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h : highCount (H i) (bundle A i) ≤ (bundle A i).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h1 : (highCount (H i) (bundle A i) : ℤ) ≤ (bundle A i).card := by exact_mod_cast h
    have h2 : (bundle A i).card ≤ upperSize n m := by
      rcases hb i with e|e
      · rw [e]; unfold upperSize; omega
      · exact e.le
    have h3 : ((bundle A i).card : ℤ) ≤ upperSize n m := by exact_mod_cast h2
    dsimp only
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Int.natCast_nonneg (highCount (H i) (bundle A i))),
      mul_nonneg (Int.natCast_nonneg (bundle A i).card) (sub_nonneg.mpr h3)]

theorem penalty_le_cost (H : Fin n → Finset (Fin m)) (p : Matching n m) (hp : Valid H p) :
    penalty H (owner p) ≤ cost p := by
  classical
  have item (g : Fin m) : ∃ r : Fin (upperSize n m),
      p (.inl g) = (owner p g, some (decide (g ∈ H (owner p g)),r)) := by
    have allowed := hp (.inl g)
    rcases z : p (.inl g) with ⟨i,s⟩
    rw [z] at allowed
    cases s with
    | none => exact False.elim allowed
    | some v =>
      rcases v with ⟨b,r⟩
      have hi : owner p g = i := congrArg Prod.fst z
      exact ⟨r, by rw [hi]; exact Prod.ext rfl (congrArg (fun b' => some (b',r)) allowed)⟩
  choose pos place using item
  let w := fun g : Fin m => 2*((pos g).val : ℤ)+1
  have wd (g : Fin m) : slotCost (n := n) (m := m) (p (.inl g)).2 = w g := by rw [place]; rfl
  have grouped : (∑ i, ∑ g ∈ bundle (owner p) i, w g) = ∑ g, w g :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  unfold cost penalty
  simp_rw [wd]
  rw [← grouped]
  apply Finset.sum_le_sum
  intro i _
  let B := bundle (owner p) i
  have classBound (S : Finset (Fin m)) (b : Bool) (key : ∀ g ∈ S, owner p g = i ∧ decide (g ∈ H i) = b) :
      (S.card : ℤ)^2 ≤ ∑ g ∈ S, w g := by
    have inj : Set.InjOn pos S := by
      intro x hx y hy eq
      have ⟨ox, tx⟩ := key x hx
      have ⟨oy, ty⟩ := key y hy
      have ex : p (.inl x) = p (.inl y) := by rw [place x, place y, ox, oy, tx, ty, eq]
      exact Sum.inl.inj (p.injective ex)
    simpa only [Finset.card_image_of_injOn inj, Finset.sum_image inj] using min_odd_cost (S.image pos)
  let high := B.filter (· ∈ H i)
  let low := B.filter (· ∉ H i)
  have hH := classBound high true (by
    intro g mem
    obtain ⟨own, type⟩ := Finset.mem_filter.mp mem
    exact ⟨(Finset.mem_filter.mp own).2, decide_eq_true type⟩)
  have hL := classBound low false (by
    intro g mem
    obtain ⟨own, type⟩ := Finset.mem_filter.mp mem
    exact ⟨(Finset.mem_filter.mp own).2, decide_eq_false type⟩)
  have high_size : highCount (H i) (bundle (owner p) i) = high.card := rfl
  have split_size : (high.card : ℤ) + low.card = B.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := B) (fun g => g ∈ H i)
  have split_sum : (∑ g ∈ high, w g) + (∑ g ∈ low, w g) = ∑ g ∈ B, w g :=
    Finset.sum_filter_add_sum_filter_not ..
  change ((highCount (H i) (bundle (owner p) i) : ℤ)^2 +
    ((B.card : ℤ) - highCount (H i) (bundle (owner p) i))^2) ≤ ∑ g ∈ B, w g
  rw [high_size, ← split_sum, ← split_size]
  simpa using add_le_add hH hL

private def group (H : Fin n → Finset (Fin m)) (A : Allocation n m) (i : Fin n) (b : Bool) :=
  (bundle A i).filter fun g => decide (g ∈ H i) = b

private theorem mem_group (H : Fin n → Finset (Fin m)) (A : Allocation n m) (g : Fin m) :
    g ∈ group H A (A g) (decide (g ∈ H (A g))) := by simp [group, bundle]

private theorem group_sum (H : Fin n → Finset (Fin m)) (A : Allocation n m) (i : Fin n) :
    (group H A i true).card + (group H A i false).card = (bundle A i).card := by
  simpa [group] using Finset.card_filter_add_card_filter_not (s := bundle A i) (fun g => g ∈ H i)

private theorem near_upper (A : Allocation n m) (hb : IsBalanced A) (i : Fin n) :
    (bundle A i).card ≤ upperSize n m ∧ upperSize n m ≤ (bundle A i).card+1 := by
  obtain e | e := hb i <;> rw [e] <;> unfold upperSize <;> split <;> omega

private theorem group_fits (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A)
    (i : Fin n) (b : Bool) : (group H A i b).card ≤ upperSize n m :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (near_upper A hb i).1

private def shortRows (A : Allocation n m) : Finset (Fin n) :=
  Finset.univ.filter fun i => (bundle A i).card < upperSize n m

private theorem short_count (A : Allocation n m) (hb : IsBalanced A) :
    (shortRows A).card = n*upperSize n m-m := by
  have f (i : Fin n) : (bundle A i).card + (if (bundle A i).card < upperSize n m then 1 else 0) = upperSize n m := by
    have h := near_upper A hb i
    split <;> omega
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => f i)
  simp [Finset.sum_add_distrib, sum_bundle_card, shortRows] at h
  unfold shortRows
  omega

private noncomputable def rank (H : Fin n → Finset (Fin m)) (A : Allocation n m) (i : Fin n)
    (b : Bool) (g : Fin m) : ℕ :=
  if hg : g ∈ group H A i b then ((group H A i b).orderIsoOfFin rfl).symm ⟨g,hg⟩ else 0

private theorem rank_lt (H : Fin n → Finset (Fin m)) (A : Allocation n m) (i : Fin n) (b : Bool)
    (g : Fin m) (hg : g ∈ group H A i b) : rank H A i b g < (group H A i b).card := by
  simpa only [rank, dif_pos hg] using (((group H A i b).orderIsoOfFin rfl).symm ⟨g,hg⟩).isLt

private theorem rank_inj (H : Fin n → Finset (Fin m)) (A : Allocation n m) (i : Fin n) (b : Bool) :
    Set.InjOn (rank H A i b) (group H A i b) := by
  intro x hx y hy e
  change x ∈ group H A i b at hx
  change y ∈ group H A i b at hy
  simp only [rank, dif_pos hx, dif_pos hy] at e
  exact congrArg Subtype.val (((group H A i b).orderIsoOfFin rfl).symm.injective (Fin.ext e))

private theorem odd_prefix (k : ℕ) : (∑ r : Fin k, (2*(r.val : ℤ)+1)) = (k : ℤ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

private theorem group_cost (H : Fin n → Finset (Fin m)) (A : Allocation n m) (i : Fin n) (b : Bool) :
    (∑ g ∈ group H A i b, (2*(rank H A i b g : ℤ)+1)) = ((group H A i b).card : ℤ)^2 := by
  let S := group H A i b
  let e : S ≃ Fin S.card := (S.orderIsoOfFin rfl).symm.toEquiv
  have each (g : S) : rank H A i b g = (e g).val := dif_pos g.property
  calc
    _ = ∑ g : S, (2*(rank H A i b g : ℤ)+1) := (Finset.sum_attach S _).symm
    _ = ∑ r : Fin S.card, (2*(r.val : ℤ)+1) := by simp_rw [each]; exact e.sum_comp (fun r : Fin S.card => 2*(r.val : ℤ)+1)
    _ = _ := odd_prefix S.card

private def extend {h c : ℕ} (hc : c ≤ h) (r : Fin (h-c)) : Fin h := ⟨c+r.val, by omega⟩

private theorem extend_inj {h c : ℕ} (hc : c ≤ h) : Function.Injective (extend hc) := by
  intro a b e
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

private abbrev Remaining (H : Fin n → Finset (Fin m)) (A : Allocation n m) (i : Fin n) :=
  Fin (upperSize n m - (group H A i false).card) ⊕
    (Fin (upperSize n m - (group H A i true).card) ⊕ Fin (if (bundle A i).card = upperSize n m then 1 else 0))

private theorem remaining_card (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) (i : Fin n) :
    Fintype.card (Remaining H A i) = upperSize n m + 1 := by
  have s := group_sum H A i
  have b := near_upper A hb i
  have t := group_fits H A hb i true
  have f := group_fits H A hb i false
  simp only [Remaining, Fintype.card_sum, Fintype.card_fin]
  split <;> omega

private def remainingSlot (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) (i : Fin n) :
    Remaining H A i → Option (Bool × Fin (upperSize n m))
  | .inl r => some (false, extend (group_fits H A hb i false) r)
  | .inr (.inl r) => some (true, extend (group_fits H A hb i true) r)
  | .inr (.inr _) => none

private theorem remainingSlot_inj (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) (i : Fin n) :
    Function.Injective (remainingSlot H A hb i) := by
  rintro (a|a|a) (b|b|b) e <;> simp only [remainingSlot, Option.some.injEq, Prod.mk.injEq, true_and,
    Bool.false_eq_true, Bool.true_eq_false, false_and, reduceCtorEq] at e
  · exact congrArg Sum.inl (extend_inj _ e)
  · exact congrArg (Sum.inr ∘ Sum.inl) (extend_inj _ e)
  · apply congrArg (Sum.inr ∘ Sum.inr)
    apply Fin.ext
    have ha := a.isLt
    have hb' := b.isLt
    split at ha <;> split at hb' <;> omega

private theorem remaining_used (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) (i : Fin n)
    (y : Remaining H A i) :
    match remainingSlot H A hb i y with
    | none => (bundle A i).card = upperSize n m
    | some (b,r) => (group H A i b).card ≤ r.val := by
  rcases y with y|y|y
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · change (bundle A i).card = upperSize n m
    have hy := y.isLt
    by_contra ne
    simp [ne] at hy

private noncomputable def realTarget (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) (g : Fin m) :
    Right n m :=
  let i := A g
  let b := decide (g ∈ H i)
  (i, some (b, ⟨rank H A i b g, (rank_lt H A i b g (mem_group H A g)).trans_le (group_fits H A hb i b)⟩))

private theorem real_inj (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) :
    Function.Injective (realTarget H A hb) := by
  intro g h e
  have i : A g = A h := congrArg Prod.fst e
  have b := congrArg (fun x : Right n m => x.2.map Prod.fst) e
  simp only [realTarget, Option.map_some, Option.some.injEq, i] at b
  have r := congrArg (fun x : Right n m => x.2.map (fun z => z.2.val)) e
  simp only [realTarget, Option.map_some, Option.some.injEq, i, b] at r
  have gmem := mem_group H A g
  rw [i, b] at gmem
  exact rank_inj H A _ _ gmem (mem_group H A h) r

private noncomputable def privateTarget (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A)
    (a : Fin n × Fin (upperSize n m+1)) : Right n m :=
  (a.1, remainingSlot H A hb a.1 ((Fintype.equivOfCardEq
    ((Fintype.card_fin _).trans (remaining_card H A hb a.1).symm)) a.2))

private theorem private_inj (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) :
    Function.Injective (privateTarget H A hb) := by
  rintro ⟨i,g⟩ ⟨j,h⟩ e
  have ij : i = j := congrArg Prod.fst e
  subst j
  congr 1
  exact (Fintype.equivOfCardEq _).injective (remainingSlot_inj H A hb i (congrArg Prod.snd e))

private noncomputable def globalTarget (A : Allocation n m) (hb : IsBalanced A)
    (a : Fin (n*upperSize n m-m)) : Right n m :=
  (((shortRows A).orderIsoOfFin (short_count A hb) a : shortRows A), none)

private theorem global_inj (A : Allocation n m) (hb : IsBalanced A) : Function.Injective (globalTarget A hb) := by
  intro a b e
  exact ((shortRows A).orderIsoOfFin (short_count A hb)).injective (Subtype.ext (congrArg Prod.fst e))

private theorem real_ne_private (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A)
    (g : Fin m) (a : Fin n × Fin (upperSize n m+1)) : realTarget H A hb g ≠ privateTarget H A hb a := by
  intro e
  have i : a.1 = A g := (congrArg Prod.fst e).symm
  have fit := remaining_used H A hb a.1 ((Fintype.equivOfCardEq
    ((Fintype.card_fin _).trans (remaining_card H A hb a.1).symm)) a.2)
  change (match (privateTarget H A hb a).2 with
    | none => (bundle A a.1).card = upperSize n m
    | some (b,r) => (group H A a.1 b).card ≤ r.val) at fit
  rw [← e, i] at fit
  exact (not_lt_of_ge fit) (rank_lt H A _ _ g (mem_group H A g))

private theorem private_ne_global (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A)
    (a : Fin n × Fin (upperSize n m+1)) (g : Fin (n*upperSize n m-m)) :
    privateTarget H A hb a ≠ globalTarget A hb g := by
  intro e
  have i : (globalTarget A hb g).1 = a.1 := (congrArg Prod.fst e).symm
  have granted := ((shortRows A).orderIsoOfFin (short_count A hb) g).property
  have small : (bundle A (globalTarget A hb g).1).card < upperSize n m := (Finset.mem_filter.mp granted).2
  rw [i] at small
  have fit := remaining_used H A hb a.1 ((Fintype.equivOfCardEq
    ((Fintype.card_fin _).trans (remaining_card H A hb a.1).symm)) a.2)
  change (match (privateTarget H A hb a).2 with
    | none => (bundle A a.1).card = upperSize n m
    | some (b,r) => (group H A a.1 b).card ≤ r.val) at fit
  rw [e] at fit
  exact small.ne fit

theorem realize (hn : 0 < n) (H : Fin n → Finset (Fin m)) (A : Allocation n m) (hb : IsBalanced A) :
    ∃ p : Matching n m, Valid H p ∧ owner p = A ∧ cost p = penalty H A := by
  classical
  let f : Left n m → Right n m := Sum.elim (realTarget H A hb) (Sum.elim (privateTarget H A hb) (globalTarget A hb))
  have rg (g : Fin m) (a : Fin (n*upperSize n m-m)) : realTarget H A hb g ≠ globalTarget A hb a := by
    intro e
    have s := congrArg (fun z : Right n m => z.2) e
    simp only [realTarget, globalTarget, reduceCtorEq] at s
  have inject : Function.Injective f := by
    rintro (g|g|g) (a|a|a) e
    · exact congrArg Sum.inl (real_inj H A hb e)
    · exact False.elim (real_ne_private H A hb g a e)
    · exact False.elim (rg g a e)
    · exact False.elim (real_ne_private H A hb a g e.symm)
    · exact congrArg (Sum.inr ∘ Sum.inl) (private_inj H A hb e)
    · exact False.elim (private_ne_global H A hb g a e)
    · exact False.elim (rg a g e.symm)
    · exact False.elim (private_ne_global H A hb a g e.symm)
    · exact congrArg (Sum.inr ∘ Sum.inr) (global_inj A hb e)
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨inject, (square (m:=m) hn).1.trans (square (m:=m) hn).2.symm⟩)
  refine ⟨p, ?_, rfl, ?_⟩
  · rintro (g|⟨i,g⟩|g)
    · rfl
    · rfl
    · rfl
  let w (g : Fin m) := 2*(rank H A (A g) (decide (g ∈ H (A g))) g : ℤ)+1
  have grouped : (∑ i, ∑ g ∈ bundle A i, w g) = ∑ g, w g :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  change (∑ g, w g) = _
  rw [← grouped]
  unfold penalty
  apply Finset.sum_congr rfl
  intro i _
  have classCost (b : Bool) : (∑ g ∈ group H A i b, w g) = ((group H A i b).card : ℤ)^2 := by
    rw [← group_cost H A i b]
    apply Finset.sum_congr rfl
    intro g hg
    obtain ⟨own,bit⟩ := Finset.mem_filter.mp hg
    have assigned : A g = i := (Finset.mem_filter.mp own).2
    dsimp only [w]
    rw [assigned,bit]
  have classes : (∑ g ∈ group H A i true, w g) + (∑ g ∈ group H A i false, w g) =
      (∑ g ∈ bundle A i, w g) := by simpa [group] using
        Finset.sum_filter_add_sum_filter_not (bundle A i) (fun g => g ∈ H i) w
  rw [← classes, classCost, classCost]
  have hi : (group H A i true).card = highCount (H i) (bundle A i) := by simp [group,highCount]
  have total : ((group H A i true).card : ℤ)+(group H A i false).card = (bundle A i).card := by
    exact_mod_cast group_sum H A i
  rw [hi] at total ⊢
  dsimp only
  rw [← total]
  ring

/-- The single integral profit recovers both optimization priorities. -/
theorem lexicographic_of_best (hn : 0 < n) (H : Fin n → Finset (Fin m)) (t : Fin n → ℤ)
    (D : ℤ) (p : Matching n m) (hp : Valid H p)
    (hm : ∀ q : Matching n m, Valid H q → profit H t D q ≤ profit H t D p) :
    IsBalanced (owner p) ∧ ∀ A : Allocation n m, IsBalanced A →
      primary H t D A ≤ primary H t D (owner p) ∧
      (primary H t D A = primary H t D (owner p) → penalty H (owner p) ≤ penalty H A) := by
  have balanced := balanced_of_valid hn H p hp
  refine ⟨balanced, ?_⟩
  intro A hA
  obtain ⟨q, hq, own, weight⟩ := realize hn H A hA
  have maxValue := hm q hq
  unfold profit at maxValue
  rw [own, weight] at maxValue
  have penalty_ge := (penalty_range H (owner p) balanced).1
  have cost_ge := penalty_le_cost H p hp
  have penalty_le := (penalty_range H A hA).2
  have scale : (0:ℤ) ≤ ((m*upperSize n m+1 : ℕ):ℤ) := Int.natCast_nonneg _
  constructor
  · by_contra! larger
    have one : primary H t D (owner p)+1 ≤ primary H t D A := by omega
    have stretched := mul_le_mul_of_nonneg_left one scale
    push_cast at stretched maxValue penalty_le
    linarith only [maxValue, penalty_ge, cost_ge, penalty_le, stretched]
  · intro equal
    rw [equal] at maxValue
    linarith only [maxValue, cost_ge]


end FairDivision.FE.MixedManna.Interval.BivaluedAssignment

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedAssignment.balanced_of_valid
#print axioms FairDivision.FE.MixedManna.Interval.BivaluedAssignment.square

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedAssignment.penalty_le_cost

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedAssignment.realize

#print axioms FairDivision.FE.MixedManna.Interval.BivaluedAssignment.lexicographic_of_best
