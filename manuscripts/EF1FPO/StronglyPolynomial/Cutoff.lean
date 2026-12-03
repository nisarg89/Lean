import EF1FPO.Core.Cutoff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WithBot

/-! Executable cutoff evaluation for the bundle gates in the finite spending tests. -/

set_option autoImplicit false
open scoped BigOperators

namespace EF1FPO.V5Cutoff

variable {G V U W : Type} [DecidableEq G] [LinearOrder V] [LinearOrder U]

abbrev Extended (V : Type) := WithTop (WithBot V)

def Upward (E : Finset G) (P : Finset G → Prop) : Prop :=
  ∀ ⦃A B : Finset G⦄, A ⊆ B → B ⊆ E → P A → P B

def qualifying (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) : List G :=
  goods.filter (fun g => decide (P (cutoff goods.toFinset level g)))

def least (level : G → WithBot V) : List G → Option G
  | [] => none
  | g :: rest =>
    match least level rest with
    | none => some g
    | some h => if level g ≤ level h then some g else some h

def select (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) : Option G :=
  least level (qualifying goods P level)

def search (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) : Extended V :=
  (select goods P level).elim ⊤ (fun g => ↑(level g))

noncomputable def spec (E : Finset G) (P : Finset G → Prop)
    (level : G → WithBot V) : Extended V := by
  classical
  exact (E.powerset.erase ∅).inf fun S =>
    if P S then S.sup (fun g => (↑(level g) : Extended V)) else ⊤

inductive Source (G : Type)
  | lower | upper | good (g : G)

def Source.value (lower upper : WithBot V) (level : G → WithBot V) : Source G → WithBot V
  | .lower => lower
  | .upper => upper
  | .good g => level g

def clip (level : G → WithBot V) (lower upper : WithBot V) : Option G → Source G
  | none => .upper
  | some g => if upper ≤ lower ∨ upper ≤ level g then .upper
              else if level g ≤ lower then .lower else .good g

/-- The original weights and gate constant are fixed across trials. -/
def bundleTest [AddCommMonoid W] [LinearOrder W] (strict : Bool) (a : G → W) (d : W)
    (S : Finset G) : Prop :=
  if strict then d < ∑ g ∈ S, a g else d ≤ ∑ g ∈ S, a g

instance [AddCommMonoid W] [LinearOrder W] (strict : Bool) (a : G → W) (d : W) :
    DecidablePred (bundleTest strict a d) := fun S => by unfold bundleTest; infer_instance

def additions (goods : List G) (level : G → WithBot V) : ℕ :=
  (goods.map fun g => (cutoff goods.toFinset level g).card).sum

def comparisons (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) : ℕ :=
  goods.length * goods.toFinset.card + goods.length + (qualifying goods P level).length.pred

private theorem cutoff_subset (E : Finset G) (level : G → WithBot V) (g : G) :
    cutoff E level g ⊆ E := fun _ h => (Finset.mem_filter.mp h).1

private theorem mem_qualifying (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) (g : G) :
    g ∈ qualifying goods P level ↔ g ∈ goods ∧ P (cutoff goods.toFinset level g) := by
  simp [qualifying]

private theorem least_none (level : G → WithBot V) (l : List G) :
    least level l = none ↔ l = [] := by
  cases l with
  | nil => simp [least]
  | cons g rest =>
    simp only [List.cons_ne_nil, iff_false]
    cases h : least level rest with
    | none => simp [least, h]
    | some k => by_cases hh : level g ≤ level k <;> simp [least, h, hh]

private theorem least_some (level : G → WithBot V) (l : List G) (g : G)
    (h : least level l = some g) : g ∈ l ∧ ∀ j ∈ l, level g ≤ level j := by
  induction l generalizing g with
  | nil => simp [least] at h
  | cons x rest ih =>
    cases he : least level rest with
    | none =>
      have hr := (least_none level rest).mp he
      subst rest
      have hx : x = g := by simpa [least] using h
      subst g
      simp
    | some y =>
      obtain ⟨hy, hmin⟩ := ih y he
      by_cases hxy : level x ≤ level y
      · have hx : x = g := by simpa [least, he, hxy] using h
        subst g
        refine ⟨List.mem_cons_self, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · exact hxy.trans (hmin j hj)
      · have hh : y = g := by simpa [least, he, hxy] using h
        subst g
        refine ⟨List.mem_cons_of_mem _ hy, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_of_not_ge hxy
        · exact hmin j hj

private theorem search_eq_inf (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) : search goods P level = goods.toFinset.inf
      (fun g => if P (cutoff goods.toFinset level g) then (↑(level g) : Extended V) else ⊤) := by
  unfold search
  cases hs : select goods P level with
  | none =>
    apply le_antisymm (Finset.le_inf fun g hg => ?_) le_top
    have hn := (least_none level (qualifying goods P level)).mp hs
    have hf : ¬ P (cutoff goods.toFinset level g) := fun hp => by
      have hm := (mem_qualifying goods P level g).mpr ⟨List.mem_toFinset.mp hg, hp⟩
      simp [hn] at hm
    simp [hf]
  | some k =>
    obtain ⟨hk, hmin⟩ := least_some level (qualifying goods P level) k hs
    obtain ⟨hkg, hkp⟩ := (mem_qualifying goods P level k).mp hk
    refine le_antisymm (Finset.le_inf fun g hg => ?_) ?_
    · by_cases hp : P (cutoff goods.toFinset level g)
      · simp only [ite_eq_left hp, Option.elim_some, WithTop.coe_le_coe]
        exact hmin g ((mem_qualifying goods P level g).mpr ⟨List.mem_toFinset.mp hg, hp⟩)
      · simp [hp]
    · simpa only [ite_eq_left hkp, Option.elim_some] using
        (Finset.inf_le (f := fun g => if P (cutoff goods.toFinset level g)
          then (↑(level g) : Extended V) else ⊤) (List.mem_toFinset.mpr hkg))

theorem search_eq_spec (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) (hP : Upward goods.toFinset P) :
    search goods P level = spec goods.toFinset P level := by
  classical
  rw [search_eq_inf]
  let E := goods.toFinset
  let y : G → Extended V := fun g => ↑(level g)
  let cost : Finset G → Extended V := fun S => if P S then ⊥ else ⊤
  have hcut (g : G) : cutoff E y g = cutoff E level g := by
    ext j
    simp [cutoff, y]
  by_cases hE : E.Nonempty
  · have hS : (E.powerset.erase ∅).Nonempty := by
      obtain ⟨g, hg⟩ := hE
      exact ⟨{g}, Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty _,
        Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hg)⟩⟩
    have hanti (A B : Finset G) (_ : A.Nonempty) (hAB : A ⊆ B) (hBE : B ⊆ E) :
        cost B ≤ cost A := by
      by_cases hPA : P A
      · simp [cost, hPA, hP hAB hBE hPA]
      · simp [cost, hPA]
    have h := cutoff_minimum E hE y cost hanti hS
    rw [Finset.inf'_eq_inf, Finset.inf'_eq_inf] at h
    calc
      _ = E.inf (fun g => max (cost (cutoff E y g)) (y g)) := by
        apply Finset.inf_congr rfl
        intro j _
        rw [hcut]
        by_cases hp : P (cutoff E level j) <;> simp [cost, E, y, hp]
      _ = (E.powerset.erase ∅).inf (subsetScore y cost) := h.symm
      _ = spec E P level := by
        unfold spec
        apply Finset.inf_congr rfl
        intro S hmem
        have hn := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hmem).1
        by_cases hp : P S <;> simp [subsetScore, cost, hn, hp, Finset.sup'_eq_sup, y]
  · have hz : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    change E.inf _ = spec E P level
    simp [hz, spec]

theorem search_le_coe_iff (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) (hP : Upward goods.toFinset P) (t : WithBot V) :
    search goods P level ≤ (t : Extended V) ↔
      ∃ S ⊆ goods.toFinset, S.Nonempty ∧ P S ∧ ∀ g ∈ S, level g ≤ t := by
  classical
  rw [search_eq_spec goods P level hP, spec]
  constructor
  · intro h
    by_contra hn
    apply not_lt_of_ge h
    refine (Finset.lt_inf_iff (WithTop.coe_lt_top t)).mpr ?_
    intro S hS
    rw [lt_iff_not_ge]
    intro hle
    by_cases hp : P S
    · obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hS
      refine hn ⟨S, Finset.mem_powerset.mp hsub, Finset.nonempty_iff_ne_empty.mpr hne, hp, ?_⟩
      simpa only [ite_eq_left hp, Finset.sup_le_iff, WithTop.coe_le_coe] using hle
    · simp [hp] at hle
  · rintro ⟨S, hS, hne, hp, hbound⟩
    have hmem := Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr hS⟩
    refine (Finset.inf_le hmem).trans ?_
    simpa only [ite_eq_left hp, Finset.sup_le_iff, WithTop.coe_le_coe] using hbound

theorem search_eq_top_iff (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) (hP : Upward goods.toFinset P) :
    search goods P level = ⊤ ↔ ¬ ∃ S ⊆ goods.toFinset, S.Nonempty ∧ P S := by
  constructor
  · intro htop ⟨S, hS, hne, hp⟩
    have ha : ∀ g ∈ S, level g ≤ S.sup level := fun _ hg => Finset.le_sup hg
    have h := (search_le_coe_iff goods P level hP (S.sup level)).mpr ⟨S, hS, hne, hp, ha⟩
    simp [htop] at h
  · intro h
    unfold search
    cases hs : select goods P level with
    | none => rfl
    | some g =>
      obtain ⟨hg, _⟩ := least_some level (qualifying goods P level) g hs
      obtain ⟨hmem, hp⟩ := (mem_qualifying goods P level g).mp hg
      have hcut : g ∈ cutoff goods.toFinset level g := by
        simp [cutoff, hmem]
      exact (h ⟨_, cutoff_subset _ _ _, ⟨g, hcut⟩, hp⟩).elim

theorem bundleTest_upward [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (E : Finset G) (strict : Bool) (a : G → W) (d : W) (ha : ∀ g ∈ E, 0 ≤ a g) :
    Upward E (bundleTest strict a d) := by
  intro A B hAB hBE hA
  have hs : (∑ g ∈ A, a g) ≤ ∑ g ∈ B, a g :=
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun g hg _ => ha g (hBE hg)
  cases strict
  · exact (show d ≤ ∑ g ∈ A, a g from hA).trans hs
  · exact (show d < ∑ g ∈ A, a g from hA).trans_le hs

theorem bundleTest_empty [AddCommMonoid W] [LinearOrder W]
    (strict : Bool) (a : G → W) (d : W) (hd : 0 < d) :
    ¬ bundleTest strict a d ∅ := by
  cases strict <;> simp [bundleTest, not_le_of_gt hd, not_lt_of_ge hd.le]

private theorem least_congr (l : List G) (level : G → WithBot V) (level' : G → WithBot U)
    (h : ∀ g ∈ l, ∀ j ∈ l, level g ≤ level j ↔ level' g ≤ level' j) :
    least level l = least level' l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [least, ← ih (fun g hg j hj => h g (List.mem_cons_of_mem _ hg) j (List.mem_cons_of_mem _ hj))]
    cases hx : least level xs with
    | none => rfl
    | some y =>
      have hy := (least_some level xs y hx).1
      simp only [h x List.mem_cons_self y (List.mem_cons_of_mem _ hy)]

theorem select_congr (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) (level' : G → WithBot U)
    (h : ∀ g ∈ goods, ∀ j ∈ goods, level g ≤ level j ↔ level' g ≤ level' j) :
    select goods P level = select goods P level' := by
  have hcut (g : G) (hg : g ∈ goods) :
      cutoff goods.toFinset level g = cutoff goods.toFinset level' g := by
    ext j
    simp only [cutoff, Finset.mem_filter, List.mem_toFinset]
    exact and_congr_right fun hj => h j hj g hg
  have hq : qualifying goods P level = qualifying goods P level' := by
    unfold qualifying
    apply List.filter_congr
    intro g hg
    rw [hcut g hg]
  unfold select
  rw [← hq]
  exact least_congr _ level level' fun g hg j hj =>
    h g ((mem_qualifying goods P level g).mp hg).1 j ((mem_qualifying goods P level j).mp hj).1

theorem clip_correct (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) (lower upper : WithBot V) :
    (↑((clip level lower upper (select goods P level)).value lower upper level) : Extended V) =
      min (↑upper : Extended V) (max (↑lower : Extended V) (search goods P level)) := by
  unfold search
  cases hs : select goods P level with
  | none => simp [clip, Source.value]
  | some g =>
    have coe {a b : WithBot V} (h : a ≤ b) : (a : Extended V) ≤ (b : Extended V) :=
      WithTop.coe_le_coe.mpr h
    by_cases hu : upper ≤ lower ∨ upper ≤ level g
    · simp [clip, Source.value, hu]
    · obtain ⟨h1, h2⟩ := not_or.mp hu
      by_cases hl : level g ≤ lower
      · simp [clip, Source.value, hu, hl, min_eq_right (coe (le_of_not_ge h1))]
      · simp [clip, Source.value, hu, hl, max_eq_right (coe (le_of_not_ge hl)),
          min_eq_right (coe (le_of_not_ge h2))]

theorem clip_congr (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) (level' : G → WithBot U) (lower upper : WithBot V)
    (lower' upper' : WithBot U)
    (h : ∀ a b : Source G,
      a.value lower upper level ≤ b.value lower upper level ↔
        a.value lower' upper' level' ≤ b.value lower' upper' level') :
    clip level lower upper (select goods P level) = clip level' lower' upper' (select goods P level') := by
  rw [← select_congr goods P level level' (fun g _ j _ => h (.good g) (.good j))]
  cases select goods P level with
  | none => rfl
  | some g =>
    have h₁ : upper ≤ lower ↔ upper' ≤ lower' := h .upper .lower
    have h₂ : upper ≤ level g ↔ upper' ≤ level' g := h .upper (.good g)
    have h₃ : level g ≤ lower ↔ level' g ≤ lower' := h (.good g) .lower
    simp [clip, h₁, h₂, h₃]

theorem lex_le_iff (x y : V) (p q : Bool) :
    toLex (x, p) ≤ toLex (y, q) ↔ x < y ∨ (x = y ∧ (p = true → q = true)) := by
  simp only [Prod.Lex.toLex_le_toLex, Bool.le_iff_imp]

/-- Counts only arithmetic on supplied levels and one weighted sum/test per
cutoff, not index manipulation or the representation of level comparisons. -/
theorem arithmetic_bound (goods : List G) (P : Finset G → Prop) [DecidablePred P]
    (level : G → WithBot V) :
    additions goods level ≤ goods.length * goods.length ∧
    comparisons goods P level ≤ goods.length * goods.length + 2 * goods.length := by
  have hc := List.toFinset_card_le (l := goods)
  constructor
  · have h (l : List G) : (l.map fun g => (cutoff goods.toFinset level g).card).sum ≤
        l.length * goods.length := by
      induction l with
      | nil => simp
      | cons g rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm (rest.length * goods.length)]
        exact Nat.add_le_add ((Finset.card_le_card (cutoff_subset _ _ _)).trans hc) ih
    exact h goods
  · have hq : (qualifying goods P level).length.pred ≤ goods.length :=
      (Nat.pred_le _).trans (List.length_filter_le _ _)
    unfold comparisons
    have hm := Nat.mul_le_mul_left goods.length hc
    omega

end EF1FPO.V5Cutoff
