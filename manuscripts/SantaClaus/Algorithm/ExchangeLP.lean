import SantaClaus.Algorithm.Trail
import SantaClaus.Appendix.Capped

/-! Fractional exchange trees. A trimmed allocation determines disjoint big
continuations from every small good and every initially unmatched big agent. -/
noncomputable section
namespace SantaClaus.ExchangeTree

open Relation
open scoped Classical

abbrev Agent (s : ExchangeInput) := Fin s.I.n
abbrev Good (s : ExchangeInput) := Fin s.I.m

variable (s : ExchangeInput)

def loss : ℚ := lossSC s.I.n s.h

theorem loss_lower : 4 ≤ loss s := by
  have hn := s.I.hn
  have hr : (0 : ℝ) < (s.I.n : ℝ) ^ (1 / (s.h : ℝ)) := by positivity
  have hl : 0 < ⌈(s.I.n : ℝ) ^ (1 / (s.h : ℝ))⌉₊ := Nat.ceil_pos.mpr hr
  have h : 4 ≤ lossSC s.I.n s.h := by
    unfold lossSC
    exact le_trans (by omega) (le_max_left _ _)
  unfold loss
  exact_mod_cast h

/-- Keep one big good whenever possible. For the remaining recipients
exactly the positive small goods contribute to the witness. -/
structure Trimmed where
  a : Alloc s.I
  head : Agent s → Option (Good s)
  value : ∀ i, 1 ≤ util s.I a i
  big : ∀ i g, head i = some g → a g = some i ∧ 1 / loss s ≤ s.I.v i g
  little : ∀ i, head i = none → ∀ g, a g = some i → s.I.v i g < 1 / loss s

-- uses: Capped.optimum
theorem trim (h : 1 ≤ opt s.I) : Nonempty (Trimmed s) := by
  obtain ⟨_,a,_,_,ha⟩ := Capped.optimum s.I
  let P (i : Agent s) (g : Good s) := a g = some i ∧ 1 / loss s ≤ s.I.v i g
  let f (i : Agent s) := if h : ∃ g, P i g then some h.choose else none
  refine ⟨a, f, fun i => h.trans (ha i), ?_, ?_⟩
  · intro i g hg
    unfold f at hg
    split at hg
    · next he =>
      rw [← Option.some.inj hg]
      exact he.choose_spec
    · contradiction
  · intro i hi g hg
    apply lt_of_not_ge
    intro hv
    have hex : ∃ g, P i g := ⟨g,hg,hv⟩
    simp [f,hex] at hi

variable {s} (w : Trimmed s)

def small (i : Agent s) : Finset (Good s) :=
  Finset.univ.filter fun g => w.a g = some i ∧ 0 < s.I.v i g

theorem small_value (i : Agent s) : 1 ≤ ∑ g ∈ small w i, s.I.v i g := by
  refine (w.value i).trans_eq ?_
  rw [util, small, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : w.a g = some i
  · rcases (s.I.nonneg i g).eq_or_lt with he|he
    · simp [← he]
    · simp [h,he]
  · simp [h]

def step (g k : Good s) : Prop := ∃ i, s.M g = some i ∧ w.head i = some k

def entrance (g : Good s) : Prop := ∀ k, ¬step w k g

theorem step_unique {g g' k : Good s} (a : step w g k) (b : step w g' k) :
    g = g' := by
  obtain ⟨i,hi,hg⟩ := a
  obtain ⟨j,hj,hg'⟩ := b
  have e := Option.some.inj ((w.big i k hg).1.symm.trans (w.big j k hg').1)
  subst j
  exact s.single i g g' hi hj

theorem initial_entrance {i : Agent s} (hi : i ∈ s.R) {g : Good s}
    (hg : w.head i = some g) : entrance w g := by
  rintro k ⟨j,hj,hk⟩
  have e := Option.some.inj ((w.big i g hg).1.symm.trans (w.big j g hk).1)
  subst j
  exact s.unmatched i hi k hj

theorem small_entrance {i : Agent s} (hi : w.head i = none) {g : Good s}
    (hg : g ∈ small w i) : entrance w g := by
  rintro k ⟨j,_,hk⟩
  have e := Option.some.inj ((Finset.mem_filter.mp hg).2.1.symm.trans (w.big j g hk).1)
  subst j
  rw [hi] at hk
  contradiction

theorem disjoint {g h k : Good s} (hg : entrance w g) (hh : entrance w h)
    (a : ReflTransGen (step w) g k) (b : ReflTransGen (step w) h k) : g = h := by
  induction a with
  | refl =>
    rcases b.cases_tail with e|⟨k,_,hk⟩
    · exact e
    · exact (hg k hk).elim
  | @tail i j _ hij ih =>
    rcases b.cases_tail with e|⟨k,hk,hkj⟩
    · subst j
      exact (hh i hij).elim
    · have he := step_unique w hij hkj
      subst k
      exact ih hk

/-- The suffix begins just after the first good. The last agent, if any,
has no retained big good. -/
structure Route (s : ExchangeInput) where
  rest : List (Good s)
  last : Option (Agent s)

def Route.Valid (g : Good s) (r : Route s) : Prop :=
  (match s.M g with
    | none => r.rest = [] ∧ r.last = none
    | some i => bigTrail s i r.rest r.last) ∧
  (g :: r.rest).Nodup ∧
  (∀ k ∈ g :: r.rest, ReflTransGen (step w) g k) ∧
  ∀ i, r.last = some i → w.head i = none ∧ ∃ k ∈ g :: r.rest, s.M k = some i

theorem route_exists (S : Finset (Good s)) (g : Good s) (hg : g ∈ S)
    (src : ∀ k ∈ S, ¬step w k g)
    (closed : ∀ k ∈ S, ∀ j, step w k j → j ∈ S) :
    ∃ r : Route s, Route.Valid w g r ∧ ∀ k ∈ g :: r.rest, k ∈ S := by
  induction S using Finset.strongInductionOn generalizing g with
  | _ S ih =>
    cases hm : s.M g with
    | none =>
      refine ⟨⟨[],none⟩, ?_, by simpa using hg⟩
      simp only [Route.Valid, hm]
      exact ⟨⟨trivial,trivial⟩, by simp, fun k hk => by simp at hk; subst k; exact .refl,
        fun i hi => by cases hi⟩
    | some i =>
      cases hb : w.head i with
      | none =>
        refine ⟨⟨[],some i⟩, ?_, by simpa using hg⟩
        simp only [Route.Valid, hm, bigTrail]
        refine ⟨trivial, by simp, fun k hk => by simp at hk; subst k; exact .refl, ?_⟩
        intro j hj
        have e := Option.some.inj hj
        subst j
        exact ⟨hb,g,by simp,hm⟩
      | some k =>
        have e : step w g k := ⟨i,hm,hb⟩
        have hks := closed g hg k e
        have hne : k ≠ g := by
          rintro rfl
          exact src _ hg e
        have hin : k ∈ S.erase g := Finset.mem_erase.mpr ⟨hne,hks⟩
        have hs : ∀ j ∈ S.erase g, ¬ step w j k := by
          intro j hj ej
          exact (Finset.mem_erase.mp hj).1 (step_unique w ej e)
        have hc : ∀ j ∈ S.erase g, ∀ r, step w j r → r ∈ S.erase g := by
          intro j hj r er
          have hj' := (Finset.mem_erase.mp hj).2
          refine Finset.mem_erase.mpr ⟨?_,closed j hj' r er⟩
          rintro rfl
          exact src _ hj' er
        obtain ⟨r,⟨follow,nd,reach,last⟩,inside⟩ :=
          ih (S.erase g) (Finset.erase_ssubset hg) k hin hs hc
        refine ⟨⟨k :: r.rest,r.last⟩, ?_, ?_⟩
        · simp only [Route.Valid,hm,bigTrail]
          refine ⟨⟨(w.big i k hb).2, follow⟩,
            List.nodup_cons.mpr ⟨?_,nd⟩, ?_, ?_⟩
          · exact fun h => (Finset.mem_erase.mp (inside g h)).1 rfl
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · exact .refl
            · exact .head e (reach j hj)
          · intro j hj
            obtain ⟨he,u,hu,hm'⟩ := last j hj
            exact ⟨he,u,List.mem_cons_of_mem _ hu,hm'⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hg
          · exact (Finset.mem_erase.mp (inside j hj)).2

def route (g : Good s) : Route s :=
  if h : entrance w g then
    Classical.choose (route_exists w Finset.univ g (Finset.mem_univ _)
      (fun k _ => h k) (fun _ _ _ _ => Finset.mem_univ _))
  else ⟨[], none⟩

theorem route_valid (g : Good s) (h : entrance w g) :
    Route.Valid w g (route w g) := by
  rw [route, dite_eq_left h]
  exact (Classical.choose_spec (route_exists w Finset.univ g (Finset.mem_univ _)
    (fun k _ => h k) (fun _ _ _ _ => Finset.mem_univ _))).1

theorem last_unique {g k : Good s} (hg : entrance w g) (hk : entrance w k)
    {i : Agent s} (a : (route w g).last = some i) (b : (route w k).last = some i) :
    g = k := by
  obtain ⟨_,_,reach,term⟩ := route_valid w g hg
  obtain ⟨_,_,reach',term'⟩ := route_valid w k hk
  obtain ⟨_,x,hx,hm⟩ := term i a
  obtain ⟨_,y,hy,hm'⟩ := term' i b
  have he := s.single i x y hm hm'
  subst y
  exact disjoint w hg hk (reach _ hx) (reach' _ hy)

/-- Failure counts across all recipients, whether or not the root uses them. -/
def viable : ℕ → Agent s → Prop
  | 0, _ => False
  | d+1, i =>
    1 / 2 ≤ ∑ g ∈ (small w i).filter
      (fun g => ∀ j, (route w g).last = some j → viable d j), s.I.v i g

def failed (d : ℕ) : Finset (Agent s) :=
  Finset.univ.filter fun i => w.head i = none ∧ ¬viable w d i

def discarded (d : ℕ) (i : Agent s) : Finset (Good s) :=
  (small w i).filter fun g => ¬(∀ j, (route w g).last = some j → viable w d j)

theorem failures (d : ℕ) :
    (failed w (d+1)).card * (loss s / 2) ≤ (failed w d).card := by
  let S := failed w (d+1)
  let D := discarded w d
  have hL : 0 < loss s := by linarith [loss_lower s]
  have large (i : Agent s) (hi : i ∈ S) : loss s / 2 ≤ (D i).card := by
    obtain ⟨hsmall,hfail⟩ := (Finset.mem_filter.mp hi).2
    rw [viable,not_le] at hfail
    have hval : (1 / 2 : ℚ) < ∑ g ∈ D i, s.I.v i g := by
      have he := Finset.sum_filter_add_sum_filter_not (small w i)
        (fun g => ∀ j, (route w g).last = some j → viable w d j) (s.I.v i)
      unfold D discarded
      linarith [small_value w i]
    have hbound := Finset.sum_le_card_nsmul (D i) (s.I.v i) (1 / loss s)
      (fun g hg => (w.little i hsmall g
        (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.1).le)
    rw [nsmul_eq_mul, ← mul_div_assoc, mul_one] at hbound
    linarith [(lt_div_iff₀ hL).mp (hval.trans_le hbound)]
  have hd : (S : Set (Agent s)).PairwiseDisjoint D := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg hg'
    have a := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.1
    have b := (Finset.mem_filter.mp (Finset.mem_filter.mp hg').1).2.1
    exact hne (Option.some.inj (a.symm.trans b))
  have dest (g : Good s) (hg : g ∈ S.biUnion D) :
      entrance w g ∧ ∃ j ∈ failed w d, (route w g).last = some j := by
    obtain ⟨i,hi,hg⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨hm,hneg⟩ := Finset.mem_filter.mp hg
    have he := small_entrance w (Finset.mem_filter.mp hi).2.1 hm
    push Not at hneg
    obtain ⟨j,hj,hbad⟩ := hneg
    exact ⟨he,j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((route_valid w g he).2.2.2 j hj).1,hbad⟩,hj⟩
  have hmap : (S.biUnion D).card ≤ ((failed w d).image some).card := by
    apply Finset.card_le_card_of_injOn (fun g => (route w g).last)
    · intro g hg
      obtain ⟨j,hj,hl⟩ := (dest g hg).2
      exact Finset.mem_image.mpr ⟨j,hj,hl.symm⟩
    · intro g hg k hk h
      obtain ⟨j,_,hl⟩ := (dest g hg).2
      exact last_unique w (dest g hg).1 (dest k hk).1 hl (h.symm.trans hl)
  have hc := hmap.trans Finset.card_image_le
  rw [Finset.card_biUnion hd] at hc
  calc
    _ = ∑ _i ∈ S, loss s / 2 := by simp [S]
    _ ≤ ∑ i ∈ S, ((D i).card : ℚ) := Finset.sum_le_sum large
    _ ≤ _ := by exact_mod_cast hc

-- uses: loss_growth failures
theorem viable_all (i : Agent s) (hi : w.head i = none) : viable w s.h i := by
  have hL : 0 < loss s := by linarith [loss_lower s]
  have bound (d : ℕ) : (failed w d).card * (loss s / 2)^d ≤ (s.I.n : ℚ) := by
    induction d with
    | zero =>
      rw [pow_zero,mul_one]
      exact_mod_cast (show (failed w 0).card ≤ s.I.n by
        simpa [Agent] using Finset.card_le_univ (failed w 0))
    | succ d ih =>
      rw [pow_succ', ← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right (failures w d) (by positivity)) ih
  by_contra hv
  have hp : 1 ≤ (failed w s.h).card := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hv⟩⟩
  have h : (loss s / 2)^s.h ≤ (s.I.n : ℚ) :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp)).trans (bound _)
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  apply (loss_growth s.I.hn s.depth.1).not_ge
  simpa [loss] using h'

theorem retain (d : ℕ) (i : Agent s) (hi : w.head i = none) (hv : viable w (d+1) i) :
    ∃ S ⊆ small w i, (1 / 2 : ℚ) ≤ ∑ g ∈ S, s.I.v i g ∧
      (∑ g ∈ S, s.I.v i g) ≤ 1 ∧
      ∀ g ∈ S, ∀ j, (route w g).last = some j → viable w d j := by
  let S := (small w i).filter fun g => ∀ j, (route w g).last = some j → viable w d j
  let A := S.powerset.filter fun J => (1 / 2 : ℚ) ≤ ∑ g ∈ J, s.I.v i g
  have hS : S ∈ A := by
    rw [viable] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl S),hv⟩
  obtain ⟨J,hJ,minJ⟩ := Finset.exists_min_image A Finset.card ⟨S,hS⟩
  obtain ⟨hJ',hvJ⟩ := Finset.mem_filter.mp hJ
  have hJS := Finset.mem_powerset.mp hJ'
  have hsm : J ⊆ small w i := hJS.trans (Finset.filter_subset _ _)
  refine ⟨J,hsm,hvJ,?_,fun g hg => (Finset.mem_filter.mp (hJS hg)).2⟩
  obtain ⟨g,hg⟩ := J.nonempty_of_ne_empty fun he => by
    rw [he,Finset.sum_empty] at hvJ
    norm_num at hvJ
  have hh : (∑ k ∈ J.erase g, s.I.v i k) < 1 / 2 := by
    by_contra! ge
    have h' : J.erase g ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset g J).trans hJS),ge⟩
    exact (Finset.card_lt_card (Finset.erase_ssubset hg)).not_ge (minJ _ h')
  have hs := w.little i hi g (Finset.mem_filter.mp (hsm hg)).2.1
  have ht : 1 / loss s ≤ 1 / (2 : ℚ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [loss_lower s])
  linarith [Finset.sum_erase_add J (s.I.v i) hg]

/-- Empty initial paths cover initially unmatched small recipients. -/
def initial (i : Agent s) : Route s :=
  match w.head i with
  | none => ⟨[],some i⟩
  | some g => ⟨g :: (route w g).rest, (route w g).last⟩

theorem initial_valid (i : Agent s) (hi : i ∈ s.R) :
    bigTrail s i (initial w i).rest (initial w i).last ∧
    (initial w i).rest.Nodup ∧
    ∀ j, (initial w i).last = some j → w.head j = none := by
  cases hg : w.head i with
  | none =>
    simp [initial,hg,bigTrail]
  | some g =>
    obtain ⟨follow,nd,_,last⟩ := route_valid w g (initial_entrance w hi hg)
    simp only [initial,hg,bigTrail]
    exact ⟨⟨(w.big i g hg).2,follow⟩, nd, fun j hj => (last j hj).1⟩

theorem initial_disjoint {i j : Agent s} (hi : i ∈ s.R) (hj : j ∈ s.R) (hne : i ≠ j) :
    List.Disjoint (initial w i).rest (initial w j).rest := by
  cases hg : w.head i with
  | none => simp [initial,hg]
  | some g =>
    cases hk : w.head j with
    | none => simp [initial,hk]
    | some k =>
      have eg := initial_entrance w hi hg
      have ek := initial_entrance w hj hk
      simp only [initial,hg,hk]
      intro x hx hx'
      have e := disjoint w eg ek ((route_valid w _ eg).2.2.1 x hx)
        ((route_valid w _ ek).2.2.1 x hx')
      subst k
      exact hne (Option.some.inj ((w.big i g hg).1.symm.trans (w.big j g hk).1))

theorem initial_list (S : Finset (Agent s)) (hS : S ⊆ s.R)
    (hs : S.card = (s.R.card + 1)/2) :
    initialSC s (S.toList.map fun i => (i,(initial w i).rest)) := by
  refine ⟨by simp [hs], ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using S.nodup_toList
  · rw [List.flatMap_map, List.nodup_flatMap]
    constructor
    · intro i hi
      exact (initial_valid w i (hS (Finset.mem_toList.mp hi))).2.1
    · exact List.Pairwise.imp_of_mem
        (fun hi hj hne => initial_disjoint w (hS (Finset.mem_toList.mp hi))
          (hS (Finset.mem_toList.mp hj)) hne) S.nodup_toList
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact hS (Finset.mem_toList.mp hi)

theorem roots (h : ¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none) :
    ∃ S ⊆ s.R, S.card = (s.R.card + 1)/2 ∧
      ∀ i ∈ S, ∃ j, (initial w i).last = some j ∧ viable w s.h j := by
  let F (i : Agent s) := (initial w i).last = none
  have hf : (s.R.filter F).card < (s.R.card + 1)/2 := by
    by_contra! hh
    obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq hh
    have hu := hS.trans (Finset.filter_subset _ _)
    apply h
    refine ⟨_,initial_list w S hu hs,?_⟩
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have him := Finset.mem_toList.mp hi
    have he : (initial w i).last = none := (Finset.mem_filter.mp (hS him)).2
    exact he ▸ (initial_valid w i (hu him)).1
  have hn : (s.R.card + 1)/2 ≤ (s.R.filter fun i => ¬ F i).card := by
    have hh : (s.R.filter F).card + (s.R.filter fun i => ¬ F i).card = s.R.card :=
      Finset.card_filter_add_card_filter_not (s := s.R) F
    omega
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq hn
  refine ⟨S,hS.trans (Finset.filter_subset _ _),hs,?_⟩
  intro i hi
  obtain ⟨hi',hf'⟩ := Finset.mem_filter.mp (hS hi)
  cases he : (initial w i).last with
  | none => exact (hf' he).elim
  | some j => exact ⟨j,rfl,viable_all w j ((initial_valid w i hi').2.2 j he)⟩

end SantaClaus.ExchangeTree
