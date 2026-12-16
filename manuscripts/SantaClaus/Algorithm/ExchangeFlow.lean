import SantaClaus.Algorithm.ExchangeLP

/-! The exchange LP. Histories store the most recent label first. The root
uses ordinary initial arcs, and other nodes use their small starting copies.
The good-to-owner arcs are determined by the matching. -/
noncomputable section
namespace SantaClaus.ExchangeTree

open Relation
open scoped Classical

abbrev History (s : ExchangeInput) := List (Agent s)

/-- All local variables are rational. An empty path terminates at its start.
The first arc has a separate tail, so the starting copy incurs no load. -/
structure Flow (s : ExchangeInput) where
  mass : ℚ
  first : Agent s → Good s → ℚ
  more : Agent s → Good s → ℚ
  empty : Agent s → ℚ
  stop : Agent s → ℚ

variable {s : ExchangeInput}

def Flow.load (f : Flow s) (g : Good s) := ∑ i, (f.first i g + f.more i g)

def Flow.arrival (f : Flow s) (i : Agent s) :=
  ∑ g, if s.M g = some i then f.load g else 0

def Flow.starts (f : Flow s) (i : Agent s) := f.empty i + ∑ g, f.first i g

def legal (u : History s) (i : Agent s) (g : Good s) : Prop :=
  if u = [] then i ∈ s.R ∧ 1 / loss s ≤ s.I.v i g
  else u.head? = some i ∧ 0 < s.I.v i g ∧ s.I.v i g < 1 / loss s

def Flow.value (f : Flow s) := ∑ i, ∑ g, s.I.v i g * f.first i g

structure Local (u : History s) (f : Flow s) : Prop where
  mass : 0 ≤ f.mass
  initial : ∀ i g, 0 ≤ f.first i g ∧ (¬legal u i g → f.first i g = 0)
  big : ∀ i g, 0 ≤ f.more i g ∧ (s.I.v i g < 1 / loss s → f.more i g = 0)
  empty : ∀ i, 0 ≤ f.empty i ∧ (¬(u = [] ∧ i ∈ s.R) → f.empty i = 0)
  endAt : ∀ i, 0 ≤ f.stop i
  balance : ∀ i, f.stop i + ∑ g, f.more i g = f.empty i + f.arrival i
  source : u = [] → (∀ i, f.starts i ≤ 1) ∧
    (∑ i, f.starts i) = (((s.R.card + 1) / 2 : ℕ) : ℚ) ∧
    (∑ i, f.stop i) = (((s.R.card + 1) / 2 : ℕ) : ℚ)
  budget : u ≠ [] → f.mass / 2 ≤ f.value ∧ f.value ≤ f.mass
  bottom : u.length = s.h → ∀ i, f.stop i = 0

/-- Local quantity plus all descendants through the specified remaining depth. -/
def subtree {α : Type} [Fintype α] (f : List α → ℚ) (u : List α) : ℕ → ℚ
  | 0 => f u
  | d+1 => f u + ∑ j, subtree f (j :: u) d

structure Feasible (T : History s → Flow s) : Prop where
  root : (T []).mass = 1
  localFlow : ∀ u, u.length ≤ s.h → Local u (T u)
  child : ∀ u, u.length < s.h → ∀ i, (T (i :: u)).mass = (T u).stop i
  goods : ∀ u, u.length ≤ s.h → ∀ g,
    subtree (fun v => (T v).load g) u (s.h - u.length) ≤ (T u).mass
  total : ∀ u, u.length ≤ s.h →
    subtree (fun v => if v = [] then 0 else (T v).mass) u (s.h - u.length) ≤
      s.I.n * (T u).mass

def mark (p : Prop) : ℚ := if p then 1 else 0

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> norm_num

theorem sum_mark {α : Type} [Fintype α] (p : α → Prop)
    (hu : ∀ i j, p i → p j → i = j) :
    (∑ i, mark (p i)) = mark (∃ i, p i) := by
  by_cases h : ∃ i, p i
  · rw [mark, ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [mark,hi]
    · intro j _ hj
      exact ite_eq_right (fun h => hj (hu j i h hi))
  · have hn (i : α) : ¬ p i := fun hi => h ⟨i,hi⟩
    simp [mark,hn]

theorem subtree_sum {α β : Type} [Fintype α] [Fintype β]
    (f : β → List α → ℚ) (u : List α) (d : ℕ) :
    subtree (fun v => ∑ i, f i v) u d = ∑ i, subtree (f i) u d := by
  induction d generalizing u with
  | zero => simp only [subtree]
  | succ d ih =>
    simp only [subtree,ih,Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm

theorem subtree_zero {α : Type} [Fintype α] (f : List α → ℚ) (u : List α) (d : ℕ)
    (h : ∀ v, f (v ++ u) = 0) : subtree f u d = 0 := by
  induction d generalizing u with
  | zero => exact h []
  | succ d ih =>
    rw [subtree, show f u = 0 from h [],zero_add]
    exact Finset.sum_eq_zero fun j _ => ih (j :: u) fun v => by
      simpa using h (v ++ [j])

theorem subtree_one {α : Type} [Fintype α] (p : List α → Prop)
    (hu : ∀ u v, p u → p v → u = v) (u : List α) (d : ℕ) :
    subtree (fun v => mark (p v)) u d ≤ 1 := by
  let f := fun v => mark (p v)
  have vanish (v : List α) (n : ℕ) (h : ∀ w, ¬p (w ++ v)) : subtree f v n = 0 :=
    subtree_zero f v n fun w => ite_eq_right (h w)
  induction d generalizing u with
  | zero =>
    rw [subtree, mark]
    split <;> norm_num
  | succ d ih =>
    change subtree f u (d+1) ≤ 1
    rw [subtree]
    by_cases ha : ∃ j v, p (v ++ j :: u)
    · obtain ⟨j,v,hv⟩ := ha
      have hnu : ¬ p u := by
        intro h
        have hl := congrArg List.length (hu _ _ h hv)
        simp only [List.length_append,List.length_cons] at hl
        omega
      rw [show f u = 0 from ite_eq_right hnu,zero_add,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · exact ih _
      · intro k _ hk
        apply vanish
        intro t ht
        have he : (t ++ [k]) ++ u = (v ++ [j]) ++ u := by simpa using hu _ _ ht hv
        have eq := List.append_cancel_right he
        have hlast := congrArg List.getLast? eq
        simp at hlast
        exact hk hlast
    · push Not at ha
      rw [Finset.sum_eq_zero (fun j _ => vanish _ d (ha j)),add_zero]
      unfold f mark
      split <;> norm_num

variable (w : Trimmed s)

/-- At depth t the current node may use h-t further generations. -/
def keep (d : ℕ) (i : Agent s) : Finset (Good s) :=
  if h : w.head i = none ∧ viable w (d+1) i then (retain w d i h.1 h.2).choose else ∅

theorem keep_valid (d : ℕ) (i : Agent s) (hi : w.head i = none) (hv : viable w (d+1) i) :
    keep w d i ⊆ small w i ∧ (1 / 2 : ℚ) ≤ ∑ g ∈ keep w d i, s.I.v i g ∧
      (∑ g ∈ keep w d i, s.I.v i g) ≤ 1 ∧
      ∀ g ∈ keep w d i, ∀ j, (route w g).last = some j → viable w d j := by
  rw [keep,dite_eq_left ⟨hi,hv⟩]
  exact (retain w d i hi hv).choose_spec

theorem keep_small {d : ℕ} {i : Agent s} {g : Good s} (hg : g ∈ keep w d i) :
    w.head i = none ∧ g ∈ small w i := by
  unfold keep at hg
  split at hg
  · next h => exact ⟨h.1,(retain w d i h.1 h.2).choose_spec.1 hg⟩
  · simp at hg

/-- Selected root labels and their certified terminals. -/
structure Roots (S : Finset (Agent s)) : Prop where
  subset : S ⊆ s.R
  size : S.card = (s.R.card + 1) / 2
  exits : ∀ i ∈ S, ∃ j, (initial w i).last = some j ∧ viable w s.h j

variable (S : Finset (Agent s))

def startsAt (u : History s) (i : Agent s) (g : Good s) : Prop :=
  if u = [] then i ∈ S ∧ w.head i = some g
  else u.head? = some i ∧ g ∈ keep w (s.h - u.length) i

def stays (u : History s) (i : Agent s) : Prop := u = [] ∧ i ∈ S ∧ w.head i = none

def reaches (u : History s) (g : Good s) : Prop :=
  ∃ i k, startsAt w S u i k ∧ ReflTransGen (step w) k g

def owner (u : History s) (i : Agent s) : Prop :=
  ∃ g, reaches w S u g ∧ s.M g = some i

def endsAt (u : History s) (j : Agent s) : Prop :=
  stays w S u j ∨ ∃ i g, startsAt w S u i g ∧ (route w g).last = some j

def live : History s → Prop
  | [] => True
  | i :: u => live u ∧ endsAt w S u i

def onward (u : History s) (i : Agent s) (g : Good s) : Prop :=
  owner w S u i ∧ w.head i = some g

def plan (u : History s) : Flow s where
  mass := mark (live w S u)
  first i g := mark (live w S u ∧ startsAt w S u i g)
  more i g := mark (live w S u ∧ onward w S u i g)
  empty i := mark (live w S u ∧ stays w S u i)
  stop i := mark (live w S (i :: u))

theorem starts_valid (h : Roots w S) {u : History s} {i : Agent s} {g : Good s}
    (a : startsAt w S u i g) : legal u i g ∧ w.a g = some i ∧ entrance w g := by
  unfold startsAt at a
  unfold legal
  split at a
  · next e =>
    rw [ite_eq_left e]
    obtain ⟨ha,hb⟩ := w.big i g a.2
    exact ⟨⟨h.subset a.1,hb⟩, ha, initial_entrance w (h.subset a.1) a.2⟩
  · next e =>
    rw [ite_eq_right e]
    obtain ⟨hi,hg⟩ := keep_small w a.2
    obtain ⟨ha,hv⟩ := (Finset.mem_filter.mp hg).2
    exact ⟨⟨a.1,hv,w.little i hi g ha⟩,ha,small_entrance w hi hg⟩

theorem starts_origin {u v : History s} {i j : Agent s} {g : Good s}
    (h : Roots w S) (a : startsAt w S u i g) (b : startsAt w S v j g) :
    i = j ∧ u.head? = v.head? := by
  obtain ⟨hu,ha,_⟩ := starts_valid w S h a
  obtain ⟨hv,hb,_⟩ := starts_valid w S h b
  have e := Option.some.inj (ha.symm.trans hb)
  subst j
  refine ⟨rfl,?_⟩
  unfold legal at hu hv
  split at hu <;> split at hv
  · simp_all
  · exact (hv.2.2.not_ge hu.2).elim
  · exact (hu.2.2.not_ge hv.2).elim
  · exact hu.1.trans hv.1.symm

theorem ends_origin (h : Roots w S) {u v : History s} {i : Agent s}
    (a : endsAt w S u i) (b : endsAt w S v i) : u.head? = v.head? := by
  have forbidden {p : History s} {j : Agent s} {g : Good s}
      (hi : i ∈ S) (hg : startsAt w S p j g) (hl : (route w g).last = some i) : False := by
    obtain ⟨_,k,_,hk⟩ := (route_valid w g (starts_valid w S h hg).2.2).2.2.2 i hl
    exact s.unmatched i (h.subset hi) k hk
  rcases a with ⟨rfl,h₁,_⟩|⟨j,g,hg,ha⟩ <;>
    rcases b with ⟨rfl,h₂,_⟩|⟨l,k,hk,hb⟩
  · rfl
  · exact (forbidden h₁ hk hb).elim
  · exact (forbidden h₂ hg ha).elim
  · have e := last_unique w (starts_valid w S h hg).2.2 (starts_valid w S h hk).2.2 ha hb
    subst k
    exact (starts_origin w S h hg hk).2

theorem live_unique (h : Roots w S) (u v : History s)
    (hu : live w S u) (hv : live w S v) (he : u.head? = v.head?) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons i u ih =>
    cases v with
    | nil => simp at he
    | cons j v =>
      have e : i = j := Option.some.inj he
      subst j
      rw [live] at hu hv
      rw [ih v hu.1 hv.1 (ends_origin w S h hu.2 hv.2)]

theorem live_viable (h : Roots w S) (i : Agent s) (u : History s)
    (hu : live w S (i :: u)) (hd : u.length ≤ s.h) :
    w.head i = none ∧ viable w (s.h - u.length) i := by
  induction u generalizing i with
  | nil =>
    rw [live] at hu
    rcases hu.2 with ⟨_,hi,hn⟩|⟨j,g,hg,hg'⟩
    · exact ⟨hn,by simpa using viable_all w i hn⟩
    · rw [startsAt,ite_eq_left rfl] at hg
      have he := (initial_valid w j (h.subset hg.1)).2.2 i
      have hi := he (by simp [initial,hg.2,hg'])
      exact ⟨hi,by simpa using viable_all w i hi⟩
  | cons j u ih =>
    rw [live] at hu
    obtain ⟨hj,hv⟩ := ih j hu.1 (by simp at hd; omega)
    have he : s.h - u.length = s.h - (j :: u).length + 1 := by simp at hd ⊢; omega
    rw [he] at hv
    rcases hu.2 with ⟨e,_⟩|⟨l,g,hg,hg'⟩
    · contradiction
    · rw [startsAt,ite_eq_right (by simp)] at hg
      have e : j = l := Option.some.inj hg.1
      subst l
      have eh := (starts_valid w S h (u := j :: u) (i := j) (g := g)
        (by rw [startsAt,ite_eq_right (by simp)]; exact hg)).2.2
      exact ⟨((route_valid w g eh).2.2.2 i hg').1,
        (keep_valid w _ j hj hv).2.2.2 g hg.2 i hg'⟩

theorem free_last {i : Agent s} {xs : List (Good s)} (h : bigTrail s i xs none) :
    ∃ g ∈ xs, s.M g = none := by
  induction xs generalizing i with
  | nil => simp [bigTrail] at h
  | cons g xs ih =>
    rw [bigTrail] at h
    cases hm : s.M g with
    | none => exact ⟨g,by simp,hm⟩
    | some j =>
      rw [hm] at h
      obtain ⟨k,hk,h⟩ := ih (i := j) h.2
      exact ⟨k,List.mem_cons_of_mem _ hk,h⟩

theorem route_terminal {g : Good s} (hg : entrance w g) :
    ∃ k, ReflTransGen (step w) g k ∧ s.M k = (route w g).last ∧ ∀ j, ¬step w k j := by
  obtain ⟨hf,_,hr,hl⟩ := route_valid w g hg
  cases he : (route w g).last with
  | none =>
    have hfree : ∃ k ∈ g :: (route w g).rest, s.M k = none := by
      cases hm : s.M g with
      | none => exact ⟨g,by simp,hm⟩
      | some i =>
        rw [hm,he] at hf
        obtain ⟨k,hk,h⟩ := free_last (i := i) hf
        exact ⟨k,List.mem_cons_of_mem _ hk,h⟩
    obtain ⟨k,hk,h⟩ := hfree
    refine ⟨k,hr k hk,h,?_⟩
    rintro j ⟨i,hi,_⟩
    rw [h] at hi
    contradiction
  | some i =>
    obtain ⟨hn,k,hk,hm⟩ := hl i he
    refine ⟨k,hr k hk,hm,?_⟩
    rintro j ⟨l,hl,hj⟩
    have e := Option.some.inj (hm.symm.trans hl)
    subst l
    rw [hn] at hj
    contradiction

theorem route_stop {g : Good s} (hg : entrance w g) {k : Good s}
    (hk : ReflTransGen (step w) g k) {i : Agent s}
    (hi : s.M k = some i) (hn : w.head i = none) : (route w g).last = some i := by
  obtain ⟨l,hl,he,hnl⟩ := route_terminal w hg
  have hu : Relator.RightUnique (step w) := by
    rintro x y z ⟨a,ha,hy⟩ ⟨b,hb,hz⟩
    have e := Option.some.inj (ha.symm.trans hb)
    subst b
    exact Option.some.inj (hy.symm.trans hz)
  have eq : k = l := by
    rcases ReflTransGen.total_of_right_unique hu hk hl with h|h
    · rcases h.cases_head with e|⟨r,⟨j,hj,hr⟩,_⟩
      · exact e
      · have e := Option.some.inj (hi.symm.trans hj)
        subst j
        rw [hn] at hr
        contradiction
    · rcases h.cases_head with e|⟨r,hr,_⟩
      · exact e.symm
      · exact (hnl r hr).elim
  exact he.symm.trans ((congrArg s.M eq.symm).trans hi)

theorem stop_exact (h : Roots w S) (u : History s) (i : Agent s) :
    endsAt w S u i ↔ stays w S u i ∨ owner w S u i ∧ w.head i = none := by
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,g,hg,hl⟩
    obtain ⟨_,_,hr,ht⟩ := route_valid w g (starts_valid w S h hg).2.2
    obtain ⟨hn,k,hk,hm⟩ := ht i hl
    exact ⟨⟨k,⟨j,g,hg,hr k hk⟩,hm⟩,hn⟩
  · rintro ⟨⟨k,⟨j,g,hg,hr⟩,hm⟩,hn⟩
    exact ⟨j,g,hg,route_stop w (starts_valid w S h hg).2.2 hr hm hn⟩

theorem reaches_iff (u : History s) (g : Good s) :
    reaches w S u g ↔ (∃ i, startsAt w S u i g) ∨ (∃ i, onward w S u i g) := by
  constructor
  · rintro ⟨i,k,hk,hr⟩
    rcases hr.cases_tail with e|⟨l,hl,j,hj,hg⟩
    · exact Or.inl ⟨i,e.symm ▸ hk⟩
    · exact Or.inr ⟨j,⟨l,⟨i,k,hk,hl⟩,hj⟩,hg⟩
  · rintro (⟨i,hi⟩|⟨j,⟨k,⟨i,l,hl,hr⟩,hk⟩,hg⟩)
    · exact ⟨i,g,hi,.refl⟩
    · exact ⟨i,l,hl,hr.tail ⟨j,hk,hg⟩⟩

theorem reaches_unique (h : Roots w S) (u v : History s) (g : Good s)
    (hu : live w S u ∧ reaches w S u g) (hv : live w S v ∧ reaches w S v g) :
    u = v := by
  obtain ⟨hu,i,k,hk,hr⟩ := hu
  obtain ⟨hv,j,l,hl,hr'⟩ := hv
  have e := disjoint w (starts_valid w S h hk).2.2 (starts_valid w S h hl).2.2 hr hr'
  subst l
  exact live_unique w S h u v hu hv (starts_origin w S h hk hl).2

theorem load_exact (h : Roots w S) (u : History s) (g : Good s) :
    (plan w S u).load g = mark (live w S u ∧ reaches w S u g) := by
  have uniq (i j : Agent s) (a : live w S u ∧ startsAt w S u i g)
      (b : live w S u ∧ startsAt w S u j g) : i = j :=
    (starts_origin w S h a.2 b.2).1
  have uniq' (i j : Agent s) (a : live w S u ∧ onward w S u i g)
      (b : live w S u ∧ onward w S u j g) : i = j :=
    Option.some.inj ((w.big i g a.2.2).1.symm.trans (w.big j g b.2.2).1)
  simp only [Flow.load,plan,Finset.sum_add_distrib]
  rw [sum_mark _ uniq,sum_mark _ uniq',reaches_iff]
  by_cases l : live w S u
  · simp only [l,true_and]
    by_cases a : ∃ i, startsAt w S u i g
    · have nb : ¬∃ i, onward w S u i g := by
        obtain ⟨i,hi⟩ := a
        rintro ⟨j,⟨k,_,hk⟩,hj⟩
        exact (starts_valid w S h hi).2.2 k ⟨j,hk,hj⟩
      simp [mark,a,nb]
    · simp [mark,a]
  · simp [mark,l]

theorem arrival_exact (h : Roots w S) (u : History s) (i : Agent s) :
    (plan w S u).arrival i = mark (live w S u ∧ owner w S u i) := by
  let p (g : Good s) := s.M g = some i ∧ live w S u ∧ reaches w S u g
  have he (g : Good s) :
      (if s.M g = some i then (plan w S u).load g else 0) = mark (p g) := by
    rw [load_exact w S h]
    by_cases a : s.M g = some i <;> simp [p,mark,a]
  unfold Flow.arrival
  simp_rw [he]
  rw [sum_mark _ (fun g k a b => s.single i g k a.1 b.1)]
  apply congrArg mark
  unfold p owner
  exact propext (by aesop)

theorem balance (h : Roots w S) (u : History s) (i : Agent s) :
    (plan w S u).stop i + ∑ g, (plan w S u).more i g =
      (plan w S u).empty i + (plan w S u).arrival i := by
  have hu (g k : Good s) (a : live w S u ∧ onward w S u i g)
      (b : live w S u ∧ onward w S u i k) : g = k := Option.some.inj (a.2.2.symm.trans b.2.2)
  rw [arrival_exact w S h]
  simp only [plan]
  rw [sum_mark _ hu,live,stop_exact w S h]
  have hx : stays w S u i → ¬owner w S u i := by
    rintro ⟨_,hi,_⟩ ⟨g,_,hg⟩
    exact s.unmatched i (h.subset hi) g hg
  by_cases hl : live w S u
  · by_cases hs : stays w S u i
    · simp [mark,hl,hs,hx hs,onward]
    · cases hh : w.head i <;> simp [mark,hl,hs,hh,onward]
  · simp [mark,hl]

theorem mark_card : (∑ i, mark (i ∈ S)) = (S.card : ℚ) := by
  calc
    _ = ∑ i ∈ S, mark (i ∈ S) := (Finset.sum_subset (Finset.subset_univ S)
        (fun i _ hi => ite_eq_right hi)).symm
    _ = ∑ _i ∈ S, (1 : ℚ) := Finset.sum_congr rfl fun i hi => ite_eq_left hi
    _ = _ := by simp

theorem root_starts (i : Agent s) :
    (plan w S []).starts i = mark (i ∈ S) := by
  have hu (g k : Good s) (a : live w S [] ∧ startsAt w S [] i g)
      (b : live w S [] ∧ startsAt w S [] i k) : g = k := by
    simp only [startsAt,ite_true] at a b
    exact Option.some.inj (a.2.2.symm.trans b.2.2)
  simp only [Flow.starts,plan]
  rw [sum_mark _ hu]
  cases hh : w.head i <;> simp [mark,live,stays,startsAt,hh]

theorem initial_exit (i : Agent s) :
    endsAt w S [] i ↔ ∃ j ∈ S, (initial w j).last = some i := by
  constructor
  · rintro (⟨_,hi,hn⟩|⟨j,g,hg,hl⟩)
    · exact ⟨i,hi,by simp [initial,hn]⟩
    · rw [startsAt,ite_eq_left rfl] at hg
      exact ⟨j,hg.1,by simp [initial,hg.2,hl]⟩
  · rintro ⟨j,hj,he⟩
    cases hh : w.head j with
    | none =>
      simp [initial,hh] at he
      subst i
      exact Or.inl ⟨rfl,hj,hh⟩
    | some g =>
      exact Or.inr ⟨j,g,by simp [startsAt,hj,hh],by simpa [initial,hh] using he⟩

theorem initial_unique (h : Roots w S) {i j k : Agent s} (hj : j ∈ S) (hk : k ∈ S)
    (a : (initial w j).last = some i) (b : (initial w k).last = some i) : j = k := by
  have contra {x y : Agent s} (hx : x ∈ S) (hy : y ∈ S)
      (a : (initial w x).last = some i) (b : (initial w y).last = some i)
      (he : w.head x = none) : x = y := by
    simp [initial,he] at a
    subst i
    cases hg : w.head y with
    | none =>
      simp [initial,hg] at b
      exact b.symm
    | some g =>
      have e : (route w g).last = some x := by simpa [initial,hg] using b
      obtain ⟨_,k,_,hk⟩ := (route_valid w g (initial_entrance w (h.subset hy) hg)).2.2.2 x e
      exact (s.unmatched x (h.subset hx) k hk).elim
  cases hj' : w.head j with
  | none => exact contra hj hk a b hj'
  | some g =>
    cases hk' : w.head k with
    | none => exact (contra hk hj b a hk').symm
    | some l =>
      have e := last_unique w (initial_entrance w (h.subset hj) hj')
        (initial_entrance w (h.subset hk) hk') (i := i)
        (by simpa [initial,hj'] using a) (by simpa [initial,hk'] using b)
      subst l
      exact Option.some.inj ((w.big j g hj').1.symm.trans (w.big k g hk').1)

theorem root_stop (h : Roots w S) :
    (∑ i, (plan w S []).stop i) = (S.card : ℚ) := by
  let p := fun i j : Agent s => j ∈ S ∧ (initial w j).last = some i
  have hrow (i : Agent s) : (plan w S []).stop i = ∑ j, mark (p i j) := by
    rw [sum_mark _ (fun j k a b => initial_unique w S h a.1 b.1 a.2 b.2)]
    simp only [plan,live,true_and,initial_exit,p]
  have hcol (j : Agent s) : (∑ i, mark (p i j)) = mark (j ∈ S) := by
    rw [sum_mark _ (fun i k a b => Option.some.inj (a.2.symm.trans b.2))]
    apply congrArg mark
    apply propext
    constructor
    · rintro ⟨_,hj,_⟩
      exact hj
    · intro hj
      obtain ⟨i,he,_⟩ := h.exits _ hj
      exact ⟨i,hj,he⟩
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp_rw [hcol]
  exact mark_card S

theorem node_value (i : Agent s) (u : History s) (hu : live w S (i :: u)) :
    (plan w S (i :: u)).value =
      ∑ g ∈ keep w (s.h - (i :: u).length) i, s.I.v i g := by
  rw [Flow.value,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · let K := keep w (s.h - (i :: u).length) i
    have e : K = Finset.univ.filter fun g => g ∈ K := by ext; simp
    change _ = ∑ g ∈ K, s.I.v i g
    rw [e, Finset.sum_filter]
    simp [plan,mark,startsAt,hu,K]
  · intro j _ hji
    simp [plan,mark,startsAt,hji.symm]

theorem inactive {u : History s} (hu : ¬live w S u) (v : History s) :
    ¬live w S (v ++ u) := by
  induction v with
  | nil => exact hu
  | cons i v ih =>
    rw [List.cons_append,live]
    exact fun h => ih h.1

theorem total_bound (h : Roots w S) (u : History s) (d : ℕ) :
    subtree (fun v => if v = [] then 0 else (plan w S v).mass) u d ≤
      s.I.n * (plan w S u).mass := by
  by_cases hu : live w S u
  · let f (i : Agent s) (v : History s) := mark (live w S v ∧ v.head? = some i)
    have hpoint (v : History s) :
        (if v = [] then (0 : ℚ) else (plan w S v).mass) = ∑ i, f i v := by
      cases v with
      | nil => simp [f,mark]
      | cons j v =>
        by_cases a : live w S (j :: v) <;> simp [f,mark,a,plan]
    simp_rw [hpoint]
    rw [subtree_sum]
    have hb (i : Agent s) : subtree (f i) u d ≤ 1 := by
      apply subtree_one
      intro a b ha hb
      exact live_unique w S h a b ha.1 hb.1 (ha.2.trans hb.2.symm)
    calc
      _ ≤ ∑ _i : Agent s, (1 : ℚ) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp [Agent,plan,mark,hu]
  · rw [subtree_zero _ _ _ (fun v => by simp [plan,mark,inactive w S hu v])]
    simp [plan,mark,hu]

theorem load_bound (h : Roots w S) (u : History s) (d : ℕ) (g : Good s) :
    subtree (fun v => (plan w S v).load g) u d ≤ (plan w S u).mass := by
  simp_rw [load_exact w S h]
  by_cases hu : live w S u
  · rw [show (plan w S u).mass = 1 from ite_eq_left hu]
    apply subtree_one
    exact fun a b => reaches_unique w S h a b g
  · rw [subtree_zero _ _ _ (fun v => by simp [mark,inactive w S hu v])]
    exact mark_nonneg _

theorem local_valid (h : Roots w S) (u : History s) (hu : u.length ≤ s.h) :
    Local u (plan w S u) := by
  refine ⟨mark_nonneg _,?_,?_,?_,fun _ => mark_nonneg _,balance w S h u,?_,?_,?_⟩
  · intro i g
    refine ⟨mark_nonneg _,fun hn => ?_⟩
    unfold plan mark
    exact ite_eq_right (fun a => hn (starts_valid w S h a.2).1)
  · intro i g
    refine ⟨mark_nonneg _,fun hn => ?_⟩
    unfold plan mark
    exact ite_eq_right (fun a => hn.not_ge (w.big i g a.2.2).2)
  · intro i
    refine ⟨mark_nonneg _,fun hn => ?_⟩
    unfold plan mark
    exact ite_eq_right (fun a => hn ⟨a.2.1,h.subset a.2.2.1⟩)
  · rintro rfl
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [root_starts,mark]
      split <;> norm_num
    · simp_rw [root_starts]
      rw [← h.size]
      exact mark_card S
    · rw [root_stop w S h,h.size]
  · intro ne
    cases u with
    | nil => contradiction
    | cons i v =>
      by_cases hv : live w S (i :: v)
      · obtain ⟨hi,ha⟩ := live_viable w S h i v hv (by simp at hu; omega)
        have hd : s.h - v.length = s.h - (i :: v).length + 1 := by simp at hu ⊢; omega
        rw [hd] at ha
        obtain ⟨_,hl,hr,_⟩ := keep_valid w _ i hi ha
        rw [node_value w S i v hv,show (plan w S (i :: v)).mass = 1 from ite_eq_left hv]
        exact ⟨hl,hr⟩
      · simp [Flow.value,plan,mark,hv]
  · intro hd i
    have nh : ¬live w S (i :: u) := by
      intro hv
      have hx := (live_viable w S h i u hv hu).2
      simp [hd,viable] at hx
    exact ite_eq_right nh

theorem plan_valid (h : Roots w S) : Feasible (plan w S) := by
  refine ⟨?_,local_valid w S h,fun _ _ _ => rfl,?_,?_⟩
  · simp [plan,mark,live]
  · exact fun u _ g => load_bound w S h u _ g
  · exact fun u _ => total_bound w S h u _

-- uses: trim roots plan_valid
theorem tree_feasible (s : ExchangeInput) (ha : 1 ≤ opt s.I)
    (hn : ¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none) :
    ∃ T : History s → Flow s, Feasible T := by
  obtain ⟨a⟩ := trim s ha
  obtain ⟨R,hr,hsize,hvalid⟩ := roots a hn
  exact ⟨plan a R,plan_valid a R ⟨hr,hsize,hvalid⟩⟩

end SantaClaus.ExchangeTree
