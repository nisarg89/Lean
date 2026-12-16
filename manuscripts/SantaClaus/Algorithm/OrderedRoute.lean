import SantaClaus.Algorithm.ExtractRoot

/-! Read a positive root path in the order its arcs are traversed. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Relation
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {x : RootEdge s → ℚ}
  {i j e : Agent s} {g : Good s} {gs : List (Good s)}

def follows (x : RootEdge s → ℚ) (i : Agent s) : List (Good s) → Agent s → Prop
  | [], e => e = i ∧ x (rootExit s i) = 1
  | g :: gs, e => rootVisitWeight x i g = 1 ∧ ∃ j, s.M g = some j ∧ follows x j gs e

theorem RoundedRoot.le_one (r : RoundedRoot T x) (h : Feasible T) (i : Agent s) :
    (∑ g, rootVisitWeight x i g) + x (rootExit s i) ≤ 1 := by
  have hb (a : RootEdge s) : x a ≤ 1 := by
    rcases r.binary a with he|he <;> simp [he]
  rw [r.agent_eq]
  by_cases hm : ∃ g, s.M g = some i
  · obtain ⟨g,hg⟩ := hm
    have hn : i ∉ s.R := fun hi => s.unmatched _ hi g hg
    rw [r.keep (.inl i) (unused_start h i hn),zero_add,ownerIn,
      Finset.sum_eq_single_of_mem g (Finset.mem_univ g),ite_eq_left hg]
    · exact hb _
    · exact fun k _ hk => ite_eq_right (fun hm => hk (s.single _ k g hm hg))
  · push Not at hm
    simp only [ownerIn,ite_eq_right (hm _),Finset.sum_const_zero,add_zero]
    exact hb _

theorem RoundedRoot.forced (r : RoundedRoot T x) (h : Feasible T) (hv : rootVisitWeight x i g = 1) :
    x (rootExit s i) ≠ 1 ∧ ∀ k, rootVisitWeight x i k = 1 → k = g := by
  have hb := r.le_one h i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g),hv] at hb
  have hn (k : Good s) (_ : k ∈ Finset.univ.erase g) : 0 ≤ rootVisitWeight x i k := r.nonneg _
  have he := r.nonneg (rootExit s i)
  constructor
  · linarith [Finset.sum_nonneg hn]
  · intro k hk
    by_contra hne
    have hl := Finset.single_le_sum hn (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ k⟩)
    linarith

theorem follows.unique (r : RoundedRoot T x) (h : Feasible T) {us : List (Good s)}
    (a : follows x i gs e) (b : follows x i us j) : gs = us := by
  induction gs generalizing i us with
  | nil =>
    cases us with
    | nil => rfl
    | cons g us => exact ((r.forced h b.1).1 a.2).elim
  | cons g gs ih =>
    cases us with
    | nil => exact ((r.forced h a.1).1 b.2).elim
    | cons k us =>
      have he : k = g := (r.forced h a.1).2 _ b.1
      subst k
      obtain ⟨l,hl,ha⟩ := a.2
      obtain ⟨m,hm,hb⟩ := b.2
      have heq : m = l := Option.some.inj (hm.symm.trans hl)
      subst m
      exact congrArg (List.cons g) (ih ha hb)

theorem follows.suffix (a : follows x i gs e) (hg : g ∈ gs) (hm : s.M g = some j) :
    ∃ us, us.length < gs.length ∧ follows x j us e := by
  induction gs generalizing i with
  | nil => simp at hg
  | cons k gs ih =>
    obtain ⟨l,hl,ha⟩ := a.2
    rcases List.mem_cons.mp hg with rfl|hu
    · have heq := Option.some.inj (hl.symm.trans hm)
      subst l
      exact ⟨gs,by simp,ha⟩
    · obtain ⟨us,hs,ht⟩ := ih ha hu
      exact ⟨us,by simp; omega,ht⟩

theorem follows.nodup (r : RoundedRoot T x) (h : Feasible T)
    (a : follows x i gs e) : gs.Nodup := by
  induction gs generalizing i with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨j,hm,ha⟩ := a.2
    refine List.nodup_cons.mpr ⟨?_,ih ha⟩
    intro hg
    obtain ⟨us,hl,ht⟩ := ha.suffix hg hm
    have he : gs = us := ha.unique r h ht
    simp [he] at hl

theorem follows.valid (r : RoundedRoot T x) (h : Feasible T)
    (a : follows x i gs e) : bigTrail s i gs (some e) := by
  induction gs generalizing i with
  | nil => exact congrArg some a.1
  | cons g gs ih =>
    obtain ⟨j,hm,ha⟩ := a.2
    rw [bigTrail,hm]
    refine ⟨?_,ih ha⟩
    by_contra! hn
    exact zero_ne_one ((r.keep (.inr (.inl (i,g))) (unused_small h _ _ hn)).symm.trans a.1)

theorem follows.reach (a : follows x i gs e) :
    ReflTransGen (rootStep x) i e ∧ ∀ g ∈ gs, ∃ j, rootVisitWeight x j g = 1 ∧
      ReflTransGen (rootStep x) i j := by
  induction gs generalizing i with
  | nil =>
    have he : e = i := a.1
    subst e
    exact ⟨.refl,by simp⟩
  | cons g gs ih =>
    obtain ⟨j,hm,ha⟩ := a.2
    have hs : rootStep x i j := ⟨g,a.1,hm⟩
    obtain ⟨hr,hv⟩ := ih ha
    refine ⟨.head hs hr,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hu
    · exact ⟨i,a.1,.refl⟩
    obtain ⟨m,hm,hr⟩ := hv k hu
    exact ⟨m,hm,.head hs hr⟩

theorem RoundedRoot.ordered (r : RoundedRoot T x) (h : Feasible T) (hi : i ∈ starting x) :
    ∃ gs e, follows x i gs e ∧ e ∈ ending x := by
  obtain ⟨hR,hon⟩ := r.start h (Finset.mem_filter.mp hi).2
  have hn (k : Agent s) (_ : k ∈ Finset.univ) : ¬rootStep x k i := by
    rintro ⟨g,_,hm⟩
    exact s.unmatched _ hR g hm
  obtain ⟨_,e,_,_,hr,he,_⟩ := r.trace h _ i (Finset.mem_univ _) hon hn
    (fun _ _ _ _ => Finset.mem_univ _)
  have ht (i : Agent s) (hr : ReflTransGen (rootStep x) i e) : ∃ gs, follows x i gs e := by
    induction hr using ReflTransGen.head_induction_on with
    | refl => exact ⟨[],rfl,he⟩
    | @head i j hij _ ih =>
      obtain ⟨g,hg,hm⟩ := hij
      obtain ⟨gs,hgs⟩ := ih
      exact ⟨g::gs,hg,j,hm,hgs⟩
  obtain ⟨gs,hgs⟩ := ht i hr
  exact ⟨gs,e,hgs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩

end SantaClaus
