import Algorithms.SC.Steiner
import Algorithms.SC.Layered

/-! Private directed paths replace weighted arcs. The label equivalence is
an explicit input so the size and cost proofs work for any implementation
of the vertex enumeration. -/
noncomputable section
namespace SantaClaus
open Sum Relation

/-- Each arc receives one unit of length in addition to its scaled cost. -/
structure PricedDAG (V : Type) where
  root : V
  edge : V → V → Prop
  level : V → ℕ
  rises : ∀ x y, edge x y → level x < level y
  terminal : Set V
  positive : terminal.Nonempty
  reachable : ∀ x ∈ terminal, ReflTransGen edge root x
  price : V → V → ℕ

namespace PricedDAG
variable {V : Type} (G : PricedDAG V)
abbrev Arc := {a : V × V // G.edge a.1 a.2}

def cost (e : G.Arc) : ℕ := G.price e.1.1 e.1.2

abbrev Vertex := V ⊕ (Σ e : G.Arc, Fin (G.cost e))

def start (e : G.Arc) : Fin (G.cost e + 1) → G.Vertex :=
  Fin.cases (inl e.1.1) (fun i => inr ⟨e,i⟩)

def finish (e : G.Arc) : Fin (G.cost e + 1) → G.Vertex :=
  Fin.lastCases (inl e.1.2) (fun i => inr ⟨e,i⟩)

def rank : G.Vertex → ℕ ×ₗ ℕ
  | inl v => toLex (G.level v,0)
  | inr ⟨e,i⟩ => toLex (G.level e.1.1,i.val+1)

def route (S : Finset G.Arc) (x y : V) : Prop :=
  ∃ e ∈ S, e.1 = (x,y)

def connects (S : Finset G.Arc) : Prop :=
  ∀ t ∈ G.terminal, ReflTransGen (G.route S) G.root t

variable {M : ℕ} (label : G.Vertex ≃ Fin M)

def step (e : G.Arc) (i : Fin (G.cost e + 1)) :=
  (label (G.start e i), label (G.finish e i))

def lift (S : Finset G.Arc) : Finset (Fin M × Fin M) :=
  S.biUnion fun e => Finset.univ.image (G.step label e)

variable [Finite V]

def arcs : Finset G.Arc := (Set.finite_univ).toFinset

def terminals : Finset (Fin M) :=
  G.terminal.toFinite.toFinset.image fun v => label (inl v)

open Classical in
def project (B : Finset (Fin M × Fin M)) : Finset G.Arc :=
  G.arcs.filter fun e => ∀ i, G.step label e i ∈ B

private theorem all_arcs (e : G.Arc) : e ∈ G.arcs := by
  simp [arcs]

omit [Finite V] in
private theorem mem_lift (S : Finset G.Arc) (p : Fin M × Fin M) :
    p ∈ G.lift label S ↔ ∃ e ∈ S, ∃ i, G.step label e i = p := by
  simp [lift]

omit [Finite V] in
private theorem step_rises (e : G.Arc) (i : Fin (G.cost e+1)) :
    G.rank (G.start e i) < G.rank (G.finish e i) := by
  have st (j : Fin (G.cost e+1)) :
      G.rank (G.start e j) = toLex (G.level e.1.1,j.val) := by
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [start, rank]
  rw [st]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [finish, Fin.lastCases_last, rank]
    exact Prod.Lex.left _ _ (G.rises _ _ e.2)
  · simp only [finish, Fin.lastCases_castSucc, rank]
    exact Prod.Lex.right _ (Nat.lt_succ_self k.val)

private theorem acyclic (v : Fin M) :
    ¬ TransGen (fun i j => (i,j) ∈ G.lift label G.arcs) v v := by
  have lt (x y) (h : (x,y) ∈ G.lift label G.arcs) :
      G.rank (label.symm x) < G.rank (label.symm y) := by
    obtain ⟨e, _, i, hi⟩ := (G.mem_lift label _ _).mp h
    have hx : label (G.start e i) = x := congrArg Prod.fst hi
    have hy : label (G.finish e i) = y := congrArg Prod.snd hi
    subst x
    subst y
    simpa only [Equiv.symm_apply_apply] using G.step_rises e i
  have path (x y) (h : TransGen (fun i j => (i,j) ∈ G.lift label G.arcs) x y) :
      G.rank (label.symm x) < G.rank (label.symm y) := by
    induction h with
    | single h => exact lt _ _ h
    | tail _ h ih => exact ih.trans (lt _ _ h)
  intro h
  exact (lt_irrefl _) (path _ _ h)

omit [Finite V] in
private theorem lift_path (S : Finset G.Arc) (e : G.Arc) (he : e ∈ S) :
    ReflTransGen (fun x y => (x,y) ∈ G.lift label S)
      (label (inl e.1.1)) (label (inl e.1.2)) := by
  have all (i : Fin (G.cost e + 1)) :
      ReflTransGen (fun x y => (x,y) ∈ G.lift label S)
        (label (inl e.1.1)) (label (G.finish e i)) := by
    induction i using Fin.induction with
    | zero =>
      apply ReflTransGen.single
      exact (G.mem_lift label _ _).mpr ⟨e, he, 0, by simp [step, start]⟩
    | succ j ih =>
      apply ih.tail
      exact (G.mem_lift label _ _).mpr ⟨e, he, j.succ, by simp [step, start, finish]⟩
  simpa [finish] using all (Fin.last (G.cost e))

omit [Finite V] in
private theorem lift_reachable (S : Finset G.Arc) (x : V)
    (h : ReflTransGen (G.route S) G.root x) :
    ReflTransGen (fun a b => (a,b) ∈ G.lift label S)
      (label (inl G.root)) (label (inl x)) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e, he, eq⟩ := h
    have hp := G.lift_path label S e he
    rw [eq] at hp
    exact ih.trans hp

private theorem original (x : V) (h : ReflTransGen G.edge G.root x) :
    ReflTransGen (G.route G.arcs) G.root x := by
  induction h with
  | refl => exact .refl
  | @tail x y _ h ih =>
    exact ih.tail ⟨⟨(x,y), h⟩, G.all_arcs _, rfl⟩

abbrev unitInput : DSTInput where
  M := M
  root := label (inl G.root)
  terminals := G.terminals label
  arcs := G.lift label G.arcs
  dag := G.acyclic label
  positive := by
    obtain ⟨x, hx⟩ := G.positive
    exact ⟨label (inl x), Finset.mem_image.mpr ⟨x, by simpa using hx, rfl⟩⟩
  reachable := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact G.lift_reachable label G.arcs x
      (G.original x (G.reachable x (by simpa using hx)))

/-- Partial paths ending at private vertices retain the paid prefix. -/
def progress (B : Finset (Fin M × Fin M)) : G.Vertex → Prop
  | inl v => ReflTransGen (G.route (G.project label B)) G.root v
  | inr ⟨e,i⟩ => ReflTransGen (G.route (G.project label B)) G.root e.1.1 ∧
      ∀ j : Fin (G.cost e+1), j.val ≤ i.val → G.step label e j ∈ B

private theorem advance (B : Finset (Fin M × Fin M)) (e : G.Arc) (i : Fin (G.cost e+1))
    (h : G.progress label B (G.start e i)) (hstep : G.step label e i ∈ B) :
    G.progress label B (G.finish e i) := by
  have earlier (k : Fin (G.cost e+1)) :
      G.progress label B (G.start e k) →
      ReflTransGen (G.route (G.project label B)) G.root e.1.1 ∧
        ∀ j : Fin (G.cost e+1), j.val < k.val → G.step label e j ∈ B := by
    refine Fin.cases ?_ (fun a => ?_) k
    · intro hx
      simp only [start, Fin.cases_zero, progress] at hx
      exact ⟨hx, by simp⟩
    · intro hx
      simp only [start, Fin.cases_succ, progress] at hx
      exact ⟨hx.1, fun j hj => hx.2 j (Nat.le_of_lt_succ hj)⟩
  obtain ⟨src, hp⟩ := earlier i h
  have paid (j : Fin (G.cost e+1)) (hj : j.val ≤ i.val) : G.step label e j ∈ B := by
    rcases hj.eq_or_lt with e' | lt
    · exact (Fin.ext e' : j = i).symm ▸ hstep
    · exact hp j lt
  have done (k : Fin (G.cost e+1)) :
      (∀ j : Fin (G.cost e+1), j.val ≤ k.val → G.step label e j ∈ B) →
        G.progress label B (G.finish e k) := by
    refine Fin.lastCases ?_ (fun a => ?_) k
    · intro hfull
      simp only [finish, Fin.lastCases_last, progress]
      have selected : e ∈ G.project label B := by
        classical
        exact Finset.mem_filter.mpr ⟨G.all_arcs e, fun j => hfull j (Nat.le_of_lt_succ j.isLt)⟩
      exact src.tail ⟨e, selected, rfl⟩
    · intro hpart
      simp only [finish, Fin.lastCases_castSucc, progress]
      exact ⟨src, hpart⟩
  exact done i paid

private theorem progress_of_reach (B : Finset (Fin M × Fin M))
    (hb : B ⊆ G.lift label G.arcs) (v : Fin M)
    (hv : ReflTransGen (fun x y => (x,y) ∈ B) (label (inl G.root)) v) :
    G.progress label B (label.symm v) := by
  induction hv with
  | refl =>
    rw [Equiv.symm_apply_apply]
    exact (ReflTransGen.refl : ReflTransGen (G.route (G.project label B)) G.root G.root)
  | @tail x y _ h ih =>
    obtain ⟨e, _, i, hi⟩ := (G.mem_lift label _ _).mp (hb h)
    have hx : label (G.start e i) = x := congrArg Prod.fst hi
    have hy : label (G.finish e i) = y := congrArg Prod.snd hi
    subst x
    subst y
    rw [Equiv.symm_apply_apply] at ih ⊢
    exact G.advance label B e i ih h

private theorem project_cost (B : Finset (Fin M × Fin M)) :
    ∑ e ∈ G.project label B, G.cost e ≤ B.card := by
  classical
  let part (e : G.Arc) := Finset.univ.image fun i : Fin (G.cost e) => G.step label e i.castSucc
  have same {e f : G.Arc} {i : Fin (G.cost e)} {j : Fin (G.cost f)}
      (h : G.step label e i.castSucc = G.step label f j.castSucc) :
      (⟨e,i⟩ : Σ a, Fin (G.cost a)) = ⟨f,j⟩ := by
    have ht := congrArg Prod.snd h
    simp only [step, finish, Fin.lastCases_castSucc] at ht
    exact Sum.inr.inj (label.injective ht)
  have card (e : G.Arc) : (part e).card = G.cost e := by
    have inj : Function.Injective (fun i : Fin (G.cost e) => G.step label e i.castSucc) := by
      intro i j h
      exact eq_of_heq (Sigma.mk.inj (same h)).2
    unfold part
    rw [Finset.card_image_of_injective _ inj]
    simp
  have unique : (G.project label B : Set G.Arc).PairwiseDisjoint part := by
    intro e _ f _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p he hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hf
    exact hne (congrArg Sigma.fst (same eq.symm))
  calc
    _ = ∑ e ∈ G.project label B, (part e).card := by simp only [card]
    _ = ((G.project label B).biUnion part).card := (Finset.card_biUnion unique).symm
    _ ≤ B.card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp he).2 i.castSucc

omit [Finite V] in
private theorem lift_cost (S : Finset G.Arc) :
    (G.lift label S).card ≤ S.card + ∑ e ∈ S, G.cost e := by
  unfold lift
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ e ∈ S, (1 + G.cost e) := by
      apply Finset.sum_le_sum
      intro e _
      exact Finset.card_image_le.trans (by simp [Nat.add_comm])
    _ = _ := by simp [Finset.sum_add_distrib]

end PricedDAG

variable {V : Type} [Finite V] (G : PricedDAG V) {M : ℕ} (label : G.Vertex ≃ Fin M)

theorem subdivisionSize :
    dstSize .vertices (G.unitInput label) = Nat.card V + ∑ e ∈ G.arcs, G.cost e ∧
    dstSize .terminals (G.unitInput label) = G.terminal.ncard := by
  classical
  let _ := Fintype.ofFinite G.Arc
  constructor
  · have hall : G.arcs = Finset.univ := by ext e; simp [PricedDAG.arcs]
    change M = Nat.card V + ∑ e ∈ G.arcs, G.cost e
    rw [hall, ← Nat.card_fin M, ← Nat.card_congr label]
    unfold PricedDAG.Vertex
    rw [Nat.card_sum, Nat.card_sigma]
    simp
  · change (G.terminals label).card = G.terminal.ncard
    have inj : Function.Injective (fun v : V => label (inl v)) := by
      intro a b h
      exact Sum.inl.inj (label.injective h)
    unfold PricedDAG.terminals
    rw [Finset.card_image_of_injective _ inj, Set.ncard_eq_toFinset_card]

theorem subdivisionLift (S : Finset G.Arc) (h : G.connects S) :
    spans (G.unitInput label) (G.lift label S) ∧
      (G.lift label S).card ≤ S.card + ∑ e ∈ S, G.cost e := by
  refine ⟨⟨?_, ?_⟩, G.lift_cost label S⟩
  · intro p hp
    obtain ⟨e, _, i, hi⟩ := (G.mem_lift label S p).mp hp
    exact (G.mem_lift label G.arcs p).mpr ⟨e, G.all_arcs e, i, hi⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact G.lift_reachable label S v (h v (by simpa using hv))

theorem subdivisionProject (B : ArcSet (G.unitInput label))
    (h : spans (G.unitInput label) B) :
    G.connects (G.project label B) ∧ ∑ e ∈ G.project label B, G.cost e ≤ B.card := by
  refine ⟨?_, G.project_cost label B⟩
  intro t ht
  have r := h.2 (label (inl t)) (Finset.mem_image.mpr ⟨t, by simpa using ht, rfl⟩)
  have done := G.progress_of_reach label B h.1 _ r
  rw [Equiv.symm_apply_apply] at done
  exact done

/-- For destination prices, the reached nonroot vertices can each be
charged to a distinct original arc of the projected solution. -/
-- uses: subdivisionProject pruneReachable
theorem subdivisionBranching (B : ArcSet (G.unitInput label))
    (h : spans (G.unitInput label) B) (w : V → ℕ)
    (hw : ∀ x y, G.edge x y → G.price x y = w y) :
    ∃ sub : V → V → Prop,
      (∀ x y, sub x y → G.edge x y) ∧
      (∀ x y z, sub x z → sub y z → x = y) ∧
      (∀ t ∈ G.terminal, ReflTransGen sub G.root t) ∧
      (∀ x y, sub x y → ReflTransGen sub G.root x ∧ y ≠ G.root) ∧
      ∑ y ∈ ({v | ReflTransGen sub G.root v ∧ v ≠ G.root} : Set V).toFinite.toFinset,
        w y ≤ B.card := by
  classical
  obtain ⟨term, cost⟩ := subdivisionProject G label B h
  let T := G.project label B
  have inc (x y) (hxy : G.route T x y) : G.edge x y := by
    obtain ⟨e, _, eq⟩ := hxy
    have he := e.property
    rw [eq] at he
    exact he
  obtain ⟨sub, hsub, hu, reach, source⟩ := pruneReachable G.root G.level (G.route T)
    (fun x y hxy => G.rises x y (inc x y hxy))
  refine ⟨sub, fun x y hxy => inc _ _ (hsub x y hxy), hu,
    fun t ht => (reach t).mpr (term t ht), source, ?_⟩
  let reached := ({v | ReflTransGen sub G.root v ∧ v ≠ G.root} : Set V).toFinite.toFinset
  let dst (e : G.Arc) := e.val.2
  have cover : reached ⊆ T.image dst := by
    intro v hv
    have hv' : ReflTransGen sub G.root v ∧ v ≠ G.root := by simpa [reached] using hv
    obtain ⟨x, _, hxy⟩ := ((reach v).mp hv'.1).cases_tail.resolve_left hv'.2
    obtain ⟨e, he, eq⟩ := hxy
    exact Finset.mem_image.mpr ⟨e, he, congrArg Prod.snd eq⟩
  calc
    _ ≤ ∑ y ∈ T.image dst, w y := Finset.sum_le_sum_of_subset cover
    _ ≤ ∑ e ∈ T, w (dst e) := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = ∑ e ∈ T, G.cost e := by
      apply Finset.sum_congr rfl
      intro e _
      exact (hw _ _ e.property).symm
    _ ≤ B.card := cost

/-- In a yes instance a supplied out-tree selects exactly one incoming
arc for each reachable nonroot vertex. Its unit-cost lift pays at most one
extra arc per original arc. -/
-- uses: subdivisionLift
theorem subdivisionTreeLift (sub : V → V → Prop)
    (inc : ∀ x y, sub x y → G.edge x y)
    (unique : ∀ x y z, sub x z → sub y z → x = y)
    (term : ∀ t ∈ G.terminal, ReflTransGen sub G.root t)
    (w : V → ℕ) (hw : ∀ x y, G.edge x y → G.price x y = w y) :
    ∃ B, spans (G.unitInput label) B ∧
      B.card ≤ G.arcs.card +
        ∑ y ∈ ({v | ReflTransGen sub G.root v ∧ v ≠ G.root} : Set V).toFinite.toFinset,
          w y := by
  classical
  let S := G.arcs.filter fun e => sub e.val.1 e.val.2 ∧ ReflTransGen sub G.root e.val.1
  have higher (x) (h : ReflTransGen sub G.root x) : G.level G.root ≤ G.level x := by
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (G.rises _ _ (inc _ _ h)).le
  have liftReach (y) (h : ReflTransGen sub G.root y) :
      ReflTransGen (G.route S) G.root y := by
    induction h with
    | refl => exact .refl
    | @tail x y hx h ih =>
      let e : G.Arc := ⟨(x,y), inc x y h⟩
      exact ih.tail ⟨e, Finset.mem_filter.mpr ⟨G.all_arcs e, h, hx⟩, rfl⟩
  obtain ⟨hspan, hcost⟩ := subdivisionLift G label S
    (fun t ht => liftReach t (term t ht))
  let dst (e : G.Arc) := e.val.2
  let reached := ({v | ReflTransGen sub G.root v ∧ v ≠ G.root} : Set V).toFinite.toFinset
  have cover : S.image dst ⊆ reached := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hp, hx⟩ := (Finset.mem_filter.mp he).2
    have hneq : e.val.2 ≠ G.root :=
      fun h => ((higher _ hx).trans_lt (G.rises _ _ e.property)).ne (congrArg G.level h.symm)
    simpa [reached, dst] using And.intro (hx.tail hp) hneq
  have inj : Set.InjOn dst (↑S) := by
    intro e he f hf h
    have he' := (Finset.mem_filter.mp he).2.1
    have hf' := (Finset.mem_filter.mp hf).2.1
    change e.val.2 = f.val.2 at h
    rw [h] at he'
    exact Subtype.ext (Prod.ext (unique _ _ _ he' hf') h)
  refine ⟨_, hspan, hcost.trans (Nat.add_le_add
    (Finset.card_le_card (Finset.filter_subset _ _)) ?_)⟩
  calc
    _ = ∑ e ∈ S, w (dst e) := by
      apply Finset.sum_congr rfl
      intro e _
      exact hw _ _ e.property
    _ = ∑ y ∈ S.image dst, w y := (Finset.sum_image inj).symm
    _ ≤ ∑ y ∈ reached, w y := Finset.sum_le_sum_of_subset cover

end SantaClaus
