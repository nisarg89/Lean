import EF1FPO.StronglyPolynomial.Forest

/-! Deterministic retained-forest growth with exact rational parent propagation. -/

set_option autoImplicit false

namespace EF1FPO.V5ForestBuild
open V5Forest

abbrev Entry (I : Instance) := I.Agent × I.Good

structure State (I : Instance) where
  tree : Finset (Entry I)
  scale : Vertex I → Option ℚ
  parent : Vertex I → Option (Vertex I)

def State.graph {I : Instance} (s : State I) : SimpleGraph (Vertex I) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | .inl i, .inr g => (i, g) ∈ s.tree
    | _, _ => False

def State.seen {I : Instance} (s : State I) (x : Vertex I) : Prop :=
  (s.scale x).isSome

def State.value {I : Instance} (s : State I) (x : Vertex I) : ℚ :=
  (s.scale x).getD 1

def initial (I : Instance) : State I := ⟨∅, fun _ => none, fun _ => none⟩

def seed {I : Instance} (s : State I) (i : I.Agent) : State I :=
  {s with scale := Function.update s.scale (.inl i) (some 1)}

def attach {I : Instance} (s : State I) (e : Entry I) (x : Vertex I) (q : ℚ) : State I :=
  let y : Vertex I := if x = .inl e.1 then .inr e.2 else .inl e.1
  ⟨insert e s.tree, Function.update s.scale x (some q), Function.update s.parent x (some y)⟩

def visit {I : Instance} (s : State I) (e : Entry I) : State I :=
  let (i,g) := e
  if 0 < I.v i g then
    match s.scale (.inl i), s.scale (.inr g) with
    | some a, none => attach s e (.inr g) (a * I.v i g)
    | none, some b => attach s e (.inl i) (b / I.v i g)
    | _, _ => s
  else s

def pass {I : Instance} (s : State I) : State I := (scanEntries I).foldl visit s

def passes {I : Instance} : ℕ → State I → State I
  | 0, s => s
  | k+1, s => passes k (pass s)

def root {I : Instance} (s : State I) (i : I.Agent) : State I :=
  if (s.scale (.inl i)).isSome then s else passes (I.n + I.m) (seed s i)

def build (I : Instance) : State I := (List.finRange I.n).foldl root (initial I)

def rootTicks {I : Instance} (s : State I) (i : I.Agent) : ℕ :=
  if (s.scale (.inl i)).isSome then 0 else (I.n + I.m) * (scanEntries I).length

def buildTracked (I : Instance) : State I × ℕ :=
  (List.finRange I.n).foldl (fun a i => (root a.1 i, a.2 + rootTicks a.1 i)) (initial I, 0)
def scheduledEntries (I : Instance) : List (I.Agent × Entry I) :=
  (List.finRange I.n).flatMap fun i =>
    (List.replicate (I.n + I.m) (scanEntries I)).flatten.map fun e => (i,e)

def State.Valid {I : Instance} (s : State I) : Prop :=
  s.graph ≤ retainedGraph I ∧ s.graph.IsAcyclic ∧ (∀ x, 0 < s.value x) ∧
    ∀ i g, (i,g) ∈ s.tree → s.seen (.inl i) ∧ s.seen (.inr g) ∧
      s.value (.inl i) * I.v i g = s.value (.inr g)

def State.Closed {I : Instance} (s : State I) : Prop :=
  ∀ i g, 0 < I.v i g → (s.seen (.inl i) ↔ s.seen (.inr g))

def State.Covered {I : Instance} (s : State I) : Prop :=
  ∀ i g, 0 < I.v i g → s.seen (.inl i) → s.graph.Reachable (.inl i) (.inr g)

def State.ParentConsistent {I : Instance} (s : State I) : Prop :=
  (∀ x y, s.parent x = some y → s.graph.Adj x y) ∧
  ∀ i g, (i, g) ∈ s.tree →
    s.parent (.inl i) = some (.inr g) ∨ s.parent (.inr g) = some (.inl i)

variable {I : Instance}

@[simp] private theorem seen_iff {s : State I} {x : Vertex I} :
    s.seen x ↔ s.scale x ≠ none := by
  cases h : s.scale x <;> simp [State.seen, h]

@[simp] private theorem graph_adj (s : State I) (i : I.Agent) (g : I.Good) :
    s.graph.Adj (.inl i) (.inr g) ↔ (i,g) ∈ s.tree := by
  simp [State.graph, SimpleGraph.fromRel]

private theorem graph_mono {s t : State I} (h : s.tree ⊆ t.tree) : s.graph ≤ t.graph := by
  intro a b hab
  cases a <;> cases b <;> simp_all [State.graph, SimpleGraph.fromRel]
  all_goals exact h hab

private theorem attach_graph (s : State I) (i : I.Agent) (g : I.Good) (x) (q) :
    (attach s (i,g) x q).graph = s.graph ⊔ SimpleGraph.edge (.inl i) (.inr g) := by
  ext a b
  cases a <;> cases b <;>
    simp [State.graph, attach, SimpleGraph.fromRel, SimpleGraph.edge_adj, and_or_left, Prod.mk.injEq,
      eq_comm, and_comm, or_comm]

private def Ext (s t : State I) : Prop :=
  s.tree ⊆ t.tree ∧ ∀ x, s.seen x → t.scale x = s.scale x

private theorem Ext.refl (s : State I) : Ext s s := ⟨subset_rfl, fun _ _ => rfl⟩

private theorem Ext.seen {s t : State I} (h : Ext s t) {x : Vertex I} (hx : s.seen x) : t.seen x := by
  simpa only [seen_iff, h.2 x hx] using hx

private theorem Ext.trans {s t u : State I} (h : Ext s t) (h' : Ext t u) : Ext s u :=
  ⟨h.1.trans h'.1, fun x hx => (h'.2 x (h.seen hx)).trans (h.2 x hx)⟩

private theorem Ext.graph {s t : State I} (h : Ext s t) : s.graph ≤ t.graph := graph_mono h.1

private theorem Ext.value {s t : State I} (h : Ext s t) {x : Vertex I} (hx : s.seen x) :
    t.value x = s.value x := by simp only [State.value, h.2 x hx]

private theorem update_ext {s t : State I} {x : Vertex I} {q : ℚ}
    (ht : s.tree ⊆ t.tree) (hs : t.scale = Function.update s.scale x (some q))
    (hx : ¬s.seen x) : Ext s t := by
  refine ⟨ht, fun y hy => ?_⟩
  have hyx : y ≠ x := fun he => hx (he ▸ hy)
  rw [hs, Function.update_of_ne hyx]

private theorem attach_ext {s : State I} {e : Entry I} {x : Vertex I} {q : ℚ}
    (hx : ¬s.seen x) : Ext s (attach s e x q) :=
  update_ext (Finset.subset_insert _ _) rfl hx

private theorem seed_ext {s : State I} {i : I.Agent} (h : ¬s.seen (.inl i)) : Ext s (seed s i) :=
  update_ext subset_rfl rfl h

private theorem attach_new {s : State I} {e : Entry I} {x : Vertex I} {q : ℚ} :
    (attach s e x q).seen x := by simp [attach]

private theorem attach_value {s : State I} {e : Entry I} {x : Vertex I} {q : ℚ} :
    (attach s e x q).value x = q := by simp [State.value, attach]

private theorem attach_seen_cases {s : State I} {e : Entry I} {x y : Vertex I} {q : ℚ}
    (h : (attach s e x q).seen y) : s.seen y ∨ y = x := by
  by_cases he : y = x
  · exact .inr he
  · exact .inl (by simpa [attach, Function.update_of_ne he] using h)

private theorem attach_cases (s : State I) (i : I.Agent) (g : I.Good) :
    visit s (i,g) = s ∨ 0 < I.v i g ∧
      ((s.seen (.inl i) ∧ ¬s.seen (.inr g) ∧
          visit s (i,g) = attach s (i,g) (.inr g) (s.value (.inl i) * I.v i g)) ∨
       (¬s.seen (.inl i) ∧ s.seen (.inr g) ∧
          visit s (i,g) = attach s (i,g) (.inl i) (s.value (.inr g) / I.v i g))) := by
  by_cases hv : 0 < I.v i g
  · cases ha : s.scale (.inl i) <;> cases hg : s.scale (.inr g) <;>
      simp [visit, hv, ha, hg, State.value]
  · exact .inl (by simp [visit, hv])

private theorem visit_ext (s : State I) (e : Entry I) : Ext s (visit s e) := by
  obtain ⟨i,g⟩ := e
  rcases attach_cases s i g with he | ⟨_,hh | hh⟩
  · rw [he]; exact Ext.refl _
  · rw [hh.2.2]; exact attach_ext hh.2.1
  · rw [hh.2.2]; exact attach_ext hh.1

private theorem visited_of_adj {s : State I} (h : s.Valid) {a b : Vertex I}
    (hadj : s.graph.Adj a b) : s.seen a ∧ s.seen b := by
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [State.graph, SimpleGraph.fromRel] at hadj
    | inr g => exact ⟨(h.2.2.2 i g ((graph_adj s i g).1 hadj)).1,
        (h.2.2.2 i g ((graph_adj s i g).1 hadj)).2.1⟩
  | inr g =>
    cases b with
    | inl i => exact ⟨(h.2.2.2 i g ((graph_adj s i g).1 hadj.symm)).2.1,
        (h.2.2.2 i g ((graph_adj s i g).1 hadj.symm)).1⟩
    | inr k => simp [State.graph, SimpleGraph.fromRel] at hadj

private theorem fresh_not_reachable {s : State I} (h : s.Valid) {x y : Vertex I}
    (hx : ¬s.seen x) (hne : x ≠ y) : ¬s.graph.Reachable x y := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hne rfl
  | cons hadj _ => exact hx (visited_of_adj h hadj).1

private theorem attach_valid {s : State I} (h : s.Valid) {i : I.Agent} {g : I.Good}
    (hv : 0 < I.v i g) {x : Vertex I} {q : ℚ} (hFresh : ¬ s.seen x) (hq : 0 < q)
    (hside : (x = .inl i ∧ s.seen (.inr g)) ∨ (x = .inr g ∧ s.seen (.inl i)))
    (hn : (attach s (i,g) x q).value (.inl i) * I.v i g = (attach s (i,g) x q).value (.inr g)) :
    (attach s (i,g) x q).Valid := by
  have hext : Ext s (attach s (i,g) x q) := attach_ext hFresh
  have hed : SimpleGraph.edge (.inl i) (.inr g) ≤ retainedGraph I :=
    by rw [SimpleGraph.edge_le_iff]; exact .inr ((retainedGraph_adj i g).2 hv)
  have hr : ¬s.graph.Reachable (.inl i) (.inr g) := by
    rcases hside with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact fresh_not_reachable h hFresh (by simp)
    · exact fun hr => fresh_not_reachable h hFresh (by simp) hr.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [attach_graph]; exact sup_le h.1 hed
  · rw [attach_graph]; exact h.2.1.sup_edge_of_not_reachable hr
  · intro y
    by_cases hxy : y = x
    · subst y; rwa [attach_value]
    · simpa [State.value, attach, Function.update_of_ne hxy] using h.2.2.1 y
  · intro j k he
    change (j,k) ∈ insert (i,g) s.tree at he
    rcases Finset.mem_insert.mp he with he | he
    · cases Prod.mk.inj he with
      | intro h₁ h₂ =>
        subst j; subst k
        rcases hside with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
        · exact ⟨attach_new, hext.seen hh, hn⟩
        · exact ⟨hext.seen hh, attach_new, hn⟩
    · obtain ⟨ha,hb,hn'⟩ := h.2.2.2 j k he
      exact ⟨hext.seen ha, hext.seen hb, by rw [hext.value ha, hext.value hb, hn']⟩

theorem visit_valid {s : State I} (h : s.Valid) (e : Entry I) : (visit s e).Valid := by
  obtain ⟨i,g⟩ := e
  rcases attach_cases s i g with he | ⟨hv,hh | hh⟩
  · simpa only [he] using h
  · obtain ⟨hi,hg,he⟩ := hh
    rw [he]
    refine attach_valid h hv hg (mul_pos (h.2.2.1 _) hv) (.inr ⟨rfl,hi⟩) ?_
    rw [(attach_ext hg).value hi, attach_value]
  · obtain ⟨hi,hg,he⟩ := hh
    rw [he]
    refine attach_valid h hv hi (div_pos (h.2.2.1 _) hv) (.inl ⟨rfl,hg⟩) ?_
    rw [(attach_ext hi).value hg, attach_value, div_mul_cancel₀ _ hv.ne']

private theorem fold_ext (es : List (Entry I)) (s : State I) : Ext s (es.foldl visit s) := by
  induction es generalizing s with
  | nil => exact Ext.refl s
  | cons e es ih => exact (visit_ext s e).trans (ih _)

private theorem fold_valid (es : List (Entry I)) {s : State I} (hs : s.Valid) :
    (es.foldl visit s).Valid := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih (visit_valid hs e)

private theorem passes_ext (k : ℕ) (s : State I) : Ext s (passes k s) := by
  induction k generalizing s with
  | zero => exact Ext.refl s
  | succ k ih => exact (fold_ext (scanEntries I) s).trans (ih _)

private theorem passes_valid (k : ℕ) {s : State I} (hs : s.Valid) : (passes k s).Valid := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih => exact ih (fold_valid (scanEntries I) hs)

private theorem visit_propagates (s : State I) (i : I.Agent) (g : I.Good) (hv : 0 < I.v i g) :
    s.seen (.inl i) ∨ s.seen (.inr g) →
      (visit s (i,g)).seen (.inl i) ∧ (visit s (i,g)).seen (.inr g) := by
  have he := visit_ext s (i,g)
  cases ha : s.scale (.inl i) with
  | none =>
    cases hg : s.scale (.inr g) with
    | none => simp [ha, hg]
    | some b =>
      intro _
      exact ⟨by simp [visit, hv, ha, hg, attach], he.seen (by simp [hg])⟩
  | some a =>
    cases hg : s.scale (.inr g) with
    | none =>
      intro _
      exact ⟨he.seen (by simp [ha]), by simp [visit, hv, ha, hg, attach]⟩
    | some b => exact fun _ => ⟨he.seen (by simp [ha]), he.seen (by simp [hg])⟩

private theorem fold_propagates (es : List (Entry I)) (s : State I) (i : I.Agent) (g : I.Good)
    (he : (i,g) ∈ es) (hv : 0 < I.v i g) (hs : s.seen (.inl i) ∨ s.seen (.inr g)) :
    (es.foldl visit s).seen (.inl i) ∧ (es.foldl visit s).seen (.inr g) := by
  induction es generalizing s with
  | nil => simp at he
  | cons e es ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · obtain ⟨ha,hb⟩ := visit_propagates s i g hv hs
      have hf := fold_ext es (visit s (i,g))
      exact ⟨hf.seen ha, hf.seen hb⟩
    · exact ih _ ht (hs.imp (visit_ext s e).seen (visit_ext s e).seen)

private theorem entry_mem (i : I.Agent) (g : I.Good) : (i,g) ∈ scanEntries I := by
  simp [scanEntries]

private theorem visit_fixed {s : State I} (hs : s.Closed) (e : Entry I) : visit s e = s := by
  obtain ⟨i,g⟩ := e
  rcases attach_cases s i g with he | ⟨hv,hh | hh⟩
  · exact he
  · exact (hh.2.1 ((hs i g hv).1 hh.1)).elim
  · exact (hh.1 ((hs i g hv).2 hh.2.1)).elim

private theorem fold_fixed {s : State I} (hs : s.Closed) (es : List (Entry I)) :
    es.foldl visit s = s := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa only [List.foldl_cons, visit_fixed hs] using ih

private theorem passes_fixed {s : State I} (hs : s.Closed) (k : ℕ) : passes k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [passes, pass, fold_fixed hs] using ih

private def seenSet (s : State I) : Finset (Vertex I) :=
  Finset.univ.filter fun x => (s.scale x).isSome

@[simp] private theorem mem_seenSet {s : State I} {x : Vertex I} : x ∈ seenSet s ↔ s.seen x := by
  simp [seenSet, State.seen]

private theorem Ext.seenSet {s t : State I} (h : Ext s t) : seenSet s ⊆ seenSet t := by
  intro x hx
  exact mem_seenSet.2 (h.seen (mem_seenSet.1 hx))

private theorem pass_closed_of_count_eq (s : State I)
    (heq : (seenSet (pass s)).card = (seenSet s).card) : (pass s).Closed := by
  have hsub := (fold_ext (scanEntries I) s).seenSet
  have hset : seenSet s = seenSet (pass s) := Finset.eq_of_subset_of_card_le hsub heq.le
  have he (x : Vertex I) : (pass s).seen x ↔ s.seen x := by rw [← mem_seenSet, ← mem_seenSet, hset]
  intro i g hv
  exact ⟨fun hi => (fold_propagates (scanEntries I) s i g (entry_mem i g) hv (.inl ((he _).1 hi))).2,
    fun hg => (fold_propagates (scanEntries I) s i g (entry_mem i g) hv (.inr ((he _).1 hg))).1⟩

private theorem passes_closed_of_count (k : ℕ) (s : State I)
    (hbudget : I.n + I.m ≤ (seenSet s).card + k) : (passes k s).Closed := by
  induction k generalizing s with
  | zero =>
    have hsub : seenSet s ⊆ Finset.univ := Finset.subset_univ _
    have hcard : (Finset.univ : Finset (Vertex I)).card ≤ (seenSet s).card := by
      simpa [Vertex] using hbudget
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hall (x : Vertex I) : s.seen x := mem_seenSet.1 (heq ▸ Finset.mem_univ x)
    exact fun i g _ => ⟨fun _ => hall (.inr g), fun _ => hall (.inl i)⟩
  | succ k ih =>
    change (passes k (pass s)).Closed
    have hle := Finset.card_le_card (fold_ext (scanEntries I) s).seenSet
    by_cases heq : (seenSet (pass s)).card = (seenSet s).card
    · have hc := pass_closed_of_count_eq s heq
      rwa [passes_fixed hc k]
    · apply ih
      change (seenSet s).card ≤ (seenSet (pass s)).card at hle
      omega

theorem passes_closed (s : State I) : (passes (I.n + I.m) s).Closed :=
  passes_closed_of_count _ s (Nat.le_add_left _ _)

private def Region (base : State I) (r : I.Agent) (s : State I) : Prop :=
  ∀ x, s.seen x → base.seen x ∨ s.graph.Reachable (.inl r) x

private theorem seed_seen (s : State I) (r : I.Agent) : (seed s r).seen (.inl r) := by
  simp [seed]

private theorem seed_region (s : State I) (r : I.Agent) : Region s r (seed s r) := by
  intro x hx
  by_cases he : x = .inl r
  · subst x; exact .inr (.refl _)
  · exact .inl (by simpa [seed, Function.update_of_ne he] using hx)

private theorem seed_valid {s : State I} (hs : s.Valid) {r : I.Agent} (hf : ¬s.seen (.inl r)) :
    (seed s r).Valid := by
  have he := seed_ext hf
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · intro x
    by_cases hx : x = .inl r
    · subst x; simp [State.value, seed]
    · simpa [State.value, seed, Function.update_of_ne hx] using hs.2.2.1 x
  · intro i g hm
    obtain ⟨ha,hb,hn⟩ := hs.2.2.2 i g hm
    exact ⟨he.seen ha, he.seen hb, by rw [he.value ha, he.value hb, hn]⟩

private theorem attach_region {base s : State I} {r : I.Agent} (hbase : Ext base s)
    (hr : Region base r s) {i : I.Agent} {g : I.Good} {x y : Vertex I} {q : ℚ}
    (hf : ¬s.seen x) (hy : s.seen y) (hnot : base.seen y → base.seen x)
    (hEdge : (attach s (i,g) x q).graph.Adj y x) : Region base r (attach s (i,g) x q) := by
  have he : Ext s (attach s (i,g) x q) := attach_ext hf
  have hy' : s.graph.Reachable (.inl r) y := (hr y hy).resolve_left fun h => hf (hbase.seen (hnot h))
  intro z hz
  rcases attach_seen_cases hz with hz | rfl
  · exact (hr z hz).imp_right (fun h => h.mono he.graph)
  · exact .inr ((hy'.mono he.graph).trans hEdge.reachable)

private theorem visit_region {base s : State I} {r : I.Agent} (hc : base.Closed)
    (hbase : Ext base s) (hr : Region base r s) (e : Entry I) : Region base r (visit s e) := by
  obtain ⟨i,g⟩ := e
  rcases attach_cases s i g with he | ⟨hv,hh | hh⟩
  · simpa only [he] using hr
  · obtain ⟨hi,hg,he⟩ := hh
    rw [he]
    exact attach_region hbase hr hg hi ((hc i g hv).1)
      ((graph_adj _ _ _).2 (Finset.mem_insert_self _ _))
  · obtain ⟨hi,hg,he⟩ := hh
    rw [he]
    exact attach_region hbase hr hi hg ((hc i g hv).2)
      (((graph_adj _ _ _).2 (Finset.mem_insert_self _ _)).symm)

private theorem fold_region {base s : State I} {r : I.Agent} (hc : base.Closed)
    (hbase : Ext base s) (hr : Region base r s) (es : List (Entry I)) :
    Region base r (es.foldl visit s) := by
  induction es generalizing s with
  | nil => exact hr
  | cons e es ih => exact ih (hbase.trans (visit_ext s e)) (visit_region hc hbase hr e)

private theorem passes_region {base s : State I} {r : I.Agent} (hc : base.Closed)
    (hbase : Ext base s) (hr : Region base r s) (k : ℕ) : Region base r (passes k s) := by
  induction k generalizing s with
  | zero => exact hr
  | succ k ih => exact ih (hbase.trans (fold_ext (scanEntries I) s)) (fold_region hc hbase hr _)

private theorem region_covered {base s : State I} {r : I.Agent} (he : Ext base s)
    (hbase : base.Closed) (hcov : base.Covered) (hc : s.Closed) (hr : Region base r s) : s.Covered := by
  intro i g hv ha
  have hb := (hc i g hv).1 ha
  by_cases hi : base.seen (.inl i)
  · exact (hcov i g hv hi).mono he.graph
  · have hg : ¬base.seen (.inr g) := fun h => hi ((hbase i g hv).2 h)
    have hleft := (hr _ ha).resolve_left hi
    have hright := (hr _ hb).resolve_left hg
    exact hleft.symm.trans hright

private theorem root_ok {s : State I} (hs : s.Valid) (hc : s.Closed) (hcov : s.Covered) (i : I.Agent) :
    Ext s (root s i) ∧ (root s i).Valid ∧ (root s i).Closed ∧ (root s i).Covered ∧
      (root s i).seen (.inl i) := by
  by_cases hi : s.seen (.inl i)
  · have hroot : root s i = s := by exact ite_eq_left hi
    rw [hroot]
    exact ⟨Ext.refl s, hs, hc, hcov, hi⟩
  · have hroot : root s i = passes (I.n + I.m) (seed s i) := by exact ite_eq_right hi
    rw [hroot]
    have hex := seed_ext hi
    have hpas := passes_ext (I.n + I.m) (seed s i)
    have hclose := passes_closed (seed s i)
    exact ⟨hex.trans hpas, passes_valid _ (seed_valid hs hi), hclose,
      region_covered (hex.trans hpas) hc hcov hclose (passes_region hc hex (seed_region s i) _),
      hpas.seen (seed_seen s i)⟩

private theorem initial_valid (I : Instance) : (initial I).Valid := by
  have hg : (initial I).graph = ⊥ := by
    ext a b
    cases a <;> cases b <;> simp [initial, State.graph, SimpleGraph.fromRel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg]; exact bot_le
  · rw [hg]; exact SimpleGraph.isAcyclic_bot
  · intro x; simp [initial, State.value]
  · simp [initial]

private theorem initial_closed (I : Instance) : (initial I).Closed := by
  simp [State.Closed, initial]

private theorem initial_covered (I : Instance) : (initial I).Covered := by
  simp [State.Covered, initial]

private theorem build_fold_ok (ls : List I.Agent) {s : State I} (hs : s.Valid)
    (hc : s.Closed) (hcov : s.Covered) :
    let t := ls.foldl root s
    Ext s t ∧ t.Valid ∧ t.Closed ∧ t.Covered ∧ ∀ i ∈ ls, t.seen (.inl i) := by
  induction ls generalizing s with
  | nil => exact ⟨Ext.refl _, hs, hc, hcov, by simp⟩
  | cons i ls ih =>
    obtain ⟨he,hv,hc',hcv,hi⟩ := root_ok hs hc hcov i
    obtain ⟨hf,hv',hc'',hcv',hl⟩ := ih hv hc' hcv
    refine ⟨he.trans hf, hv', hc'', hcv', ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hf.seen hi
    · exact hl j hj

private theorem build_ok (I : Instance) : (build I).Valid ∧ (build I).Covered ∧
    ∀ i, (build I).seen (.inl i) := by
  have h := build_fold_ok (List.finRange I.n) (initial_valid I) (initial_closed I) (initial_covered I)
  exact ⟨h.2.1, h.2.2.2.1, fun i => h.2.2.2.2 i (List.mem_finRange _ )⟩

theorem build_valid (I : Instance) : (build I).Valid := (build_ok I).1

private theorem reach_mono_of_adj {G H : SimpleGraph (Vertex I)}
    (h : ∀ ⦃x y⦄, H.Adj x y → G.Reachable x y) {x y : Vertex I} (hr : H.Reachable x y) :
    G.Reachable x y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact .refl _
  | cons hed _ ih => exact (h hed).trans ih

theorem build_spanning (I : Instance) : Spanning I (build I).graph := by
  obtain ⟨hv,hcov,hall⟩ := build_ok I
  refine ⟨hv.1, hv.2.1, ?_⟩
  funext x y
  apply propext
  refine ⟨fun h => h.mono hv.1, reach_mono_of_adj (fun {a b} h => ?_)⟩
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [retainedGraph, SimpleGraph.fromRel] at h
    | inr g => exact hcov _ _ ((retainedGraph_adj i g).1 h) (hall i)
  | inr g =>
    cases b with
    | inl i => exact (hcov _ _ ((retainedGraph_adj i g).1 h.symm) (hall i)).symm
    | inr g' => simp [retainedGraph, SimpleGraph.fromRel] at h

def factors (I : Instance) : Factors I :=
  ⟨fun i => (build I).value (.inl i), fun g => (build I).value (.inr g),
    fun i => (build_valid I).2.2.1 (.inl i), fun g => (build_valid I).2.2.1 (.inr g)⟩

theorem build_normalized (I : Instance) : ∃ f : Factors I,
    (∀ i, f.rho i = (build I).value (.inl i)) ∧
    (∀ g, f.kappa g = (build I).value (.inr g)) ∧ f.Normalized (build I).graph := by
  refine ⟨factors I, fun _ => rfl, fun _ => rfl, ?_⟩
  intro i g ha
  exact ((build_valid I).2.2.2 i g ((graph_adj _ _ _).1 ha)).2.2

theorem scheduledEntries_length (I : Instance) :
    (scheduledEntries I).length = I.n * (I.n + I.m) * (I.n * I.m) := by
  simp [scheduledEntries, List.length_flatten, scanEntries_length, Nat.mul_assoc]

private theorem tracked_fold (l : List I.Agent) (s : State I) (t : ℕ) :
    let out := l.foldl (fun a i => (root a.1 i, a.2 + rootTicks a.1 i)) (s,t)
    out.1 = l.foldl root s ∧ out.2 ≤ t + l.length * ((I.n + I.m) * (scanEntries I).length) := by
  induction l generalizing s t with
  | nil => simp
  | cons i l ih =>
    obtain ⟨he,hb⟩ := ih (root s i) (t + rootTicks s i)
    refine ⟨he, ?_⟩
    have hr : rootTicks s i ≤ (I.n + I.m) * (scanEntries I).length := by
      unfold rootTicks; split <;> simp
    simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
    omega

theorem buildTracked_spec (I : Instance) : (buildTracked I).1 = build I ∧
    (buildTracked I).2 ≤ (scheduledEntries I).length := by
  simpa [buildTracked, build, scheduledEntries_length, scanEntries_length, Nat.mul_assoc] using
    tracked_fold (List.finRange I.n) (initial I) 0

private theorem attach_parents {s : State I} (hv : s.Valid) (hp : s.ParentConsistent)
    {i : I.Agent} {g : I.Good} {x y : Vertex I} {q : ℚ} (hf : ¬s.seen x)
    (hxy : (x = .inl i ∧ y = .inr g) ∨ (x = .inr g ∧ y = .inl i)) :
    (attach s (i,g) x q).ParentConsistent := by
  let t := attach s (i,g) x q
  have hEdge : t.graph.Adj (.inl i) (.inr g) :=
    (graph_adj t i g).2 (Finset.mem_insert_self _ _)
  have hpa : t.parent x = some y := by
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [t, attach]
  have he := attach_ext (e := (i,g)) (q := q) hf
  constructor
  · intro a b hab
    change t.parent a = some b at hab
    by_cases hx : a = x
    · subst a
      rw [hpa] at hab
      have e := Option.some.inj hab
      subst b
      rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hEdge
      · exact hEdge.symm
    · have ha : s.parent a = some b := by simpa [t, attach, Function.update_of_ne hx] using hab
      exact he.graph (hp.1 a b ha)
  · intro j k hjk
    change (j,k) ∈ insert (i,g) s.tree at hjk
    rcases Finset.mem_insert.mp hjk with hh | hh
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl hpa
      · exact .inr hpa
    · obtain ⟨hj,hk,_⟩ := hv.2.2.2 j k hh
      have hnj : (.inl j : Vertex I) ≠ x := fun hjx => hf (hjx ▸ hj)
      have hnk : (.inr k : Vertex I) ≠ x := fun hkx => hf (hkx ▸ hk)
      simpa [attach, Function.update_of_ne hnj, Function.update_of_ne hnk] using hp.2 j k hh

private theorem visit_parents {s : State I} (hv : s.Valid) (hp : s.ParentConsistent) (e : Entry I) :
    (visit s e).ParentConsistent := by
  obtain ⟨i,g⟩ := e
  rcases attach_cases s i g with h | ⟨_,h | h⟩
  · rwa [h]
  · rw [h.2.2]
    exact attach_parents hv hp h.2.1 (.inr ⟨rfl, show (.inl i : Vertex I) = .inl i from rfl⟩)
  · rw [h.2.2]
    exact attach_parents hv hp h.1 (.inl ⟨rfl, show (.inr g : Vertex I) = .inr g from rfl⟩)

private theorem sweep_parents {s : State I} (hv : s.Valid) (hp : s.ParentConsistent)
    (entries : List (Entry I)) : (entries.foldl visit s).ParentConsistent := by
  induction entries generalizing s with
  | nil => exact hp
  | cons e es ih => exact ih (visit_valid hv e) (visit_parents hv hp e)

private theorem repeated_parents {s : State I} (hv : s.Valid) (hp : s.ParentConsistent) (k : ℕ) :
    (passes k s).ParentConsistent := by
  induction k generalizing s with
  | zero => exact hp
  | succ k ih => exact ih (fold_valid (scanEntries I) hv) (sweep_parents hv hp _)

private theorem roots_parents {s : State I} (hv : s.Valid) (hc : s.Closed) (hcov : s.Covered)
    (hp : s.ParentConsistent) (agents : List I.Agent) : (agents.foldl root s).ParentConsistent := by
  induction agents generalizing s with
  | nil => exact hp
  | cons i agents ih =>
    obtain ⟨_,hv',hc',hcov',_⟩ := root_ok hv hc hcov i
    apply ih hv' hc' hcov'
    by_cases hi : s.seen (.inl i)
    · have hr : root s i = s := ite_eq_left hi
      rwa [hr]
    · have hr : root s i = passes (I.n + I.m) (seed s i) := ite_eq_right hi
      rw [hr]
      exact repeated_parents (seed_valid hv hi) hp _

theorem build_parents (I : Instance) : (build I).ParentConsistent := by
  apply roots_parents (initial_valid I) (initial_closed I) (initial_covered I)
  simp [State.ParentConsistent, initial]

theorem existing_parent_stable (s : State I) (e : Entry I) {x : Vertex I} (hx : s.seen x) :
    (visit s e).parent x = s.parent x := by
  obtain ⟨i,g⟩ := e
  rcases attach_cases s i g with h | ⟨_,h | h⟩
  · rw [h]
  · have hn : x ≠ Sum.inr g := fun he => h.2.1 (he ▸ hx)
    simp [h.2.2, attach, Function.update_of_ne hn]
  · have hn : x ≠ Sum.inl i := fun he => h.1 (he ▸ hx)
    simp [h.2.2, attach, Function.update_of_ne hn]

theorem build_boundedPaths (I : Instance) : BoundedPaths I (build I).graph :=
  (build_spanning I).boundedPaths

end EF1FPO.V5ForestBuild
