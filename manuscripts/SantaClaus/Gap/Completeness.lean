import SantaClaus.Gap.LayerCounts

/-! A fixed zero selection supplies a full regular tree. -/
noncomputable section
namespace SantaClaus.QueryNetwork
variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P) [NeZero J]

-- uses: projection
variable (x : ∀ i, Fin (G.count i))

private def truth (t : G.Digits) (i : Fin J) := bilinear (G.globalX i (x i)) (G.tag t)

omit [NeZero J] in
private theorem truth_mem (hp : p.Good) (t : G.Digits) (i : Fin J) :
    G.truth x t i ∈ p.W := by
  have e : G.truth x t i = ∑ j, ∑ k,
      ((G.tag t).1 j).val * G.globalX i (x i) j k * ((G.tag t).2 k).val := by
    ext b
    simp [truth, bilinear, Finset.sum_apply]
  rw [e]
  apply p.W.sum_mem
  intro j _
  apply p.W.sum_mem
  intro k _
  apply hp.2.2.2.1
  rw [pow_succ, pow_succ, pow_one]
  exact Submodule.mul_mem_mul
    (Submodule.mul_mem_mul ((G.tag t).1 j).property (G.coded i _ j k)) ((G.tag t).2 k).property

omit [NeZero J] in
private theorem truth_sum (hx : ∑ i, G.globalX i (x i) = 0) (t : G.Digits) :
    ∑ i, G.truth x t i = 0 := by
  let L : (Fin P → Fin P → Symbols p.r) →+ Symbols p.r := {
    toFun := fun X => bilinear X (G.tag t)
    map_zero' := by ext; simp [bilinear]
    map_add' := by intro X Y; ext; simp [bilinear, add_mul, mul_add, Finset.sum_add_distrib] }
  change ∑ i, L (G.globalX i (x i)) = 0
  rw [← map_sum, hx, map_zero]

private def permitted (k : ℕ) (h : G.History) : Prop :=
  ∀ j : Fin J, if j.val < k then (h j).2.2 = recordY (G.localX j (x j)) (h j).2.1
    else h j = 0

private def unused (k : ℕ) (t : G.Digits) := ∀ j : Fin J, k ≤ j.val → t j = 0

private def valid : G.Vertex → Prop
  | .inl (.inl (i,h)) => G.permitted x i.val h
  | .inr (.inl (.inl (i,h,_))) => G.permitted x i.val h
  | .inl (.inr (.inl ⟨i,h,_,y⟩)) => G.permitted x i.val h ∧ y = x i
  | .inl (.inr (.inr (i,h,t))) => G.permitted x J h ∧ G.unused i.val t
  | .inr (.inl (.inr (h,_))) => G.permitted x J h
  | .inr (.inr _) => True

private def take : G.Gate → G.Vertex
  | .inl (i,h,a) => G.choice i h a (x i)
  | .inr (h,t) => G.leaf (G.terminal h t (G.truth x t))

private def tree (v w : G.Vertex) : Prop :=
  G.valid x v ∧ match v with
  | .inl o => ∃ z, w = G.outgoing o z
  | .inr (.inl g) => w = G.take x g
  | .inr (.inr _) => False

private theorem is_edge (hp : p.Good) (hx : ∑ i, G.globalX i (x i) = 0)
    (v w : G.Vertex) (he : G.tree x v w) : G.edge v w := by
  rcases v with o | g | z
  · exact he.2
  · rcases g with ⟨i,h,a⟩ | ⟨h,t⟩
    · exact ⟨x i, he.2⟩
    · exact ⟨G.truth x t, G.truth_mem x hp t, G.truth_sum x hx t, he.2⟩
  · exact he.2

private theorem valid_reached (v : G.Vertex) (hv : Relation.ReflTransGen (G.tree x) G.root v) :
    G.valid x v := by
  rcases hv.cases_tail with rfl | ⟨u,_,hu⟩
  · change G.permitted x 0 0
    intro j
    simp
  rcases hu with ⟨ha,hb⟩
  rcases u with o | g | z
  · obtain ⟨z,rfl⟩ := hb
    rcases o with ⟨i,h⟩ | ⟨i,h,a,y⟩ | ⟨i,h,t⟩
    · exact ha
    · change G.permitted x i.val h ∧ y = x i at ha
      obtain ⟨ha,rfl⟩ := ha
      have e : G.permitted x (i.val+1)
          (Function.update h i (a,z,recordY (G.localX i (x i)) z)) := by
        intro j
        by_cases hj : j=i
        · subst j
          simp
        · simp only [Function.update_of_ne hj, show (j.val < i.val+1) = (j.val < i.val) by
            exact propext (by omega)]
          exact ha j
      simp only [outgoing, state]
      split
      · exact e
      · rw [show i.val+1 = J by omega] at e
        exact ⟨e, fun _ _ => rfl⟩
    · change G.permitted x J h ∧ G.unused i.val t at ha
      simp only [outgoing, branch]
      split
      · refine ⟨ha.1, ?_⟩
        intro j hj
        change i.val+1 ≤ j.val at hj
        rw [Function.update_of_ne (show j ≠ i by omega), ha.2 j (by omega)]
      · exact ha.1
  · change v = G.take x g at hb
    subst v
    rcases g with ⟨i,h,a⟩ | ⟨h,t⟩
    · exact ⟨ha,rfl⟩
    · exact True.intro
  · exact False.elim hb

omit [NeZero J] in
private theorem restore {A : Type} [Zero A] (i : Fin J) (f g : Fin J → A) (a b : A)
    (hf : f i = 0) (hg : g i = 0) (e : Function.update f i a = Function.update g i b) :
    f = g ∧ a = b := by
  constructor
  · funext j
    by_cases hj : j = i
    · rw [hj, hf, hg]
    · simpa only [Function.update_of_ne hj] using congrFun e j
  · simpa using congrFun e i

omit [NeZero J] in
private theorem leaf_injective (hp : p.Good) (h h' : G.History) (t t' : G.Digits)
    (hh : G.permitted x J h) (hh' : G.permitted x J h')
    (e : G.terminal h t (G.truth x t) = G.terminal h' t' (G.truth x t')) :
    (h,t) = (h',t') := by
  obtain rfl : t = t' := congrArg Prod.fst e
  refine Prod.ext ?_ rfl
  funext i
  have hz : (h i).2.2 = recordY (G.localX i (x i)) (h i).2.1 := by
    simpa only [ite_eq_left i.isLt] using hh i
  have hz' : (h' i).2.2 = recordY (G.localX i (x i)) (h' i).2.1 := by
    simpa only [ite_eq_left i.isLt] using hh' i
  have inj := (projection p hp s (G.localX i (x i)) (G.u (G.tag t) i) (G.v (G.tag t) i)
    (G.first (G.tag t) i) _ (G.truth_mem x hp t i)
    (fun b => (G.compatible i _ (G.tag t) b).symm)).1.1
  have he := congrFun (congrArg (fun z => z.2.2) e) i
  simp only [terminal, hz, hz'] at he
  have hinj : (h i).2.1 = (h' i).2.1 := inj he
  exact Prod.ext (congrFun (congrArg (fun z => z.2.1) e) i)
    (Prod.ext hinj (by rw [hz, hz', hinj]))

set_option maxHeartbeats 800000 in
private theorem unique_parent (hp : p.Good) (hx : ∑ i, G.globalX i (x i) = 0)
    (u v w : G.Vertex) (hu : G.tree x u w) (hv : G.tree x v w) : u = v := by
  have hl : G.level u + 1 = G.level v + 1 :=
    (G.edge_level (G.is_edge x hp hx _ _ hu)).symm.trans (G.edge_level (G.is_edge x hp hx _ _ hv))
  rcases u with (⟨i,h⟩ | ⟨i,h,a,y⟩ | ⟨i,h,t⟩) | (⟨i,h,a⟩ | ⟨h,t⟩) | z <;>
    rcases v with (⟨j,g⟩ | ⟨j,g,b,y'⟩ | ⟨j,g,t'⟩) | (⟨j,g,b⟩ | ⟨g,t'⟩) | z'
  all_goals simp only [level] at hl
  all_goals try omega
  · obtain ⟨a,rfl⟩ := hu.2
    obtain ⟨b,e⟩ := hv.2
    simp [outgoing, select] at e
    rw [e.1,e.2.1]
  · obtain rfl : i = j := Fin.ext (by omega)
    have hh : G.permitted x i.val h ∧ y = x i := hu.1
    have hg : G.permitted x i.val g ∧ y' = x i := hv.1
    obtain ⟨z,rfl⟩ := hu.2
    obtain ⟨z',e⟩ := hv.2
    simp only [outgoing] at e
    have hh₀ : h i = 0 := by simpa using hh.1 i
    have hg₀ : g i = 0 := by simpa using hg.1 i
    obtain ⟨he,hz⟩ := restore i h g _ _ hh₀ hg₀ (G.state_injective _ e)
    rw [he, hh.2, hg.2, (Prod.mk.inj hz).1]
  · obtain rfl : i = j := Fin.ext (by omega)
    have ht : t i = 0 := hu.1.2 i le_rfl
    have ht' : t' i = 0 := hv.1.2 i le_rfl
    obtain ⟨d,rfl⟩ := hu.2
    obtain ⟨d',e⟩ := hv.2
    have he : h = g ∧ Function.update t i d = Function.update t' i d' := by
      simp only [outgoing, branch] at e
      split at e <;> simpa [digits,query] using e
    rw [he.1,(restore i _ _ _ _ ht ht' he.2).1]
  · obtain rfl : i = j := Fin.ext (by omega)
    have he := hu.2.symm.trans hv.2
    simp [take, choice] at he
    rw [he.1,he.2]
  · have he := hu.2.symm.trans hv.2
    simp only [take, leaf, Sum.inr.injEq] at he
    rw [G.leaf_injective x hp h g t t' hu.1 hv.1 he]
  · exact False.elim hu.2


theorem truthfulRoute (hp : p.Good) (x : ∀ i, Fin (G.count i))
    (hx : ∑ i, G.globalX i (x i) = 0) :
    ∃ R : G.Vertex → G.Vertex → Prop, G.Route R G.D ∧
      ∀ z : G.Leaf, Relation.ReflTransGen R G.root (G.leaf z) := by
  classical
  let _ : Finite G.Token := inferInstance
  let _ : Finite G.Digits := inferInstance
  let _ : Finite G.History := inferInstance
  let _ : Finite G.Station := inferInstance
  let _ : Finite G.Gate := inferInstance
  let _ : Finite G.Leaf := inferInstance
  let _ : Finite G.Vertex := inferInstance
  have hr : G.Route (G.tree x) G.D := by
    refine ⟨⟨G.is_edge x hp hx,G.unique_parent x hp hx⟩,?_,?_⟩
    · intro o ho
      have e : {v | G.tree x (.inl o) v} = Set.range (G.outgoing o) := by
        ext v
        constructor
        · intro hv
          obtain ⟨z,hz⟩ := hv.2
          exact ⟨z,hz.symm⟩
        · rintro ⟨z,rfl⟩
          exact ⟨G.valid_reached x _ ho,z,rfl⟩
      rw [e, Set.ncard_range_of_injective (G.outgoing_injective o)]
      rfl
    · intro g hg
      have e : {v | G.tree x (.inr (.inl g)) v} = {G.take x g} := by
        ext v
        exact ⟨fun h => h.2, fun h => ⟨G.valid_reached x _ hg,h⟩⟩
      rw [e, Set.ncard_singleton]
  refine ⟨G.tree x,hr,?_⟩
  have hs : G.reached (G.tree x) (4*J+1) ⊆ Set.range G.leaf := by
    rintro v ⟨_,hv⟩
    rcases v with (⟨i,h⟩ | ⟨i,h,a,y⟩ | ⟨i,h,t⟩) | (⟨i,h,a⟩ | ⟨h,t⟩) | z
    all_goals try simp only [level] at hv; omega
    exact ⟨z,rfl⟩
  have he := Set.eq_of_subset_of_ncard_le hs (by
    rw [(G.routeCounts _ _ hr).2.2, Set.ncard_range_of_injective
      (show Function.Injective G.leaf by intro z z' h; simpa [leaf] using h), G.leafCount])
  intro z
  exact (he.symm.subset (Set.mem_range_self z)).1

end SantaClaus.QueryNetwork
