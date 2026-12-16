import SantaClaus.Gap.Layered
import SantaClaus.Gap.AllocationTable

/-! Numbering-parametric incidence table. The root vertex labels one unused good. -/
noncomputable section
namespace SantaClaus.QueryNetwork
variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P) [NeZero J]

structure Numbering where
  O : ℕ
  N : ℕ
  M : ℕ
  ord : G.Station ≃ Fin O
  gate : G.Gate ≃ Fin N
  good : G.Vertex ≃ Fin (M+1)
  seed : G.Token ≃ Fin G.D

open Classical in
def table (e : G.Numbering) (h : 1 < G.D) : WideNet where
  G := e.N
  O := e.O
  M := e.M
  D := G.D
  large := h
  root := e.ord (.inl (0,0))
  own i := if i = e.ord (.inl (0,0)) then none else some (e.good (.inl (e.ord.symm i)))
  emptyRoot := by simp
  edge i d := e.good (G.outgoing (e.ord.symm i) (e.seed.symm d))
  choices j := Finset.univ.filter fun a =>
    e.good.symm a = .inr (.inl (e.gate.symm j)) ∨ G.alternative (e.gate.symm j) (e.good.symm a)
  live := by
    intro g
    exact ⟨e.good (.inr (.inl (e.gate.symm g))), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl (e.good.symm_apply_apply _)⟩⟩

variable (e : G.Numbering) (h : 1 < G.D)

private theorem owns {i : Fin e.O} {a : Fin (e.M+1)}
    (he : (G.table e h).gift (i,0) = some a) : e.good (.inl (e.ord.symm i)) = a := by
  change (if i = e.ord (.inl (0,0)) then none else some (e.good (.inl (e.ord.symm i)))) =
    some a at he
  split at he
  · contradiction
  · exact Option.some.inj he

private theorem gift_next (i : Fin e.O) (d : Fin G.D) :
    (G.table e h).gift (i,d.succ) = some (e.good (G.outgoing (e.ord.symm i) (e.seed.symm d))) :=
  rfl

private theorem distinct (o : G.Station) (z : G.Token) : G.outgoing o z ≠ .inl o := by
  intro he
  have hl := G.edge_level (x := .inl o) (y := G.outgoing o z) ⟨z,rfl⟩
  rw [he] at hl
  omega

theorem tableSeparated : (G.table e h).separated := by
  intro i d b a hd he
  cases d using Fin.cases <;> cases b using Fin.cases
  · rfl
  · erw [G.gift_next e h] at he
    exact False.elim (G.distinct _ _ (e.good.injective
      ((Option.some.inj he).trans (G.owns e h hd).symm)))
  · erw [G.gift_next e h] at hd
    exact False.elim (G.distinct _ _ (e.good.injective
      ((Option.some.inj hd).trans (G.owns e h he).symm)))
  · erw [G.gift_next e h] at hd he
    exact congrArg Fin.succ (e.seed.symm.injective (G.outgoing_injective _
      (e.good.injective (Option.some.inj (hd.trans he.symm)))))

private theorem slot_sum {m d : ℕ} (f : Fin d → Option (Fin m)) :
    (∑ j : Fin d, if f j = none then 0 else 1 / (d : ℚ)) =
      ((Finset.univ.filter fun j => f j ≠ none).card : ℚ) / d := by
  rw [← mul_one_div]
  convert (Finset.sum_filter (s := Finset.univ) (p := fun j => f j ≠ none)
    (f := fun _ => 1 / (d : ℚ))).symm using 1
  · simp [ite_not]
  · simp [div_eq_mul_inv]

open Classical in
private theorem mem_choices (j : Fin e.N) (a : Fin (e.M+1)) :
    a ∈ (G.table e h).choices j ↔
    e.good.symm a = .inr (.inl (e.gate.symm j)) ∨
      G.alternative (e.gate.symm j) (e.good.symm a) := by
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem allocation_route (B : ℕ) (ha : (G.table e h).feasible (B / (G.D : ℚ))) :
    ∃ R : G.Vertex → G.Vertex → Prop, G.Route R B := by
  classical
  obtain ⟨c,f,hc,ic,hf,hff,hcf,hmin⟩ := ha
  let avail (o : G.Station) : Finset (Fin G.D) :=
    Finset.univ.filter fun d => f (e.ord o,d.succ) ≠ none
  have pick (o : G.Station) : ∃ S ⊆ avail o, f (e.ord o,0) = none → S.card = B := by
    by_cases ho : f (e.ord o,0) = none
    · have ht : (B : ℚ) / G.D ≤ ((avail o).card : ℚ) / G.D := by
        rw [show ((avail o).card : ℚ) / G.D =
          ∑ d : Fin G.D, if f (e.ord o,d.succ) = none then 0 else 1 / (G.D : ℚ) from
            (slot_sum (fun d => f (e.ord o,d.succ))).symm]
        exact hmin _ ho
      have hd : (0 : ℚ) < G.D := by exact_mod_cast (show 0 < G.D by omega)
      have hb : B ≤ (avail o).card := by exact_mod_cast (div_le_div_iff_of_pos_right hd).mp ht
      obtain ⟨S,hsub,hb⟩ := Finset.exists_subset_card_eq hb
      exact ⟨S,hsub,fun _ => hb⟩
    · exact ⟨∅,Finset.empty_subset _,fun h0 => (ho h0).elim⟩
  choose S hS hB using pick
  let used : G.Vertex → G.Vertex → Prop
    | .inl o,v => ∃ d, f (e.ord o,d) = some (e.good v)
    | .inr (.inl g),v => c (e.gate g) = e.good v
    | .inr (.inr _),_ => False
  have unique : ∀ v w z, used v z → used w z → v = w := by
    rintro (o | g | l) (o' | g' | l') z hv hw
    · obtain ⟨d,hd⟩ := hv
      obtain ⟨d',hd'⟩ := hw
      exact congrArg Sum.inl (e.ord.injective (congrArg Prod.fst (hff _ _ _ hd hd')))
    · obtain ⟨d,hd⟩ := hv
      exact (hcf (e.gate g') (e.ord o,d) (hd.trans (congrArg some hw.symm))).elim
    · exact False.elim hw
    · obtain ⟨d,hd⟩ := hw
      exact (hcf (e.gate g) (e.ord o',d) (hd.trans (congrArg some hv.symm))).elim
    · have hg := e.gate.injective (ic (hv.trans hw.symm))
      rw [hg]
    · exact False.elim hw
    all_goals exact False.elim hv
  let out (o : G.Station) (d : Fin G.D) := G.outgoing o (e.seed.symm d)
  let R : G.Vertex → G.Vertex → Prop
    | .inl o,v => ∃ d ∈ S o, out o d = v
    | .inr (.inl g),v => used (.inr (.inl g)) v ∧ G.alternative g v
    | .inr (.inr _),_ => False
  have edge : ∀ v w, R v w → G.edge v w := by
    rintro (o | g | l) w hv
    · obtain ⟨d,_,rfl⟩ := hv
      exact ⟨e.seed.symm d,rfl⟩
    · exact hv.2
    · exact False.elim hv
  have sub : ∀ v w, R v w → used v w := by
    rintro (o | g | l) w hv
    · obtain ⟨d,hd,rfl⟩ := hv
      refine ⟨d.succ, ?_⟩
      have hs := (Finset.mem_filter.mp (hS _ hd)).2
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hs
      have he := hf _ _ ha
      have he' := (G.gift_next e h (e.ord o) d).symm.trans he
      rw [e.ord.symm_apply_apply] at he'
      exact ha.trans he'.symm
    · exact hv.1
    · exact False.elim hv
  have lost (v : G.Vertex) (hr : Relation.ReflTransGen R G.root v) : ¬ used v v := by
    intro hv
    rcases hr.cases_tail with rfl | ⟨w,_,hw⟩
    · obtain ⟨d,hd⟩ := hv
      have he := hf _ _ hd
      cases d using Fin.cases with
      | zero =>
        change (G.table e h).own (G.table e h).root = some _ at he
        rw [(G.table e h).emptyRoot] at he
        contradiction
      | succ d =>
        have he' := (G.gift_next e h (e.ord (.inl (0,0))) d).symm.trans he
        rw [e.ord.symm_apply_apply] at he'
        exact G.distinct _ _ (e.good.injective (Option.some.inj he'))
    · obtain rfl := unique _ _ _ (sub _ _ hw) hv
      have hh := G.edge_level (edge _ _ hw)
      omega
  refine ⟨R,⟨edge,fun a b v ha hb => unique a b v (sub _ _ ha) (sub _ _ hb)⟩,?_,?_⟩
  · intro o ho
    have he : f (e.ord o,0) = none := by
      cases he : f (e.ord o,0) with
      | none => rfl
      | some a =>
        have hh := G.owns e h (hf _ _ he)
        rw [e.ord.symm_apply_apply] at hh
        exact False.elim (lost (.inl o) ho ⟨0,he.trans (congrArg some hh.symm)⟩)
    change (out o '' (S o : Set (Fin G.D))).ncard = B
    have hi : Function.Injective (out o) := (G.outgoing_injective o).comp e.seed.symm.injective
    rw [Set.ncard_image_of_injective _ hi,
      Set.ncard_coe_finset, hB _ he]
  · intro g hg
    let v := e.good.symm (c (e.gate g))
    have hc' : v = .inr (.inl g) ∨ G.alternative g v := by
      have he := (G.mem_choices e h _ _).mp (hc (e.gate g))
      rw [e.gate.symm_apply_apply] at he
      exact he
    have hh : c (e.gate g) = e.good v := (e.good.apply_symm_apply _).symm
    have hh' : G.alternative g v := hc'.resolve_left (fun hv =>
      lost _ hg (hh.trans (congrArg e.good hv)))
    apply Set.ncard_eq_one.mpr
    refine ⟨v, ?_⟩
    ext w
    exact ⟨fun hw => e.good.injective (Eq.trans (Eq.symm hw.1) hh),
      fun hw => by obtain rfl : w = v := hw; exact ⟨hh,hh'⟩⟩

private theorem route_allocation (B : ℕ) (R : G.Vertex → G.Vertex → Prop) (hr : G.Route R B) :
    (G.table e h).feasible (B / (G.D : ℚ)) := by
  classical
  let reached := Relation.ReflTransGen R G.root
  let assigned (u v : G.Vertex) := (reached u ∧ R u v) ∨ (¬reached u ∧ u = v)
  have unique : ∀ u v w, assigned u w → assigned v w → u = v := by
    rintro u v w (⟨hu,hu'⟩ | ⟨hu,rfl⟩) (⟨hv,hv'⟩ | ⟨hv,rfl⟩)
    · exact hr.1.2 _ _ _ hu' hv'
    · exact (hv (Relation.ReflTransGen.tail hu hu')).elim
    · exact (hu (Relation.ReflTransGen.tail hv hv')).elim
    · rfl
  let gate (j : Fin e.N) : G.Vertex := .inr (.inl (e.gate.symm j))
  have existsGate (j : Fin e.N) : ∃ y, assigned (gate j) y := by
    by_cases hj : reached (gate j)
    · obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp (hr.2.2 _ hj)
      exact ⟨y, Or.inl ⟨hj, hy.symm.subset (Set.mem_singleton y)⟩⟩
    · exact ⟨gate j, Or.inr ⟨hj,rfl⟩⟩
  choose c hc using existsGate
  let f (s : (G.table e h).Slot) :=
    if ∃ a, (G.table e h).gift s = some a ∧
      assigned (.inl (e.ord.symm s.1)) (e.good.symm a) then (G.table e h).gift s else none
  have claim (s : (G.table e h).Slot) (a : (G.table e h).Good) :
      f s = some a ↔ (G.table e h).gift s = some a ∧
        assigned (.inl (e.ord.symm s.1)) (e.good.symm a) := by
    unfold f
    split
    · next hgood =>
      obtain ⟨b, hb, hs⟩ := hgood
      exact ⟨fun ha => ⟨ha, (Option.some.inj (hb.symm.trans ha)) ▸ hs⟩, And.left⟩
    · next hbad =>
      exact ⟨fun he => by contradiction, fun he => (hbad ⟨a,he⟩).elim⟩
  refine ⟨fun j => e.good (c j), f, ?_,?_,?_,?_,?_,?_⟩
  · intro j
    apply (G.mem_choices e h j _).mpr
    rw [e.good.symm_apply_apply]
    rcases hc j with ⟨_,he⟩ | ⟨_,he⟩
    · exact Or.inr (hr.1.1 _ _ he)
    · exact Or.inl he.symm
  · intro j j' he
    have hsame : c j = c j' := e.good.injective he
    have heq := unique _ _ _ (hc j) (hsame.symm ▸ hc j' : assigned (gate j') (c j))
    exact e.gate.symm.injective (Sum.inl.inj (Sum.inr.inj heq))
  · exact fun s a hsa => ((claim s a).mp hsa).1
  · rintro ⟨i,d⟩ ⟨j,r⟩ a hd hr'
    obtain ⟨hd,hd'⟩ := (claim _ _).mp hd
    obtain ⟨hr',hr''⟩ := (claim _ _).mp hr'
    obtain rfl : i = j := e.ord.symm.injective (Sum.inl.inj (unique _ _ _ hd' hr''))
    exact Prod.ext rfl (G.tableSeparated e h i d r a hd hr')
  · intro j s hjs
    have hh := ((claim _ _).mp hjs).2
    rw [e.good.symm_apply_apply] at hh
    have he := unique _ _ _ hh (hc j)
    exact Sum.inl_ne_inr he
  · intro i h₀
    let o := e.ord.symm i
    have ho : reached (.inl o) := by
      by_contra hn
      have hne : i ≠ e.ord (.inl (0,0)) := by
        intro hi
        apply hn
        dsimp only [o]
        rw [hi, e.ord.symm_apply_apply]
        exact Relation.ReflTransGen.refl
      have he : f (i,0) = some (e.good (.inl o)) := by
        apply (claim _ _).mpr
        refine ⟨?_,?_⟩
        · exact ite_eq_right hne
        · rw [e.good.symm_apply_apply]
          exact Or.inr ⟨hn,rfl⟩
      rw [h₀] at he
      contradiction
    let S : Finset (Fin G.D) := Finset.univ.filter (fun d => f (i,d.succ) ≠ none)
    have hs : B ≤ S.card := by
      rw [← hr.2.1 o ho, ← Set.ncard_coe_finset]
      have hc' : {v | R (.inl o) v} ⊆
          (fun d => G.outgoing o (e.seed.symm d)) '' (S : Set (Fin G.D)) := by
        intro v hv
        obtain ⟨a,rfl⟩ := hr.1.1 _ _ hv
        refine ⟨e.seed a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩, ?_⟩
        · have hs : f (i,(e.seed a).succ) = some (e.good (G.outgoing o a)) := by
            apply (claim _ _).mpr
            refine ⟨?_,?_⟩
            · exact (G.gift_next e h i (e.seed a)).trans
                (by rw [e.seed.symm_apply_apply]; rfl)
            · rw [e.good.symm_apply_apply]
              exact Or.inl ⟨ho,hv⟩
          rw [hs]
          exact Option.some_ne_none _
        · exact congrArg (G.outgoing o) (e.seed.symm_apply_apply a)
      exact (Set.ncard_le_ncard hc').trans Set.ncard_image_le
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans_eq
      (slot_sum (d := G.D) (m := e.M+1) (fun d => f (i,d.succ))).symm

theorem tableRegular (e : G.Numbering) (h : 1 < G.D) (B : ℕ) (_hb : 0 < B) (_hu : B ≤ G.D) :
    (G.table e h).feasible (B / (G.D : ℚ)) ↔
      ∃ R : G.Vertex → G.Vertex → Prop, G.Route R B := by
  constructor
  · exact G.allocation_route e h B
  · rintro ⟨R,hr⟩
    exact G.route_allocation e h B R hr

end SantaClaus.QueryNetwork
