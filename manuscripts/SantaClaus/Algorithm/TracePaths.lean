import SantaClaus.Algorithm.OrderedRoute

/-! Read the ordered trail from each positive start in index order. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Relation
open scoped Classical
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {x : RootEdge s → ℚ}

def startList (x : RootEdge s → ℚ) : List (Agent s) :=
  (List.ofFn (fun i : Agent s => i)).filter fun i => decide (x (.inl i) = 1)

def orderedPath (x : RootEdge s → ℚ) (i : Agent s) : List (Good s) :=
  if h : ∃ gs, ∃ j, follows x i gs j ∧ j ∈ ending x then h.choose else []

def tracePaths (x : RootEdge s → ℚ) : List (TrailSC s) :=
  (startList x).map fun i => (i,orderedPath x i)

theorem startList_set (x : RootEdge s → ℚ) (i : Agent s) :
    i ∈ startList x ↔ i ∈ starting x := by
  simp [startList,starting,List.mem_ofFn]

theorem startList_nodup (x : RootEdge s → ℚ) : (startList x).Nodup := by
  exact (List.nodup_ofFn.mpr (fun _ _ h => h)).filter _

theorem RoundedRoot.read_ordered (r : RoundedRoot T x) (h : Feasible T)
    {i : Agent s} (hi : i ∈ starting x) :
    ∃ j, follows x i (orderedPath x i) j ∧ j ∈ ending x := by
  have he := r.ordered h hi
  rw [orderedPath,dite_eq_left he]
  exact he.choose_spec

theorem RoundedRoot.tracePaths_valid (r : RoundedRoot T x) (h : Feasible T) :
    initialSC s (tracePaths x) ∧
    (∀ t ∈ tracePaths x, ∃ i ∈ ending x, bigTrail s t.1 t.2 (some i)) ∧
    (∀ i ∈ ending x, ∃ t ∈ tracePaths x, bigTrail s t.1 t.2 (some i)) := by
  have hh (i : Agent s) : ∃ j, i ∈ starting x →
      follows x i (orderedPath x i) j ∧ j ∈ ending x := by
    by_cases hi : i ∈ starting x
    · obtain ⟨j,hj⟩ := r.read_ordered h hi
      exact ⟨j,fun _ => hj⟩
    · exact ⟨i,fun hk => (hi hk).elim⟩
  choose j hj using hh
  have hR (i : Agent s) (hi : i ∈ starting x) :=
    (r.start h (Finset.mem_filter.mp hi).2).1
  have himage : (starting x).image j = ending x := by
    have hinj : Set.InjOn j (starting x) := by
      intro i hi k hk he
      have hr := (hj i hi).1.reach.1
      rw [he] at hr
      exact r.separate (hR i hi) (hR k hk) hr (hj k hk).1.reach.1
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i hi => (hj i hi).2) ?_
    rw [Finset.card_image_of_injOn hinj,(r.count h).2,(r.count h).1]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · have he : (startList x).toFinset = starting x := by ext; simp [startList_set]
    rw [tracePaths,List.length_map,← List.toFinset_card_of_nodup (startList_nodup x),he]
    exact (r.count h).1
  · simpa [tracePaths, Function.comp_def] using startList_nodup x
  · rw [tracePaths,List.flatMap_map,List.nodup_flatMap]
    refine ⟨fun i hi => (hj i ((startList_set x i).mp hi)).1.nodup r h,
      (startList_nodup x).pairwise_of_forall_ne ?_⟩
    intro i hi k hk hne
    have hi' := (startList_set x i).mp hi
    have hk' := (startList_set x k).mp hk
    apply List.disjoint_left.mpr
    intro g hg hg'
    obtain ⟨u,hu,hru⟩ := (hj i hi').1.reach.2 g hg
    obtain ⟨v,hv,hrv⟩ := (hj k hk').1.reach.2 g hg'
    obtain rfl := (r.visited hu).2 v hv
    exact hne (r.separate (hR i hi') (hR k hk') hru hrv)
  · intro t ht
    obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ht
    exact hR i ((startList_set x i).mp hii)
  · intro t ht
    obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ht
    have he := hj i ((startList_set x i).mp hii)
    exact ⟨j i,he.2,he.1.valid r h⟩
  · intro l hl
    rw [←himage] at hl
    obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨(i,orderedPath x i), List.mem_map.mpr ⟨i,(startList_set x i).mpr hii,rfl⟩,
      (hj i hii).1.valid r h⟩

end SantaClaus
