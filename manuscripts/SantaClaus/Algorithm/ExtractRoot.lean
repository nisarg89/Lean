import SantaClaus.Algorithm.RootLabels
import SantaClaus.Algorithm.RootRoutes

/-! The integral support, after ignoring circulations, supplies exactly the
prescribed number of initial paths with the prescribed terminal labels. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Relation
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {x : RootEdge s → ℚ}

theorem RoundedRoot.extract (r : RoundedRoot T x) (h : Feasible T) :
    ∃ p, initialSC s p ∧
      (∀ t ∈ p, ∃ i ∈ ending x, bigTrail s t.1 t.2 (some i)) ∧
      (∀ i ∈ ending x, ∃ t ∈ p, bigTrail s t.1 t.2 (some i)) := by
  let S := starting x
  have hi (i : Agent s) (hS : i ∈ S) := r.start h (Finset.mem_filter.mp hS).2
  have hx (i : Agent s) :
      ∃ (gs : List (Good s)) (e : Agent s), i ∈ S →
        bigTrail s i gs (some e) ∧ gs.Nodup ∧ ReflTransGen (rootStep x) i e ∧
          e ∈ ending x ∧ ∀ g ∈ gs, ∃ j, rootVisitWeight x j g = 1 ∧ ReflTransGen (rootStep x) i j := by
    by_cases hS : i ∈ S
    · have hn (k : Agent s) (_ : k ∈ Finset.univ) : ¬ rootStep x k i := by
        rintro ⟨g,_,hg⟩
        exact s.unmatched _ (hi i hS).1 g hg
      obtain ⟨gs,e,hb,hd,hr,he,hv⟩ := r.trace h _ i (Finset.mem_univ _) (hi i hS).2 hn
        (fun _ _ _ _ => Finset.mem_univ _)
      exact ⟨gs,e,fun _ => ⟨hb,hd,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,
        fun g hg => by simpa using hv g hg⟩⟩
    · exact ⟨[],i,fun h' => (hS h').elim⟩
  choose gs e hs using hx
  have hinj : Set.InjOn e S := by
    intro i h₁ j h₂ he
    have he' := (hs i h₁).2.2.1
    rw [he] at he'
    exact r.separate (hi i h₁).1 (hi j h₂).1 he' (hs j h₂).2.2.1
  have image : S.image e = ending x := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i hi' => (hs i hi').2.2.2.1) ?_
    rw [Finset.card_image_of_injOn hinj, (r.count h).2]
    exact (r.count h).1.ge
  refine ⟨S.toList.map fun i => (i,gs i), ⟨?_,?_,?_,?_⟩,?_,?_⟩
  · simp [S,(r.count h).1]
  · simpa [Function.comp_def] using S.nodup_toList
  · rw [List.flatMap_map,List.nodup_flatMap]
    refine ⟨fun i hii => (hs i (Finset.mem_toList.mp hii)).2.1,
      S.nodup_toList.pairwise_of_forall_ne ?_⟩
    intro i hii j hjj hij
    have h₁ := Finset.mem_toList.mp hii
    have h₂ := Finset.mem_toList.mp hjj
    apply List.disjoint_left.mpr
    intro g hgi hgj
    obtain ⟨k,hk,hrk⟩ := (hs i h₁).2.2.2.2 g hgi
    obtain ⟨l,hl,hrl⟩ := (hs j h₂).2.2.2.2 g hgj
    obtain rfl := (r.visited hk).2 l hl
    exact hij (r.separate (hi i h₁).1 (hi j h₂).1 hrk hrl)
  · intro t ht
    obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ht
    exact (hi i (Finset.mem_toList.mp hii)).1
  · intro t ht
    obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ht
    have he := hs i (Finset.mem_toList.mp hii)
    exact ⟨e i, he.2.2.2.1, he.1⟩
  · intro j hj
    rw [←image] at hj
    obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(i,gs i), List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hii,rfl⟩,(hs i hii).1⟩

theorem initial_paths {A : Parts s} (h : Feasible T) (a : ExchangeTree.Partition T A) :
    ∃ (p : List (TrailSC s)) (E : Finset (Agent s)), initialSC s p ∧
      (∀ t ∈ p, ∃ i ∈ E, bigTrail s t.1 t.2 (some i)) ∧
      (∀ i ∈ E, ∃ t ∈ p, bigTrail s t.1 t.2 (some i)) ∧
      (∀ i ∈ E, 0 < (T [i]).mass) ∧
      selectionMark T A (fun i => if i ∈ E then 1 else 0) (meanSchedule T) < 1 := by
  let D := arcDen (rootRat (T []))
  obtain ⟨y,k,_,_,r,hm⟩ := round_root h a
  let x (e : RootEdge s) : ℚ := (y e : ℚ) / D
  change RoundedRoot T x at r
  obtain ⟨p,hp,hp₁,hp₂⟩ := r.extract h
  refine ⟨p,ending x,hp,hp₁,hp₂,?_,?_⟩
  · intro i hi
    have hx : x (rootExit s i) = 1 := (Finset.mem_filter.mp hi).2
    rw [h.child [] s.depth.1 i]
    refine lt_of_le_of_ne ((h.localFlow [] (Nat.zero_le _)).endAt i) ?_
    intro he
    exact zero_ne_one ((r.keep (rootExit s i) he.symm).symm.trans hx)
  · have he : (fun i => if i ∈ ending x then (1:ℝ) else 0) =
        fun i => (y (rootExit s i) : ℝ) / D := by
      funext i
      have hq : (x (rootExit s i) : ℝ) = (y (rootExit s i) : ℝ) / D := by
        unfold x
        push_cast
        rfl
      rw [← hq]
      rcases r.binary (rootExit s i) with hi|hi <;> simp [ending,hi]
    rw [he]
    exact hm

end SantaClaus
