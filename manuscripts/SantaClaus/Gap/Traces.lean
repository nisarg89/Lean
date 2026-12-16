import SantaClaus.Gap.Layered

/-! Recover a tuple of choices, seeds and claims from each reached terminal. -/
noncomputable section
namespace SantaClaus.QueryNetwork
variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P) [NeZero J]

private def trim {A : Type} [Zero A] (k : ℕ) (h : Fin J → A) : Fin J → A :=
  fun i => if i.val < k then h i else 0

private def padded {A : Type} [Zero A] (k : ℕ) (h : Fin J → A) :=
  ∀ i : Fin J, k ≤ i.val → h i = 0

omit [NeZero J] in
private theorem trim_eq {A : Type} [Zero A] {k : ℕ} {h : Fin J → A} (hh : padded k h) :
    trim k h = h := by
  funext i
  unfold trim
  split
  · rfl
  · exact (hh _ (by omega)).symm

omit [NeZero J] in
private theorem padded_next {A : Type} [Zero A] {i : Fin J} {h : Fin J → A}
    (hh : padded i.val h) (a : A) : padded (i.val+1) (Function.update h i a) := by
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by omega), hh j (by omega)]

omit [NeZero J] in
private theorem trim_update {A : Type} [Zero A] (i : Fin J) (h : Fin J → A)
    (a : A) {k : ℕ} (hk : k ≤ i.val) : trim k (Function.update h i a) = trim k h := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [trim, not_lt.mpr hk]
  · simp [trim, Function.update_of_ne hj]

/-- Each completed list records an actual incoming choice arc in R. -/
private def processed (R : G.Vertex → G.Vertex → Prop) (k : ℕ) (h : G.History) :=
  padded k h ∧ ∀ i : Fin J, i.val < k → ∃ x : Fin (G.count i),
    (h i).2.2 = recordY (G.localX i x) (h i).2.1 ∧
    G.choice i (trim i.val h) (h i).1 x ∈ G.reached R (3*i.val+2) ∧
    R (G.choice i (trim i.val h) (h i).1 x) (G.state (i.val+1) (trim (i.val+1) h))

private theorem processed_next (R : G.Vertex → G.Vertex → Prop)
    (i : Fin J) (h : G.History) (a : G.Token) (x : Fin (G.count i)) (z : G.Token)
    (hp : G.processed R i.val h) (hr : Relation.ReflTransGen R G.root (G.choice i h a x))
    (he : R (G.choice i h a x)
      (G.state (i.val+1) (Function.update h i (a,z,recordY (G.localX i x) z)))) :
    G.processed R (i.val+1) (Function.update h i (a,z,recordY (G.localX i x) z)) := by
  have hnew := padded_next hp.1 (a,z,recordY (G.localX i x) z)
  refine ⟨hnew,?_⟩
  intro j hj
  by_cases hji : j = i
  · subst j
    refine ⟨x,?_⟩
    rw [Function.update_self, trim_update _ _ _ le_rfl, trim_eq hp.1, trim_eq hnew]
    exact ⟨rfl, ⟨hr, rfl⟩, he⟩
  · rw [Function.update_of_ne hji, trim_update _ _ _ (by omega), trim_update _ _ _ (by omega)]
    exact hp.2 j (by omega)

private def invariant (R : G.Vertex → G.Vertex → Prop) : G.Vertex → Prop
  | .inl (.inl (i,h)) => G.processed R i.val h
  | .inr (.inl (.inl (i,h,_))) => G.processed R i.val h
  | .inl (.inr (.inl ⟨i,h,_,_⟩)) => G.processed R i.val h
  | .inl (.inr (.inr (i,h,t))) => G.processed R J h ∧ padded i.val t
  | .inr (.inl (.inr (h,_))) => G.processed R J h
  | .inr (.inr z) => ∃ h t, ∃ c : Fin J → Symbols p.r, G.processed R J h ∧
    (∀ i, c i ∈ p.W) ∧ (∑ i, c i) = 0 ∧ z = G.terminal h t c

private theorem invariant_of_reached (R : G.Vertex → G.Vertex → Prop) (ht : G.InTree R)
    {v : G.Vertex} (hr : Relation.ReflTransGen R G.root v) : G.invariant R v := by
  induction hr with
  | refl =>
    change G.processed R 0 0
    exact ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | @tail x y hr he ih =>
    have ha := ht.1 _ _ he
    rcases x with o | g | l
    · obtain ⟨z,rfl⟩ := ha
      rcases o with ⟨i,h⟩ | ⟨i,h,a,x⟩ | ⟨i,h,t⟩
      · exact ih
      · have hp := G.processed_next R i h a x z ih hr he
        simp only [outgoing, state]
        split
        · exact hp
        · rw [show i.val+1=J by omega] at hp
          exact ⟨hp, fun _ _ => rfl⟩
      · change G.processed R J h ∧ padded i.val t at ih
        simp only [outgoing, branch]
        split
        · exact ⟨ih.1,padded_next ih.2 z⟩
        · exact ih.1
    · rcases g with ⟨i,h,a⟩ | ⟨h,t⟩
      · obtain ⟨x,rfl⟩ := ha
        exact ih
      · obtain ⟨c,hc,hz,rfl⟩ := ha
        exact ⟨h,t,c,ih,hc,hz,rfl⟩
    · exact False.elim ha

private def data (a : GapPath G) : G.History :=
  fun i => (a.copyIdx i, a.seed i, recordY (G.localX i (a.choice i)) (a.seed i))

private def witnessed (R : G.Vertex → G.Vertex → Prop) (a : GapPath G) :=
  ∀ i : Fin J, G.choice i (trim i.val (G.data a)) (a.copyIdx i) (a.choice i)
      ∈ G.reached R (3*i.val+2) ∧
    R (G.choice i (trim i.val (G.data a)) (a.copyIdx i) (a.choice i))
      (G.state (i.val+1) (trim (i.val+1) (G.data a)))

private theorem trace_terminal (R : G.Vertex → G.Vertex → Prop) (ht : G.InTree R)
    (z : G.Leaf) (hr : Relation.ReflTransGen R G.root (G.leaf z)) :
    ∃ a : GapPath G, G.witnessed R a ∧ pathTerminal G a = z := by
  obtain ⟨h,t,c,hp,hc,hz,rfl⟩ := G.invariant_of_reached R ht hr
  choose x eq hreach hedge using (fun i : Fin J => hp.2 i i.isLt)
  let a : GapPath G := ⟨x,fun i => (h i).1,fun i => (h i).2.1,t,c,hc,hz⟩
  have he : G.data a = h := by
    funext i
    exact Prod.ext rfl (Prod.ext rfl (eq i).symm)
  refine ⟨a,?_,?_⟩
  · intro i
    rw [he]
    exact ⟨hreach i,hedge i⟩
  · exact (congrArg (fun v => G.terminal v t c) he)

private def unpack (u : Fin J → Option (G.Token × G.Token × G.Token)) : G.History :=
  fun i => (u i).getD 0

omit [NeZero J] in
private theorem unpack_state (a : GapPath G) (k : ℕ) :
    G.unpack (pathState G a k) = trim k (G.data a) := by
  funext i
  simp only [unpack, pathState, trim, data]
  split <;> rfl

omit [NeZero J] in
private theorem state_iff (a b : GapPath G) (k : ℕ) :
    pathState G a k = pathState G b k ↔ trim k (G.data a) = trim k (G.data b) := by
  constructor
  · intro e
    rw [← G.unpack_state, ← G.unpack_state, e]
  · intro e
    funext i
    by_cases hi : i.val < k
    · have he := congrFun e i
      simp only [trim, ite_eq_left hi] at he
      simp only [pathState, ite_eq_left hi, Option.some.injEq]
      exact he
    · simp [pathState, hi]

private theorem witnessed_unique (R : G.Vertex → G.Vertex → Prop) (ht : G.InTree R) :
    UniqueHistory G {a | G.witnessed R a} := by
  intro a ha b hb k e i hi
  have ee : trim (i.val+1) (G.data a) = trim (i.val+1) (G.data b) := by
    funext j
    have he := congrFun ((G.state_iff a b k).mp e) j
    by_cases hj : j.val < i.val+1
    · simpa only [trim, ite_eq_left hj, ite_eq_left (show j.val < k by omega)] using he
    · simp [trim, hj]
  have ha' := (ha i).2
  rw [ee] at ha'
  have he := ht.2 _ _ _ ha' (hb i).2
  simp [choice] at he
  exact he.2.2


theorem tracePaths (R : G.Vertex → G.Vertex → Prop) (ht : G.InTree R) :
    ∃ T : Set (GapPath G), UniqueHistory G T ∧
      (G.reached R (4*J+1)).ncard ≤ (pathTerminal G '' T).ncard ∧
      ((fun a => pathState G a J) '' T).ncard ≤ (G.reached R (3*J)).ncard ∧
      ∀ i, stageCount G T i ≤ (G.reached R (3*i.val+2)).ncard := by
  classical
  let _ : Finite G.Token := inferInstance
  let _ : Finite G.Digits := inferInstance
  let _ : Finite G.History := inferInstance
  let _ : Finite G.Station := inferInstance
  let _ : Finite G.Gate := inferInstance
  let _ : Finite G.Leaf := inferInstance
  let _ : Finite G.Vertex := inferInstance
  let T := {a | G.witnessed R a}
  refine ⟨T, G.witnessed_unique R ht, ?_, ?_, ?_⟩
  · have hs : G.reached R (4*J+1) ⊆ G.leaf '' (pathTerminal G '' T) := by
      rintro v ⟨hr,hv⟩
      rcases v with (⟨i,h⟩ | ⟨i,h,a,x⟩ | ⟨i,h,t⟩) | (⟨i,h,a⟩ | ⟨h,t⟩) | z
      all_goals try simp only [level] at hv; omega
      obtain ⟨a,ha,he⟩ := G.trace_terminal R ht z hr
      exact ⟨z,⟨a,ha,he⟩,rfl⟩
    exact (Set.ncard_le_ncard hs).trans Set.ncard_image_le
  · refine Set.ncard_le_ncard_of_injOn (fun u => G.state J (G.unpack u)) ?_ ?_
    · rintro _ ⟨a,ha,rfl⟩
      have hj : 0 < J := NeZero.pos J
      let i : Fin J := ⟨J-1,by omega⟩
      have hi : i.val+1 = J := Nat.sub_add_cancel hj
      have hr := (ha i).1.1.tail (ha i).2
      rw [hi] at hr
      rw [G.unpack_state]
      exact ⟨hr, by simp [state, digits, level]⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
      simp only [G.unpack_state] at he
      exact (G.state_iff a b J).mpr (G.state_injective J he)
  · intro i
    unfold stageCount
    refine Set.ncard_le_ncard_of_injOn
      (fun u => G.choice i (G.unpack u.1) u.2.1 u.2.2) ?_ ?_
    · rintro _ ⟨a,ha,rfl⟩
      rw [G.unpack_state]
      exact (ha i).1
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
      simp [choice, G.unpack_state] at he
      exact Prod.ext ((G.state_iff a b i.val).mpr he.1) (Prod.ext he.2.1 he.2.2)

-- uses: tracePaths rootedTreeBound
theorem graphBound (hp : p.Good) (hn : NoSelection G)
    (R : G.Vertex → G.Vertex → Prop) (ht : G.InTree R) :
    ((G.reached R (4*J+1)).ncard : ℝ) / G.D ^ (3*J) ≤
      (16384 : ℝ) ^ (-(p.r : ℝ) / 32) * (G.reached R (3*J)).ncard / G.D ^ (2*J) +
      (16384 : ℝ) ^ (-(2 : ℝ) * p.r) *
        ∑ i : Fin J, ((G.reached R (3*i.val+2)).ncard : ℝ) / G.D ^ (2*i.val+1) := by
  obtain ⟨T,hT,hl,hf,hc⟩ := G.tracePaths R ht
  calc
    _ ≤ ((pathTerminal G '' T).ncard : ℝ) / (G.D : ℝ) ^ (3*J) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
    _ ≤ _ := (rootedTreeBound G hp hn T hT).trans (by
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (by positivity)
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun i _ =>
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc i)) (by positivity))

end SantaClaus.QueryNetwork
