import SantaClaus.Appendix.Orientation

/-! A single traversal for every good. A pending edge carries the set of goods
that survived along the path to its parent, and the first color on that path.
The vertex and depth identify the probability-space coordinates in the proof.
Neither field is needed by the word implementation. -/
namespace SantaClaus
noncomputable section
open Classical

structure PendingEdge (I : Inst) where
  parent : ColorVertex I.n
  depth : ℕ
  color : Fin I.n
  first : Option (Fin I.n)
  live : Finset (Fin I.m)

abbrev TicketTable (I : Inst) := Fin I.m → Fin I.n → ℕ

variable {I : Inst}

def initialEdge (I : Inst) (j : Fin I.n) : PendingEdge I :=
  ⟨1,0,j,none,Finset.univ⟩

def initialQueue (I : Inst) : List (PendingEdge I) :=
  (List.finRange I.n).map (initialEdge I)

def PendingEdge.coord (e : PendingEdge I) := edgeAt e.color e.parent
def PendingEdge.cone (e : PendingEdge I) := childEdges e.parent e.color
def PendingEdge.branch (e : PendingEdge I) := e.first.getD e.color
def PendingEdge.survivors (e : PendingEdge I) (B : Finset (Fin I.m)) := e.live ∩ B
def PendingEdge.allowed (e : PendingEdge I) :=
  (List.finRange I.n).filter fun j => decide (j ≠ e.color)

def PendingEdge.child (e : PendingEdge I) (B : Finset (Fin I.m)) (j : Fin I.n) : PendingEdge I :=
  ⟨colorStep e.color * e.parent,e.depth+1,j,some e.branch,e.survivors B⟩

def PendingEdge.children (e : PendingEdge I) (B : Finset (Fin I.m)) : List (PendingEdge I) :=
  if e.survivors B = ∅ then [] else e.allowed.map (e.child B)

def PendingEdge.save (e : PendingEdge I) (R : Requested I) (B : Finset (Fin I.m)) : Requested I :=
  if e.first = none then Function.update R e.color B else R

def PendingEdge.earned (e : PendingEdge I) (B : Finset (Fin I.m)) : TicketTable I :=
  fun g i => if i = e.branch ∧ g ∈ e.survivors B then 1 else 0

/-- An edge label is observed once. Only its intersection with the surviving
goods propagates. Edges outside that intersection have no further descendants. -/
inductive Explored (ω : Labeling I) :
    ℕ → Finset (ColorEdge I.n) → List (PendingEdge I) → Requested I → TicketTable I → Prop where
  | root : Explored ω 0 ∅ (initialQueue I) (fun _ => ∅) 0
  | next {n F e q R T} (h : Explored ω n F (e :: q) R T) :
      Explored ω (n+1) (insert e.coord F) (e.children (ω e.coord) ++ q)
        (e.save R (ω e.coord)) (T + e.earned (ω e.coord))

def PendingEdge.valid (e : PendingEdge I) : Prop :=
  (reducedVertex e.parent).fstIdx ≠ some e.color ∧
  (e.first = none → e.parent = 1)

structure SeparateQueue (F : Finset (ColorEdge I.n)) (q : List (PendingEdge I)) : Prop where
  valid : ∀ e ∈ q, e.valid
  fresh : ∀ e ∈ q, ∀ z ∈ F, z ∉ e.cone
  separate : q.Pairwise fun e f => Disjoint e.cone f.cone

-- uses: outwardRoot disjointChildren
theorem initialQueue_separate (I : Inst) : SeparateQueue ∅ (initialQueue I) := by
  have hr := (outwardRoot I.n).1
  constructor
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact ⟨hr j (Finset.mem_univ _),fun _ => rfl⟩
  · simp
  · rw [initialQueue,List.pairwise_map]
    exact (List.nodup_finRange I.n).imp fun {i j} h =>
      disjointChildren (hr i (Finset.mem_univ _)) (hr j (Finset.mem_univ _)) h

theorem PendingEdge.mem_children {e f : PendingEdge I} {B : Finset (Fin I.m)}
    (h : f ∈ e.children B) :
    e.survivors B ≠ ∅ ∧ ∃ j, j ≠ e.color ∧ f = e.child B j := by
  unfold children at h
  split at h
  · simp at h
  · rename_i hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨hs,j,of_decide_eq_true (List.mem_filter.mp hj).2,rfl⟩

-- uses: outwardStep
theorem PendingEdge.child_valid {e : PendingEdge I} (he : e.valid) (B : Finset (Fin I.m))
    {j : Fin I.n} (hj : j ≠ e.color) : (e.child B j).valid := by
  have hv : Outward e.parent {e.color} ∅ := by simp [Outward,he.1]
  have hc := (outwardStep hv (Finset.mem_singleton_self _)).2
  exact ⟨hc.1 j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩),by simp [child]⟩

-- uses: PendingEdge.mem_children PendingEdge.child_valid disjointChildren coneStep
theorem SeparateQueue.next {F : Finset (ColorEdge I.n)} {e : PendingEdge I}
    {q : List (PendingEdge I)} (h : SeparateQueue F (e :: q)) (B : Finset (Fin I.m)) :
    SeparateQueue (insert e.coord F) (e.children B ++ q) := by
  have he := h.valid e (List.mem_cons_self ..)
  obtain ⟨hs,hq⟩ := List.pairwise_cons.mp h.separate
  have hc (f : PendingEdge I) (hf : f ∈ e.children B) :
      f.valid ∧ f.cone ⊆ coneEdges (colorStep e.color * e.parent) := by
    obtain ⟨_,j,hj,rfl⟩ := PendingEdge.mem_children hf
    have hv := PendingEdge.child_valid he B hj
    exact ⟨hv,(coneStep hv.1).1⟩
  have hm (f : PendingEdge I) (hf : f ∈ e.children B) : f.cone ⊆ e.cone :=
    fun _ hz => Set.mem_insert_of_mem _ ((hc f hf).2 hz)
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with h1 | h1
    · exact (hc f h1).1
    · exact h.valid f (List.mem_cons_of_mem _ h1)
  · intro f hf z hz hz'
    rcases List.mem_append.mp hf with h1 | h1
    · rcases Finset.mem_insert.mp hz with rfl | h2
      · exact (coneStep he.1).2 e.color ((hc f h1).2 hz')
      · exact h.fresh e (List.mem_cons_self ..) z h2 (hm f h1 hz')
    · rcases Finset.mem_insert.mp hz with rfl | h2
      · exact Set.disjoint_left.mp (hs f h1) (Set.mem_insert _ _) hz'
      · exact h.fresh f (List.mem_cons_of_mem _ h1) z h2 hz'
  · refine List.pairwise_append.mpr ⟨?_,hq,fun f hf z hz => Disjoint.mono_left (hm f hf) (hs z hz)⟩
    rw [PendingEdge.children]
    split
    · simp
    rw [List.pairwise_map]
    have hn : e.allowed.Nodup := (List.nodup_finRange _).filter _
    apply List.Pairwise.imp_of_mem _ hn
    intro j k hj hk hne
    exact disjointChildren
      (PendingEdge.child_valid he B (of_decide_eq_true (List.mem_filter.mp hj).2)).1
      (PendingEdge.child_valid he B (of_decide_eq_true (List.mem_filter.mp hk).2)).1 hne

-- uses: initialQueue_separate SeparateQueue.next
theorem Explored.separate {ω : Labeling I} {n F q R T} (h : Explored ω n F q R T) :
    SeparateQueue F q := by
  induction h with
  | root => exact initialQueue_separate I
  | next _ ih => exact ih.next _

-- uses: Explored.separate
theorem Explored.fresh {ω : Labeling I} {n F e q R T} (h : Explored ω n F (e :: q) R T) :
    e.coord ∉ F := by
  intro hf
  exact h.separate.fresh e (List.mem_cons_self ..) e.coord hf (Set.mem_insert _ _)

theorem Explored.local {ω η : Labeling I} {n F q R T} (h : Explored ω n F q R T)
    (he : Set.EqOn ω η F) : Explored η n F q R T := by
  induction h with
  | root => exact .root
  | @next n F e q R T h ih =>
    have hz : ω e.coord = η e.coord := he (Finset.mem_insert_self ..)
    rw [hz]
    exact .next (ih fun _ ha => he (Finset.mem_insert_of_mem ha))

-- uses: Explored.separate
theorem Explored.rootLabels {ω : Labeling I} {n F q R T} (h : Explored ω n F q R T)
    (i : Fin I.n) : R i = rootRequests I ω i ∨ initialEdge I i ∈ q := by
  induction h with
  | root => exact .inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  | @next n F e q R T h ih =>
    have hv := h.separate.valid e (List.mem_cons_self ..)
    by_cases hs : e.first = none ∧ i = e.color
    · left
      rw [PendingEdge.save,ite_eq_left hs.1,hs.2,Function.update_self,
        rootRequests,PendingEdge.coord,hv.2 hs.1]
    have he : e.save R (ω e.coord) i = R i := by
      rw [PendingEdge.save]
      split
      · rename_i hf
        exact Function.update_of_ne (fun he => hs ⟨hf,he⟩) _ _
      · rfl
    rw [he]
    rcases ih with ih | ih
    · exact .inl ih
    rcases List.mem_cons.mp ih with hi | hi
    · subst e
      exact (hs ⟨rfl,rfl⟩).elim
    · exact .inr (List.mem_append_right _ hi)

/-- Residual contribution of this edge to the tally truncated at depth D+1. -/
def PendingEdge.due (e : PendingEdge I) (ω : Labeling I) (D : ℕ) : TicketTable I :=
  fun g i => if i = e.branch ∧ g ∈ e.survivors (ω e.coord)
    then visits g (D-e.depth) (colorStep e.color * e.parent) (Finset.univ.erase e.color) ∅ ω
    else 0

def outstanding (q : List (PendingEdge I)) (ω : Labeling I) (D : ℕ) : TicketTable I :=
  fun g i => (q.map fun e => e.due ω D g i).sum

theorem initialOutstanding (ω : Labeling I) (D : ℕ) (g : Fin I.m) (i : Fin I.n) :
    outstanding (initialQueue I) ω D g i = branchTickets ω D g i := by
  rw [outstanding,initialQueue,List.map_map,← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange,Finset.sum_eq_single i]
  · simp [initialEdge,PendingEdge.due,PendingEdge.branch,PendingEdge.survivors,
      PendingEdge.coord,branchTickets]
  · intro j _ hj
    simp [initialEdge,PendingEdge.due,PendingEdge.branch,Ne.symm hj]
  · simp

-- uses: visits_insert
theorem PendingEdge.expand (e : PendingEdge I) (ω : Labeling I) {D : ℕ} (hd : e.depth < D)
    (g : Fin I.m) (i : Fin I.n) :
    e.due ω D g i = e.earned (ω e.coord) g i +
      outstanding (e.children (ω e.coord)) ω D g i := by
  let B := ω e.coord
  by_cases hs : e.survivors B = ∅
  · simp [due,earned,outstanding,children,← show B = ω e.coord from rfl,hs]
  have hset : e.allowed.toFinset = Finset.univ.erase e.color := by
    ext j
    simp [allowed]
  have hnd : e.allowed.Nodup := (List.nodup_finRange I.n).filter _
  change e.due ω D g i = e.earned B g i + outstanding (e.children B) ω D g i
  rw [children,ite_eq_right hs,outstanding,List.map_map,← List.sum_toFinset _ hnd,hset]
  have hd' : D - e.depth = D - (e.depth+1) + 1 := by omega
  by_cases hi : i = e.branch
  · by_cases hg : g ∈ e.survivors B
    · have hu : g ∈ e.survivors (ω e.coord) := hg
      rw [due,ite_eq_left ⟨hi,hu⟩,hd',visits,earned,ite_eq_left ⟨hi,hg⟩]
      congr 1
      · simp [prefixKept]
      · apply Finset.sum_congr rfl
        intro j _
        rw [visits_insert]
        simp [due,child,branch,coord,survivors,hi,show g ∈ e.live ∩ B from hg]
    · have hu : g ∉ e.survivors (ω e.coord) := hg
      simp only [due,earned,Function.comp_apply,child,hi,hu,hg]
      simp [survivors,child,show g ∉ e.live ∩ B from hg]
  · simp [due,earned,child,branch,show i ≠ e.first.getD e.color from hi]

-- uses: PendingEdge.mem_children
theorem Explored.depth {ω : Labeling I} {n F q R T} (h : Explored ω n F q R T) :
    ∀ e ∈ q, e.depth ≤ n := by
  induction h with
  | root =>
    intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact le_rfl
  | @next n F e q R T h ih =>
    intro f hf
    rcases List.mem_append.mp hf with h1 | h1
    · obtain ⟨_,j,hj,rfl⟩ := PendingEdge.mem_children h1
      exact Nat.succ_le_succ (ih e (List.mem_cons_self ..))
    · exact Nat.le.step (ih f (List.mem_cons_of_mem _ h1))

-- uses: initialOutstanding PendingEdge.expand Explored.depth
theorem Explored.balance {ω : Labeling I} {n F q R T} (h : Explored ω n F q R T)
    {D : ℕ} (hd : n ≤ D) (g : Fin I.m) (i : Fin I.n) :
    T g i + outstanding q ω D g i = branchTickets ω D g i := by
  induction h with
  | root => simpa using initialOutstanding ω D g i
  | @next n F e q R T h ih =>
    have he := h.depth e (List.mem_cons_self ..)
    have hb := ih (Nat.le_of_succ_le hd)
    simp only [outstanding,List.map_cons,List.sum_cons] at hb
    rw [e.expand ω (by omega)] at hb
    simp only [Pi.add_apply,outstanding,List.map_append,List.sum_append,add_assoc] at *
    exact hb

theorem PendingEdge.length_children (e : PendingEdge I) (B : Finset (Fin I.m)) :
    (e.children B).length ≤ I.n * ∑ g, ∑ i, e.earned B g i := by
  rw [children]
  split
  · simp
  rename_i hs
  obtain ⟨g,hg⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  have ht : 1 ≤ ∑ g, ∑ i, e.earned B g i := by
    have h1 : 1 ≤ ∑ i, e.earned B g i := by
      calc
        _ = e.earned B g e.branch := by simp [earned,hg]
        _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact h1.trans (Finset.single_le_sum (f := fun g => ∑ i, e.earned B g i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g))
  rw [List.length_map]
  have hlen : e.allowed.length ≤ I.n := by
    simpa [allowed] using (List.length_filter_le (fun j => decide (j ≠ e.color)) (List.finRange I.n))
  exact hlen.trans (Nat.le_mul_of_pos_right _ ht)

-- uses: PendingEdge.length_children
theorem Explored.progress {ω : Labeling I} {n F q R T} (h : Explored ω n F q R T) :
    n + q.length ≤ I.n + I.n * ∑ g, ∑ i, T g i := by
  induction h with
  | root => simp [initialQueue]
  | @next n F e q R T h ih =>
    have hc := e.length_children (ω e.coord)
    simp only [List.length_cons] at ih
    simp only [List.length_append, Pi.add_apply,Finset.sum_add_distrib,Nat.mul_add]
    omega

-- uses: Explored.balance Explored.progress ticketList_length
theorem Explored.bound {ω : Labeling I} {n F q R T} (h : Explored ω n F q R T) :
    n + q.length ≤ I.n + I.n * ∑ g, visits g (n+1) 1 Finset.univ ∅ ω := by
  refine h.progress.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)) _)
  intro g _
  rw [← ticketList_length]
  simp only [ticketList,List.length_cons,List.length_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply,List.length_replicate]
  apply Nat.le_succ_of_le
  apply Finset.sum_le_sum
  intro i _
  rw [← h.balance (le_refl n) g i]
  exact Nat.le_add_right _ _

-- uses: Explored.balance
theorem Explored.finished {ω : Labeling I} {n F R T} (h : Explored ω n F [] R T)
    {D : ℕ} (hd : n ≤ D) (g : Fin I.m) (i : Fin I.n) :
    T g i = branchTickets ω D g i := by
  simpa [outstanding] using h.balance hd g i

end
end SantaClaus
