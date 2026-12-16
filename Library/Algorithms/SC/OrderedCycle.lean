import Algorithms.SC.FractionalCycle

/-! Break all ties by a fixed edge order. At position k the state is the
current vertex and the incoming edge, including a fictitious initial arrival. -/
noncomputable section
namespace SantaClaus
variable {V E : Type*} {N : UnitNetwork V E} {D : ℤ} {x : E → ℤ}

def UnitNetwork.eligible (N : UnitNetwork V E) (D : ℤ) (x : E → ℤ)
    (v : V) (prev e : E) : Prop :=
  e ≠ prev ∧ UnitNetwork.fractional D x e ∧ N.touches v e

structure OrderedCycle [Fintype V] (N : UnitNetwork V E) (D : ℤ) (x : E → ℤ) (rank : E → ℕ)
    extends FractionalCycle N D x where
  prev : ℕ → E
  initial : point 0 = N.src (prev 0)
  seed : UnitNetwork.fractional D x (prev 0)
  least : ∀ e, UnitNetwork.fractional D x e → rank (prev 0) ≤ rank e
  edge : ∀ k, prev (k+1) = arc k
  valid : ∀ k, N.eligible D x (point k) (prev k) (arc k)
  minimal : ∀ k e, N.eligible D x (point k) (prev k) e → rank (arc k) ≤ rank e
  bounded : stop ≤ Fintype.card V

variable [Fintype V] {rank : E → ℕ}

theorem ordered_cycle_exists [Fintype E] [DecidableEq V] {b : V → ℤ}
    (hx : N.feasible D b x) (hf : ∃ e, UnitNetwork.fractional D x e) (r : E → ℕ) :
    Nonempty (OrderedCycle N D x r) := by
  classical
  have best (p : E → Prop) (hp : ∃ e, p e) : ∃ e, p e ∧ ∀ f, p f → r e ≤ r f := by
    obtain ⟨e,he⟩ := hp
    obtain ⟨g,hg,hh⟩ := Finset.exists_min_image (Finset.univ.filter p) r
      ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    exact ⟨g,(Finset.mem_filter.mp hg).2,fun f h => hh f
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  obtain ⟨e,he,hle⟩ := best _ hf
  let S := {p : V × E // N.touches p.1 p.2 ∧ UnitNetwork.fractional D x p.2}
  let seed : S := ⟨(N.src e,e),Or.inl rfl,he⟩
  let good (p : S) := N.eligible D x p.val.1 p.val.2
  have nxt (p : S) : ∃ q : S, N.traverses p.val.1 q.val.2 q.val.1 ∧
      good p q.val.2 ∧ ∀ f, good p f → r q.val.2 ≤ r f := by
    obtain ⟨f,hf,hmin⟩ := best (good p) (N.next_fractional hx p.property.2 p.property.1)
    rcases hf.2.2 with hs|hd
    · exact ⟨⟨(N.dst f,f),Or.inr rfl,hf.2.1⟩,Or.inl ⟨hs,rfl⟩,hf,hmin⟩
    · exact ⟨⟨(N.src f,f),Or.inl rfl,hf.2.1⟩,Or.inr ⟨hd,rfl⟩,hf,hmin⟩
  choose step hs using nxt
  let w (k : ℕ) := step^[k] seed
  have hw (k : ℕ) : w (k+1) = step (w k) := Function.iterate_succ_apply' _ _ _
  obtain ⟨i,j,hij,hj,heq,hdis⟩ := first_collision (fun k => (w k).val.1)
  let walk : FractionalWalk N D x := {
    point := fun k => (w k).val.1
    arc := fun k => (w (k+1)).val.2
    step := fun k => by rw [hw k]; exact (hs _).1
    frac := fun k => (w (k+1)).property.2
    noReturn := fun k => by rw [hw (k+1)]; exact (hs _).2.1.1 }
  let cycle : FractionalCycle N D x := ⟨walk,i,j,hij,heq,hdis⟩
  refine ⟨⟨cycle,fun k => (w k).val.2,rfl,he,hle,fun _ => rfl,?_,?_,hj⟩⟩
  · intro k
    change good (w k) (w (k+1)).val.2
    rw [hw k]
    exact (hs _).2.1
  · intro k f hf
    change r (w (k+1)).val.2 ≤ _
    rw [hw k]
    exact (hs _).2.2 f hf

theorem OrderedCycle.next [DecidableEq V] (C : OrderedCycle N D x rank) (k : ℕ) :
    C.point (k+1) =
      if N.src (C.arc k) = C.point k then N.dst (C.arc k) else N.src (C.arc k) := by
  rcases C.step k with ⟨hs,ht⟩|⟨ht,hs⟩
  · rw [ite_eq_left hs,ht]
  · rw [ite_eq_right (fun h => N.loopless _ (h.trans ht.symm)),hs]

theorem OrderedCycle.stop_le (C : OrderedCycle N D x rank) {i j : ℕ}
    (hij : i < j) (he : C.point i = C.point j) : C.stop ≤ j := by
  exact le_of_not_gt fun h => C.simple i j hij h he

theorem OrderedCycle.start_le (C : OrderedCycle N D x rank) {i : ℕ}
    (he : C.point i = C.point C.stop) : C.start ≤ i := by
  exact le_of_not_gt fun h => C.simple i C.start h C.nonempty (he.trans C.close.symm)

end SantaClaus
