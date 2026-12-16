import Algorithms.SC.UnitNetwork

/-! Walk until the first repeated vertex in the fractional subgraph. -/
noncomputable section
namespace SantaClaus

variable {V E : Type*}

structure FractionalWalk (N : UnitNetwork V E) (D : ℤ) (x : E → ℤ) where
  point : ℕ → V
  arc : ℕ → E
  step : ∀ i, N.traverses (point i) (arc i) (point (i+1))
  frac : ∀ i, UnitNetwork.fractional D x (arc i)
  noReturn : ∀ i, arc (i+1) ≠ arc i

variable {N : UnitNetwork V E} {D : ℤ} {x : E → ℤ}

theorem fractional_walk_exists [Fintype E] [DecidableEq V] {b : V → ℤ}
    (hx : N.feasible D b x) {e : E} (he : UnitNetwork.fractional D x e) :
    Nonempty (FractionalWalk N D x) := by
  let S := {p : V × E // N.touches p.1 p.2 ∧ UnitNetwork.fractional D x p.2}
  let initial : S := ⟨(N.src e, e), Or.inl rfl, he⟩
  have next (p : S) : ∃ q : S, N.traverses p.val.1 q.val.2 q.val.1 ∧ q.val.2 ≠ p.val.2 := by
    obtain ⟨f, hne, hf, ht⟩ := N.next_fractional hx p.property.2 p.property.1
    rcases ht with hs|hd
    · exact ⟨⟨(N.dst f, f), Or.inr rfl, hf⟩, Or.inl ⟨hs, rfl⟩, hne⟩
    · exact ⟨⟨(N.src f, f), Or.inl rfl, hf⟩, Or.inr ⟨hd, rfl⟩, hne⟩
  choose step hstep using next
  let w (i : ℕ) := step^[i] initial
  have hw (i : ℕ) : w (i+1) = step (w i) := Function.iterate_succ_apply' _ _ _
  refine ⟨⟨fun i => (w i).val.1, fun i => (w (i+1)).val.2,
    fun i => ?_, fun i => (w (i+1)).property.2, fun i => ?_⟩⟩
  · rw [hw i]
    exact (hstep (w i)).1
  · rw [hw (i+1)]
    exact (hstep (w (i+1))).2

theorem FractionalWalk.distinct_arcs (W : FractionalWalk N D x) {j : ℕ}
    (hs : ∀ k l, k < l → l < j → W.point k ≠ W.point l)
    {k l : ℕ} (hkl : k < l) (hl : l < j) : W.arc k ≠ W.arc l := by
  intro he
  have hk := W.step k
  rw [he] at hk
  have hn := hs k l hkl hl
  have hpt : W.point (k+1) = W.point l := by
    rcases hk with ⟨a,b⟩|⟨a,b⟩ <;> rcases W.step l with ⟨c,d⟩|⟨c,d⟩
    · exact False.elim (hn (a.symm.trans c))
    · exact b.symm.trans c
    · exact b.symm.trans c
    · exact False.elim (hn (a.symm.trans c))
  have hstep : k+1 = l := by
    by_contra h
    exact hs (k+1) l (by omega) hl hpt
  rw [← hstep] at he
  exact W.noReturn k he.symm

theorem FractionalWalk.incoming_distinct (W : FractionalWalk N D x) {i j : ℕ}
    (he : W.point i = W.point j)
    (hs : ∀ k l, k < l → l < j → W.point k ≠ W.point l)
    {k l : ℕ} (hik : i ≤ k) (hkl : k < l) (hl : l < j) :
    W.point (k+1) ≠ W.point (l+1) := by
  by_cases h : l+1 = j
  · rw [h, ← he]
    exact (hs i (k+1) (by omega) (by omega)).symm
  · exact hs (k+1) (l+1) (by omega) (by omega)

end SantaClaus
