import Algorithms.SC.FractionalWalk

/-! The signed incidence vector of the first cycle has zero net flow.
At a designated sink there is at most one positive and one negative entry. -/
noncomputable section
namespace SantaClaus

variable {V E : Type*} {N : UnitNetwork V E} {D : ℤ} {x : E → ℤ}

structure FractionalCycle (N : UnitNetwork V E) (D : ℤ) (x : E → ℤ)
    extends FractionalWalk N D x where
  start : ℕ
  stop : ℕ
  nonempty : start < stop
  close : point start = point stop
  simple : ∀ k l, k < l → l < stop → point k ≠ point l

theorem fractional_cycle_exists [Fintype V] [Fintype E] [DecidableEq V] {b : V → ℤ}
    (hx : N.feasible D b x) {e : E} (he : UnitNetwork.fractional D x e) :
    ∃ C : FractionalCycle N D x, C.stop ≤ Fintype.card V := by
  obtain ⟨W⟩ := fractional_walk_exists hx he
  obtain ⟨i,j,hij,hj,heq,hs⟩ := first_collision W.point
  exact ⟨⟨W,i,j,hij,heq,hs⟩, hj⟩

variable (C : FractionalCycle N D x)

def FractionalCycle.steps : Finset ℕ := Finset.Ico C.start C.stop

theorem FractionalCycle.arc_injective {k l : ℕ}
    (hk : k ∈ C.steps) (hl : l ∈ C.steps) (he : C.arc k = C.arc l) : k = l := by
  have hk' := (Finset.mem_Ico.mp hk).2
  have hl' := (Finset.mem_Ico.mp hl).2
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (C.distinct_arcs C.simple h hl' he)
  · exact h
  · exact False.elim (C.distinct_arcs C.simple h hk' he.symm)

variable [DecidableEq V]

def FractionalCycle.sign (k : ℕ) : ℤ := if N.src (C.arc k) = C.point k then 1 else -1

theorem FractionalCycle.contribution (k : ℕ) (v : V) :
    C.sign k * N.arrival v (C.arc k) =
      (if C.point (k+1) = v then 1 else 0) - (if C.point k = v then 1 else 0) := by
  rcases C.step k with ⟨hs,ht⟩|⟨ht,hs⟩
  · simp [FractionalCycle.sign, UnitNetwork.arrival, hs, ht]
  · have hn : N.src (C.arc k) ≠ C.point k :=
      fun h => N.loopless _ (h.trans ht.symm)
    rw [FractionalCycle.sign, ite_eq_right hn, UnitNetwork.arrival, hs, ht]
    ring

theorem FractionalCycle.sink_sign (k : ℕ) (ht : N.dst (C.arc k) = N.sink) :
    (C.sign k = 1 ∧ C.point (k+1) = N.sink) ∨
    (C.sign k = -1 ∧ C.point k = N.sink) := by
  rcases C.step k with ⟨hs,hd⟩|⟨hd,hs⟩
  · exact Or.inl ⟨by simp [FractionalCycle.sign, hs], hd.symm.trans ht⟩
  · have hn : N.src (C.arc k) ≠ C.point k :=
      fun h => N.loopless _ (h.trans hd.symm)
    exact Or.inr ⟨by simp [FractionalCycle.sign, hn], hd.symm.trans ht⟩

end SantaClaus
