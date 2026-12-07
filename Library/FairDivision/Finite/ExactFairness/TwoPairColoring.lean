import FairDivision.Finite.ExactFairness.TwoPairTransversal

/-!
# Two-coloring two pair partitions

A simultaneous transversal selects the first color. Each pair has
one selected and one unselected element, so its complement is the
second color. This packages the splitting property needed by the
recoloring argument.
-/

set_option autoImplicit false

namespace FairDivision

/-- A two-element fiber has one element in each color, where the first
color is the image of the Birkhoff transversal. -/
theorem exists_twoPair_coloring
    {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (a b : V → Fin m)
    (ha : ∀ i : Fin m,
      ((Finset.univ : Finset V).filter (fun x => a x = i)).card = 2)
    (hb : ∀ j : Fin m,
      ((Finset.univ : Finset V).filter (fun x => b x = j)).card = 2) :
    ∃ C : Finset V,
      (∀ i : Fin m,
        ((Finset.univ : Finset V).filter
          (fun x => a x = i ∧ x ∈ C)).card = 1 ∧
        ((Finset.univ : Finset V).filter
          (fun x => a x = i ∧ x ∉ C)).card = 1) ∧
      (∀ j : Fin m,
        ((Finset.univ : Finset V).filter
          (fun x => b x = j ∧ x ∈ C)).card = 1 ∧
        ((Finset.univ : Finset V).filter
          (fun x => b x = j ∧ x ∉ C)).card = 1) := by
  classical
  obtain ⟨σ, x, hx⟩ := exists_twoPair_transversal a b ha hb
  let C : Finset V := Finset.univ.image x
  have hfirstA (i : Fin m) :
      ((Finset.univ : Finset V).filter
        (fun y => a y = i ∧ y ∈ C)) = {x i} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h.2
      subst y
      have hki : k = i := (hx k).1.symm.trans h.1
      subst k
      rfl
    · intro hy
      subst y
      exact ⟨(hx i).1,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hfirstB (j : Fin m) :
      ((Finset.univ : Finset V).filter
        (fun y => b y = j ∧ y ∈ C)) = {x (σ.symm j)} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h.2
      subst y
      have hkj : σ k = j := (hx k).2.symm.trans h.1
      have hk : k = σ.symm j := by
        apply σ.injective
        simpa using hkj
      subst k
      rfl
    · intro hy
      subst y
      refine ⟨?_, Finset.mem_image.mpr
        ⟨σ.symm j, Finset.mem_univ _, rfl⟩⟩
      simpa using (hx (σ.symm j)).2
  refine ⟨C, ?_, ?_⟩
  · intro i
    have hyes : ((Finset.univ : Finset V).filter
        (fun y => a y = i ∧ y ∈ C)).card = 1 := by
      rw [hfirstA]
      simp
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V).filter (fun y => a y = i))
      (p := fun y => y ∈ C)
    have hyes' : (((Finset.univ : Finset V).filter
        (fun y => a y = i)).filter (fun y => y ∈ C)).card = 1 := by
      simpa [Finset.filter_filter, and_comm, and_left_comm, and_assoc] using hyes
    have hno : ((Finset.univ : Finset V).filter
        (fun y => a y = i ∧ y ∉ C)).card = 1 := by
      have hno' : (((Finset.univ : Finset V).filter
          (fun y => a y = i)).filter (fun y => y ∉ C)).card = 1 := by
        have hcard := ha i
        omega
      simpa [Finset.filter_filter, and_comm, and_left_comm, and_assoc] using hno'
    exact ⟨hyes, hno⟩
  · intro j
    have hyes : ((Finset.univ : Finset V).filter
        (fun y => b y = j ∧ y ∈ C)).card = 1 := by
      rw [hfirstB]
      simp
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V).filter (fun y => b y = j))
      (p := fun y => y ∈ C)
    have hyes' : (((Finset.univ : Finset V).filter
        (fun y => b y = j)).filter (fun y => y ∈ C)).card = 1 := by
      simpa [Finset.filter_filter, and_comm, and_left_comm, and_assoc] using hyes
    have hno : ((Finset.univ : Finset V).filter
        (fun y => b y = j ∧ y ∉ C)).card = 1 := by
      have hno' : (((Finset.univ : Finset V).filter
          (fun y => b y = j)).filter (fun y => y ∉ C)).card = 1 := by
        have hcard := hb j
        omega
      simpa [Finset.filter_filter, and_comm, and_left_comm, and_assoc] using hno'
    exact ⟨hyes, hno⟩

end FairDivision
