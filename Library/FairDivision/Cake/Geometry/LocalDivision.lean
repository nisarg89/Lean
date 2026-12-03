import FairDivision.Cake.Geometry.Concatenation

/-! Complete connected divisions of subintervals with disjoint rosters. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open FairDivision.Cake Set

def LocalDivision {n : ℕ} (roster : Finset (Agent n)) (I : Interval) (D : Division n) : Prop :=
  D.Connected ∧
  (∀ j : Fin D.1, (D.2 j).1 ∈ roster ∧ (D.2 j).2.points ⊆ I.points) ∧
  ∀ x ∈ I.points, ∃! j : Fin D.1, x ∈ (D.2 j).2.points

namespace LocalDivision

def singleton {n : ℕ} (i : Agent n) (I : Interval) : Division n :=
  ⟨1, fun _ => (i, I)⟩

@[simp] theorem singleton_piece {n : ℕ} (i j : Agent n) (I : Interval) :
    (singleton i I).piece j = if i = j then I.points else ∅ := by
  classical
  change (⋃ _ : Fin 1, if i = j then I.points else ∅) = _
  ext x
  rw [Set.mem_iUnion]
  exact ⟨fun h => h.choose_spec, fun h => ⟨(0 : Fin 1), h⟩⟩

theorem singleton_spec {n : ℕ} (i : Agent n) (I : Interval) :
    LocalDivision {i} I (singleton i I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hij : i = j
    · exact Or.inr ⟨I, by simp [hij]⟩
    · exact Or.inl (by simp [hij])
  · intro j
    exact ⟨Finset.mem_singleton_self _, subset_rfl⟩
  · intro x hx
    change ∃! j : Fin 1, x ∈ I.points
    exact ⟨0, hx, fun j _ => Subsingleton.elim j 0⟩

theorem piece_empty_off_roster {n : ℕ} {roster : Finset (Agent n)} {I : Interval} {D : Division n}
    (hD : LocalDivision roster I D) {i : Agent n} (hi : i ∉ roster) : D.piece i = ∅ := by
  simp [Division.piece, show ∀ j : Fin D.1, (D.2 j).1 ≠ i from
    fun j h => hi (h ▸ (hD.2.1 j).1)]

theorem append_piece {n : ℕ} (D G : Division n) (i : Agent n) :
    (Concatenation.append D G).piece i = D.piece i ∪ G.piece i := by
  ext x
  simp only [Division.piece, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    change Fin (D.1 + G.1) at j
    induction j using Fin.addCases with
    | left z => exact Or.inl ⟨z, by simpa [Concatenation.append] using hj⟩
    | right z => exact Or.inr ⟨z, by simpa [Concatenation.append] using hj⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd G.1 j, by simpa [Concatenation.append] using hj⟩
    · exact ⟨Fin.natAdd D.1 j, by simpa [Concatenation.append] using hj⟩

theorem append {n : ℕ} {a b : Finset (Agent n)} {I L R : Interval} {D G : Division n}
    (hD : LocalDivision a L D) (hG : LocalDivision b R G)
    (hd : Disjoint a b) (hsep : Disjoint L.points R.points)
    (hcover : L.points ∪ R.points = I.points) :
    LocalDivision (a ∪ b) I (Concatenation.append D G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [append_piece]
    by_cases hi : i ∈ a
    · rw [piece_empty_off_roster hG (Finset.disjoint_left.mp hd hi), union_empty]
      exact hD.1 i
    · rw [piece_empty_off_roster hD hi, empty_union]
      exact hG.1 i
  · intro j
    change Fin (D.1 + G.1) at j
    induction j using Fin.addCases with
    | left u =>
      have := hD.2.1 u
      simpa [Concatenation.append] using
        And.intro (Finset.mem_union_left b this.1) (this.2.trans (hcover ▸ subset_union_left))
    | right u =>
      have := hG.2.1 u
      simpa [Concatenation.append] using
        And.intro (Finset.mem_union_right a this.1) (this.2.trans (hcover ▸ subset_union_right))
  · intro x hx
    rw [← hcover] at hx
    rcases hx with hL | hR
    · obtain ⟨u, hu, hu'⟩ := hD.2.2 x hL
      refine ⟨Fin.castAdd G.1 u, by simpa [Concatenation.append] using hu, ?_⟩
      intro j hj
      change Fin (D.1 + G.1) at j
      induction j using Fin.addCases with
      | left z =>
        have : z = u := hu' z (by simpa [Concatenation.append] using hj)
        exact congrArg (Fin.castAdd G.1) this
      | right z =>
        have : x ∈ (G.2 z).2.points := by simpa [Concatenation.append] using hj
        exact (Set.disjoint_left.mp hsep hL ((hG.2.1 z).2 this)).elim
    · obtain ⟨u, hu, hu'⟩ := hG.2.2 x hR
      refine ⟨Fin.natAdd D.1 u, by simpa [Concatenation.append] using hu, ?_⟩
      intro j hj
      change Fin (D.1 + G.1) at j
      induction j using Fin.addCases with
      | left z =>
        have : x ∈ (D.2 z).2.points := by simpa [Concatenation.append] using hj
        exact (Set.disjoint_left.mp hsep ((hD.2.1 z).2 this) hR).elim
      | right z =>
        have : z = u := hu' z (by simpa [Concatenation.append] using hj)
        exact congrArg (Fin.natAdd D.1) this

end LocalDivision

end FairDivision.Cake
