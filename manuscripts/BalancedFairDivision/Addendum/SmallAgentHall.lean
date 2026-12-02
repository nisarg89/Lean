import BalancedFairDivision.Addendum.Definitions
import FairDivision.Finite.PositiveBirkhoffMatching

/-! The finite part of the Hall obstruction lemma, before geometric realization. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallAgentHall

/-- A position is safe for an agent at every vertex, against every other position.
This is the deletion-witness form of the manuscript's `D_i(σ)`. -/
def CommonSafe {n m : ℕ} (v : Finset (Fin m) → ℝ)
    (face : Finset (Allocation n m)) (position : Fin n) : Prop :=
  ∀ A ∈ face, ∀ other : Fin n, ∃ ownDelete otherDelete : Finset (Fin m),
    CanDeleteOne ownDelete (bundle A position) ∧
    CanDeleteOne otherDelete (bundle A other) ∧
    v (bundle A other \ otherDelete) ≤ v (bundle A position \ ownDelete)

private theorem exists_min_deletion {m : ℕ} (v : Finset (Fin m) → ℝ)
    (B : Finset (Fin m)) :
    ∃ D, CanDeleteOne D B ∧
      ∀ E, CanDeleteOne E B → v (B \ D) ≤ v (B \ E) := by
  classical
  let deletions := B.powerset.filter (fun D => D.card ≤ 1)
  have hmem (D : Finset (Fin m)) : D ∈ deletions ↔ CanDeleteOne D B := by
    simp [deletions, CanDeleteOne]
  have hnonempty : deletions.Nonempty :=
    ⟨∅, (hmem ∅).2 ⟨Finset.empty_subset _, by simp⟩⟩
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image deletions (fun E => v (B \ E)) hnonempty
  exact ⟨D, (hmem D).1 hD, fun E hE => hmin E ((hmem E).2 hE)⟩

private theorem inter_deletion {m : ℕ} (B C : Finset (Fin m)) :
    B \ (B \ C) = B ∩ C := by
  ext item
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Every agent has a common safe position on a nonempty, pairwise one-close face. -/
theorem exists_commonSafe {n m : ℕ} (v : Finset (Fin m) → ℝ)
    (face : Finset (Allocation n m)) (hne : face.Nonempty) (agent : Fin n)
    (hclose : ∀ A ∈ face, ∀ B ∈ face, ∀ s : Fin n,
      (bundle A s \ bundle B s).card ≤ 1) :
    ∃ s, CommonSafe v face s := by
  classical
  choose lower hlower hmin using (fun B : Finset (Fin m) => exists_min_deletion v B)
  let score (vertexPosition : Allocation n m × Fin n) : ℝ :=
    v (bundle vertexPosition.1 vertexPosition.2 \ lower (bundle vertexPosition.1 vertexPosition.2))
  obtain ⟨vertex, hvertex⟩ := hne
  obtain ⟨⟨A, position⟩, hApos, hmax⟩ :=
    Finset.exists_max_image (face ×ˢ Finset.univ) score
      ⟨(vertex, agent), Finset.mem_product.mpr ⟨hvertex, Finset.mem_univ _⟩⟩
  have hA := (Finset.mem_product.mp hApos).1
  refine ⟨position, ?_⟩
  intro B hB other
  refine ⟨bundle B position \ bundle A position, lower (bundle B other),
    ⟨Finset.sdiff_subset, hclose B hB A hA position⟩, hlower _, ?_⟩
  have hle := hmax (B, other) (Finset.mem_product.mpr ⟨hB, Finset.mem_univ _⟩)
  have hinter := hmin (bundle A position) (bundle A position \ bundle B position)
    ⟨Finset.sdiff_subset, hclose A hA B hB position⟩
  rw [inter_deletion, Finset.inter_comm (bundle A position)] at hinter
  rw [inter_deletion]
  exact hle.trans hinter

/-- A supported doubly stochastic matrix yields one position assignment which
is EF[1,1] at every vertex of the face. The permutation maps agents to positions. -/
theorem exists_isEF11_of_doublyStochastic {n m : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (face : Finset (Allocation n m))
  (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ doublyStochastic ℝ (Fin n))
    (hsupport : ∀ i s, 0 < M i s → CommonSafe (v i) face s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ A ∈ face,
      IsEF11 v (fun item => σ.symm (A item)) := by
  obtain ⟨σ, hσ⟩ := FairDivision.Finite.exists_positive_matching_of_doublyStochastic M hM
  refine ⟨σ, fun A hA => ?_⟩
  have hbundle (i : Fin n) : bundle (fun item => σ.symm (A item)) i = bundle A (σ i) := by
    ext item
    simp [bundle, Equiv.symm_apply_eq]
  intro i j
  rw [hbundle i, hbundle j]
  exact hsupport i (σ i) (hσ i) A hA (σ j)

end FairDivision.BF.Addendum.SmallAgentHall
