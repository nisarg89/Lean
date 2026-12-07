import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementSignPatterns

/-!
# Constant insertion in an affine arrangement

If a newly inserted affine form has zero linear part, it has the same value
throughout the ambient space. It cannot split an old sign face.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Adding a constant affine comparison does not increase the number of
realized sign faces, including zero faces. -/
theorem card_affineSignPatterns_succ_le_of_linear_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) {k : ℕ}
    (forms : Fin (k + 1) → V →ᵃ[ℝ] ℝ)
    (hlin : (forms (Fin.last k)).linear = 0) :
    (affineSignPatterns C forms).card ≤
      (affineSignPatterns C (fun i : Fin k => forms i.castSucc)).card := by
  classical
  let S := affineSignPatterns C forms
  let new : V →ᵃ[ℝ] ℝ := forms (Fin.last k)
  have hconst (x : V) : new x = new 0 := by
    calc
      new x = new (x +ᵥ (0 : V)) := by simp
      _ = new.linear x +ᵥ new 0 := new.map_vadd 0 x
      _ = new 0 := by simp [new, hlin]
  have hinj : Set.InjOn Fin.init (↑S : Set (Fin (k + 1) → Ordering)) := by
    intro a ha b hb heq
    have hlast (s : Fin (k + 1) → Ordering) (hs : s ∈ S) :
        s (Fin.last k) = compare (new 0) 0 := by
      obtain ⟨x, _, hx⟩ := (Finset.mem_filter.mp hs).2
      have hsign : HoldsSign (s (Fin.last k)) (new 0) := by
        simpa [new, hconst x] using hx (Fin.last k)
      exact (compare_eq_of_holdsSign _ _ hsign).symm
    calc
      a = Fin.snoc (Fin.init a) (a (Fin.last k)) :=
        (Fin.snoc_init_self a).symm
      _ = Fin.snoc (Fin.init b) (b (Fin.last k)) := by
        rw [heq, hlast a ha, hlast b hb]
      _ = b := Fin.snoc_init_self b
  have hproj : S.image Fin.init ⊆
      affineSignPatterns C (fun i : Fin k => forms i.castSucc) := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨x, hxC, hx⟩ := (Finset.mem_filter.mp ha).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, x, hxC, ?_⟩
    intro i
    simpa [Fin.init] using hx i.castSucc
  calc
    S.card = (S.image Fin.init).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (affineSignPatterns C
        (fun i : Fin k => forms i.castSucc)).card :=
      Finset.card_le_card hproj

end FairDivision.FE
