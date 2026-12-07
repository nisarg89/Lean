import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementPatternFiber
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementPatternConvex

/-!
# Sign patterns of finite affine arrangements

A realized face is represented by its complete vector of negative, zero,
and positive affine-comparison signs. This module establishes the
geometric deletion–restriction recurrence for a convex search region.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The realized ternary sign patterns of a finite family of affine
forms on a convex region. -/
noncomputable def affineSignPatterns
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) {k : ℕ} (forms : Fin k → V →ᵃ[ℝ] ℝ) :
    Finset (Fin k → Ordering) := by
  classical
  exact Finset.univ.filter fun s =>
    ∃ x ∈ C, ∀ i, HoldsSign (s i) (forms i x)

/-- The old patterns whose fiber meets the zero hyperplane of a newly
inserted form. -/
noncomputable def affineZeroPatterns
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) {k : ℕ} (old : Fin k → V →ᵃ[ℝ] ℝ)
    (new : V →ᵃ[ℝ] ℝ) : Finset (Fin k → Ordering) := by
  classical
  exact Finset.univ.filter fun s =>
    ∃ x ∈ C, (∀ i, HoldsSign (s i) (old i x)) ∧ new x = 0

/-- Adding one affine form creates at most one old face plus two extra
faces for each old face met by the new zero hyperplane. -/
theorem card_affineSignPatterns_succ_le
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) (hC : Convex ℝ C) {k : ℕ}
    (forms : Fin (k + 1) → V →ᵃ[ℝ] ℝ) :
    (affineSignPatterns C forms).card ≤
      (affineSignPatterns C (fun i : Fin k => forms i.castSucc)).card +
      2 * (affineZeroPatterns C
        (fun i : Fin k => forms i.castSucc) (forms (Fin.last k))).card := by
  classical
  let S := affineSignPatterns C forms
  let old : Fin k → V →ᵃ[ℝ] ℝ := fun i => forms i.castSucc
  let new : V →ᵃ[ℝ] ℝ := forms (Fin.last k)
  let P : Finset (Fin k → Ordering) := S.image Fin.init
  let Z : Finset (Fin k → Ordering) :=
    (S.filter fun s => s (Fin.last k) = .eq).image Fin.init
  have hdet : ∀ a ∈ S, ∀ b ∈ S,
      Fin.init a = Fin.init b →
      a (Fin.last k) = b (Fin.last k) → a = b := by
    intro a _ b _ hinit hlast
    calc
      a = Fin.snoc (Fin.init a) (a (Fin.last k)) :=
        (Fin.snoc_init_self a).symm
      _ = Fin.snoc (Fin.init b) (b (Fin.last k)) := by rw [hinit, hlast]
      _ = b := Fin.snoc_init_self b
  have hzero : ∀ a ∈ S, ∀ b ∈ S,
      Fin.init a = Fin.init b →
      a (Fin.last k) = .lt → b (Fin.last k) = .gt →
      ∃ c ∈ S, Fin.init c = Fin.init a ∧ c (Fin.last k) = .eq := by
    intro a ha b hb hp hlt hgt
    obtain ⟨x, hxC, hx⟩ :=
      (Finset.mem_filter.mp ha).2
    obtain ⟨y, hyC, hy⟩ :=
      (Finset.mem_filter.mp hb).2
    have hxs : ∀ i : Fin k, HoldsSign ((Fin.init a) i) (old i x) := by
      intro i
      simpa [old, Fin.init] using hx i.castSucc
    have hys : ∀ i : Fin k, HoldsSign ((Fin.init a) i) (old i y) := by
      intro i
      have hi : a i.castSucc = b i.castSucc := by
        simpa [Fin.init] using congrFun hp i
      change HoldsSign (a i.castSucc) ((forms i.castSucc) y)
      rw [hi]
      exact hy i.castSucc
    have hneg : new x < 0 := by
      have hi := hx (Fin.last k)
      simpa [new, HoldsSign, hlt] using hi
    have hpos : 0 < new y := by
      have hi := hy (Fin.last k)
      simpa [new, HoldsSign, hgt] using hi
    obtain ⟨z, hzC, hzold, hznew⟩ :=
      exists_zero_in_convex_sign_fiber C hC old new (Fin.init a)
        x y hxC hyC hxs hys hneg hpos
    let c : Fin (k + 1) → Ordering := Fin.snoc (Fin.init a) .eq
    have hc : c ∈ S := by
      change c ∈ affineSignPatterns C forms
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, z, hzC, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [c, new, HoldsSign] using hznew
      · simpa [c, old] using hzold j
    exact ⟨c, hc, by simp [c], by simp [c]⟩
  have hcount : S.card ≤ P.card + 2 * Z.card :=
    card_ternary_patterns_le_projection_add_two_zero S Fin.init
      (fun s => s (Fin.last k)) hdet hzero
  have hP : P = affineSignPatterns C old := by
    ext s
    constructor
    · intro hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x, hxC, hx⟩ := (Finset.mem_filter.mp ha).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, x, hxC, ?_⟩
      intro i
      simpa [old, Fin.init] using hx i.castSucc
    · intro hs
      obtain ⟨x, hxC, hx⟩ := (Finset.mem_filter.mp hs).2
      let a : Fin (k + 1) → Ordering :=
        Fin.snoc s (compare (new x) 0)
      apply Finset.mem_image.mpr
      refine ⟨a, ?_, by simp [a]⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, x, hxC, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [a, new] using holdsSign_compare (new x)
      · simpa [a, old] using hx j
  have hZ : Z = affineZeroPatterns C old new := by
    ext s
    constructor
    · intro hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      have haS := (Finset.mem_filter.mp ha).1
      have haeq := (Finset.mem_filter.mp ha).2
      obtain ⟨x, hxC, hx⟩ := (Finset.mem_filter.mp haS).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, x, hxC, ?_, ?_⟩
      · intro i
        simpa [old, Fin.init] using hx i.castSucc
      · have hi := hx (Fin.last k)
        simpa [new, HoldsSign, haeq] using hi
    · intro hs
      obtain ⟨x, hxC, hx, hnew⟩ := (Finset.mem_filter.mp hs).2
      let a : Fin (k + 1) → Ordering := Fin.snoc s .eq
      apply Finset.mem_image.mpr
      refine ⟨a, ?_, by simp [a]⟩
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, x, hxC, ?_⟩
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [a, new, HoldsSign] using hnew
        · simpa [a, old] using hx j
      · simp [a]
  change S.card ≤ (affineSignPatterns C old).card +
    2 * (affineZeroPatterns C old new).card
  simpa only [← hP, ← hZ] using hcount

end FairDivision.FE
