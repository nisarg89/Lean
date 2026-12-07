import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalHyperplaneGluing
import Mathlib.Tactic

/-!
# Finite rational affine selectors preserve a common Lipschitz constant

Each rational query chooses a leaf by finitely many affine halfspace tests.
At a zero test either Boolean branch is weakly admissible. If all leaves
weakly admissible at the same point have the same value, and every leaf has
the same coordinate Lipschitz bound, then the selected function has that
same bound. The proof inducts over the affine tests on convex prefix cells,
using an explicit rational crossing for each cut. Its constant is independent
of the number of tests and leaves. This is the generic finite-selector
lemma needed after expressing the actual route selector by affine tests.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace FiniteAffineGluing

open RationalHyperplaneGluing

/-- The literal closed-side Boolean test pattern. -/
def pattern {D : ℕ} (cuts : List (Cut D)) (x : Fin D → ℚ) : List Bool :=
  cuts.map (fun cut => decide (cut.eval x ≤ 0))

/-- A boundary point weakly admits both signs of every zero affine test. -/
def Admissible {D : ℕ} : List (Cut D) → (Fin D → ℚ) → List Bool → Prop
  | [], _, [] => True
  | cut :: cuts, x, bit :: bits => (if bit then cut.eval x ≤ 0 else 0 ≤ cut.eval x) ∧ Admissible cuts x bits
  | _, _, _ => False

/-- Evaluate all affine tests and select the corresponding actual leaf. -/
def select {D : ℕ} : List (Cut D) → (List Bool → (Fin D → ℚ) → Fin D → ℚ) → (Fin D → ℚ) → Fin D → ℚ
  | [], leaf, x => leaf [] x
  | cut :: cuts, leaf, x =>
      if cut.eval x ≤ 0 then select cuts (fun bits => leaf (true :: bits)) x
      else select cuts (fun bits => leaf (false :: bits)) x

theorem admissible_pattern {D : ℕ} (cuts : List (Cut D)) (x : Fin D → ℚ) :
    Admissible cuts x (pattern cuts x) := by
  induction cuts with
  | nil => trivial
  | cons cut cuts ih =>
      by_cases h : cut.eval x ≤ 0
      · simpa [pattern, Admissible, h] using And.intro h ih
      · have hNonnegative : 0 ≤ cut.eval x := (lt_of_not_ge h).le
        simpa [pattern, Admissible, h] using And.intro hNonnegative ih

theorem select_eq_leaf_pattern {D : ℕ} (cuts : List (Cut D))
    (leaf : List Bool → (Fin D → ℚ) → Fin D → ℚ) (x : Fin D → ℚ) :
    select cuts leaf x = leaf (pattern cuts x) x := by
  induction cuts generalizing leaf with
  | nil => rfl
  | cons cut cuts ih =>
      by_cases h : cut.eval x ≤ 0
      · simpa [select, h, pattern] using ih (fun bits => leaf (true :: bits))
      · simpa [select, h, pattern] using ih (fun bits => leaf (false :: bits))

/-- Full finite affine gluing on a rationally convex domain. The common
constant is unchanged, even when the finite leaf family is exponentially
large as a mathematical indexing object. -/
theorem select_close_on {D : ℕ} (cuts : List (Cut D))
    (domain : (Fin D → ℚ) → Prop)
    (hDomain : ∀ a b, domain a → domain b → ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t))
    (leaf : List Bool → (Fin D → ℚ) → Fin D → ℚ) (K : ℚ)
    (hLeaves : ∀ bits a b, domain a → domain b → ∀ δ, 0 ≤ δ → (∀ i, |a i - b i| ≤ δ) →
      ∀ i, |leaf bits a i - leaf bits b i| ≤ K * δ)
    (hCommon : ∀ a, domain a → ∀ bits bits', Admissible cuts a bits → Admissible cuts a bits' → leaf bits a = leaf bits' a)
    (x y : Fin D → ℚ) (hx : domain x) (hy : domain y)
    (δ : ℚ) (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin D) :
    |select cuts leaf x i - select cuts leaf y i| ≤ K * δ := by
  induction cuts generalizing domain leaf x y δ i with
  | nil => exact hLeaves [] x y hx hy δ hδ hClose i
  | cons cut cuts ih =>
      have hLeftDomain : ∀ a b, (domain a ∧ cut.eval a ≤ 0) → (domain b ∧ cut.eval b ≤ 0) →
          ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t) ∧ cut.eval (point a b t) ≤ 0 := by
        intro a b ha hb t ht0 ht1
        refine ⟨hDomain a b ha.1 hb.1 t ht0 ht1, ?_⟩
        rw [eval_point]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) ha.2)
          (mul_nonpos_of_nonneg_of_nonpos ht0 hb.2)
      have hRightDomain : ∀ a b, (domain a ∧ 0 ≤ cut.eval a) → (domain b ∧ 0 ≤ cut.eval b) →
          ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t) ∧ 0 ≤ cut.eval (point a b t) := by
        intro a b ha hb t ht0 ht1
        refine ⟨hDomain a b ha.1 hb.1 t ht0 ht1, ?_⟩
        rw [eval_point]
        exact add_nonneg (mul_nonneg (by linarith) ha.2) (mul_nonneg ht0 hb.2)
      have hLeft : ∀ a b, domain a → domain b → cut.eval a ≤ 0 → cut.eval b ≤ 0 →
          ∀ ε, 0 ≤ ε → (∀ j, |a j - b j| ≤ ε) →
          ∀ j, |select cuts (fun bits => leaf (true :: bits)) a j -
            select cuts (fun bits => leaf (true :: bits)) b j| ≤ K * ε := by
        intro a b ha hb hca hcb ε hε hab j
        apply ih (fun z => domain z ∧ cut.eval z ≤ 0) hLeftDomain (fun bits => leaf (true :: bits))
          (fun bits p q hp hq η hη hpq k => hLeaves (true :: bits) p q hp.1 hq.1 η hη hpq k)
          (fun z hz bits bits' hbits hbits' => hCommon z hz.1 (true :: bits) (true :: bits')
            ⟨hz.2, hbits⟩ ⟨hz.2, hbits'⟩) a b ⟨ha, hca⟩ ⟨hb, hcb⟩ ε hε hab j
      have hRight : ∀ a b, domain a → domain b → 0 ≤ cut.eval a → 0 ≤ cut.eval b →
          ∀ ε, 0 ≤ ε → (∀ j, |a j - b j| ≤ ε) →
          ∀ j, |select cuts (fun bits => leaf (false :: bits)) a j -
            select cuts (fun bits => leaf (false :: bits)) b j| ≤ K * ε := by
        intro a b ha hb hca hcb ε hε hab j
        apply ih (fun z => domain z ∧ 0 ≤ cut.eval z) hRightDomain (fun bits => leaf (false :: bits))
          (fun bits p q hp hq η hη hpq k => hLeaves (false :: bits) p q hp.1 hq.1 η hη hpq k)
          (fun z hz bits bits' hbits hbits' => hCommon z hz.1 (false :: bits) (false :: bits')
            ⟨hz.2, hbits⟩ ⟨hz.2, hbits'⟩) a b ⟨ha, hca⟩ ⟨hb, hcb⟩ ε hε hab j
      have hInterface : ∀ z, domain z → cut.eval z = 0 →
          select cuts (fun bits => leaf (true :: bits)) z = select cuts (fun bits => leaf (false :: bits)) z := by
        intro z hz hZero
        rw [select_eq_leaf_pattern, select_eq_leaf_pattern]
        exact hCommon z hz (true :: pattern cuts z) (false :: pattern cuts z)
          ⟨hZero.le, admissible_pattern cuts z⟩ ⟨hZero.ge, admissible_pattern cuts z⟩
      simpa only [select, ite_apply] using
        (piecewise_close_on cut (fun z => select cuts (fun bits => leaf (true :: bits)) z)
          (fun z => select cuts (fun bits => leaf (false :: bits)) z) K domain hDomain
          hLeft hRight hInterface x y hx hy δ hδ hClose i)

/-- Cube-specialized public endpoint of the finite affine selector lemma. -/
theorem select_close {D : ℕ} (cuts : List (Cut D))
    (leaf : List Bool → (Fin D → ℚ) → Fin D → ℚ) (K : ℚ)
    (hLeaves : ∀ bits x y, StrongSpernerDisplacement.InUnitCube x → StrongSpernerDisplacement.InUnitCube y →
      ∀ δ, 0 ≤ δ → (∀ i, |x i - y i| ≤ δ) → ∀ i, |leaf bits x i - leaf bits y i| ≤ K * δ)
    (hCommon : ∀ x, StrongSpernerDisplacement.InUnitCube x → ∀ bits bits',
      Admissible cuts x bits → Admissible cuts x bits' → leaf bits x = leaf bits' x)
    (x y : Fin D → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x) (hy : StrongSpernerDisplacement.InUnitCube y)
    (δ : ℚ) (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin D) :
    |select cuts leaf x i - select cuts leaf y i| ≤ K * δ :=
  select_close_on cuts StrongSpernerDisplacement.InUnitCube
    (fun a b ha hb t ht0 ht1 => point_in_cube a b ha hb t ht0 ht1)
    leaf K hLeaves hCommon x y hx hy δ hδ hClose i

end FiniteAffineGluing
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
