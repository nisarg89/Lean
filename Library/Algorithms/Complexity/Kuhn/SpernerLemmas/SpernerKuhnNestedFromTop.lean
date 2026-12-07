import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnRecursiveState
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacePoint

/-!
# A coherent nested Kuhn coloring from one proper top coloring

Restrict one top-dimensional Sperner coloring repeatedly to the zero face.
This produces the compatible family required by the dimension-recursive
Kuhn graph. The FE label procedure still has to construct the top coloring
from an input instance and establish a uniform FP label query.

The nested restriction and query identity have focused standard-axiom audits.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The coloring induced on each nonempty initial face of a top simplex. -/
def kuhnNestedColorAt {q : ℕ} :
    (n : ℕ) → SpernerColoring n q →
      (j : Fin n) → SpernerColoring (j.val + 1) q
  | 0, _, j => Fin.elim0 j
  | n + 1, C, j =>
      Fin.lastCases C
        (fun k => kuhnNestedColorAt n (kuhnFaceColor C) k) j

/-- Embed a point on a lower initial face into the top simplex. -/
def kuhnNestedPointAt {q : ℕ} :
    (n : ℕ) → (j : Fin n) → Pt (j.val + 1) q → Pt n q
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, p =>
      Fin.lastCases (fun x => x)
        (fun k x => kuhnFaceEmbed (kuhnNestedPointAt n k x)) j p

/-- A nested color query uses the same numeric color as the top coloring
after the computable sequence of zero-face embeddings. -/
theorem kuhnNestedColorAt_val_eq_top {q : ℕ} :
    ∀ (n : ℕ) (C : SpernerColoring n q) (j : Fin n)
      (p : Pt (j.val + 1) q),
      ((kuhnNestedColorAt n C j).color p).val =
        (C.color (kuhnNestedPointAt n j p)).val := by
  intro n
  induction n with
  | zero =>
      intro C j
      exact Fin.elim0 j
  | succ n ih =>
      intro C j p
      induction j using Fin.lastCases with
      | last =>
          simp [kuhnNestedColorAt, kuhnNestedPointAt]
      | cast k =>
          simpa [kuhnNestedColorAt, kuhnNestedPointAt, kuhnFaceColor] using
            (ih (kuhnFaceColor C) k p)

/-- Embedding an adjacent initial face and then the whole face is the same
point as embedding the original face. -/
theorem kuhnNestedPointAt_face {q : ℕ} :
    ∀ (n : ℕ) (j : Fin n) (hj : j.val + 1 < n)
      (p : Pt (j.val + 1) q),
      kuhnNestedPointAt n ⟨j.val + 1, hj⟩ (kuhnFaceEmbed p) =
        kuhnNestedPointAt n j p := by
  intro n
  induction n with
  | zero =>
      intro j
      exact Fin.elim0 j
  | succ n ih =>
      cases n with
      | zero =>
          intro j hj p
          have := j.isLt
          omega
      | succ m =>
          intro j hj p
          induction j using Fin.lastCases with
          | last =>
              simp at hj
          | cast k =>
              induction k using Fin.lastCases with
              | last =>
                  simp only [Fin.val_castSucc, Fin.val_last] at hj p ⊢
                  change kuhnNestedPointAt (m + 2) (Fin.last (m + 1))
                    (kuhnFaceEmbed p) =
                    kuhnNestedPointAt (m + 2) (Fin.castSucc (Fin.last m)) p
                  simp [kuhnNestedPointAt]
              | cast l =>
                  simp only [Fin.val_castSucc] at hj p ⊢
                  have hsmall : l.val + 1 < m + 1 := by
                    have := l.isLt
                    omega
                  change kuhnNestedPointAt (m + 2)
                    (Fin.castSucc (⟨l.val + 1, hsmall⟩ : Fin (m + 1)))
                    (kuhnFaceEmbed p) =
                    kuhnNestedPointAt (m + 2) (Fin.castSucc (Fin.castSucc l)) p
                  have hpoint := ih (Fin.castSucc l) hsmall p
                  simpa only [kuhnNestedPointAt, Fin.lastCases_castSucc, Fin.val_castSucc] using
                    congrArg kuhnFaceEmbed hpoint

/-- Adjacent initial-face restrictions agree pointwise. -/
theorem kuhnNestedColorAt_compatible {q : ℕ} :
    ∀ (n : ℕ) (C : SpernerColoring n q) (j : Fin n)
      (hj : j.val + 1 < n) (p : Pt (j.val + 1) q),
      (kuhnFaceColor (kuhnNestedColorAt n C ⟨j.val + 1, hj⟩)).color p =
        (kuhnNestedColorAt n C j).color p := by
  intro n C j hj p
  apply Fin.ext
  have hleft := kuhnNestedColorAt_val_eq_top n C
    (⟨j.val + 1, hj⟩ : Fin n) (kuhnFaceEmbed p)
  have hright := kuhnNestedColorAt_val_eq_top n C j p
  have hpoint := kuhnNestedPointAt_face n j hj p
  rw [hpoint] at hleft
  simpa [kuhnFaceColor] using hleft.trans hright.symm

/-- Every proper top coloring induces the coherent nested coloring consumed
by the finite directed Kuhn graph. -/
def kuhnNestedColoringFromTop {n q : ℕ}
    (C : SpernerColoring n q) : KuhnNestedColoring n q where
  color := kuhnNestedColorAt n C
  compatible := kuhnNestedColorAt_compatible n C

/-- A nested color query is exactly a query to the corresponding repeated
zero-face restriction of the top coloring. -/
theorem kuhnNestedColoringFromTop_color_val {n q : ℕ}
    (C : SpernerColoring n q) (j : Fin n) (p : Pt (j.val + 1) q) :
    (((kuhnNestedColoringFromTop C).color j).color p).val =
      (C.color (kuhnNestedPointAt n j p)).val :=
  kuhnNestedColorAt_val_eq_top n C j p

end FairDivision.FE
