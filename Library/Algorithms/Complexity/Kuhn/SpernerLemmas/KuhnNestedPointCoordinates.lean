import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedFromTop
import Mathlib.Tactic
/-! Coordinates of the original recursive face embedding. -/
set_option autoImplicit false
namespace FairDivision.FE.SpernerKuhnVertexQueryRAM
open FairDivision.FE CRNT.Analysis.SpernerN
/-- Literal zero extension of a point on an initial coordinate face. -/
def extendedCoordinate {n q : ℕ} (j : Fin n) (p : Pt (j.val + 1) q) (i : Fin (n + 1)) : ℕ :=
  if hi : i.val < j.val + 2 then p.1 ⟨i.val, hi⟩ else 0

/-- The existing recursive face embedding is exactly this zero extension. -/
theorem nestedPoint_coordinate {q : ℕ} :
    ∀ (n : ℕ) (j : Fin n) (p : Pt (j.val + 1) q) (i : Fin (n + 1)),
      (kuhnNestedPointAt n j p).1 i = extendedCoordinate j p i := by
  intro n
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
      intro j p i
      induction j using Fin.lastCases with
      | last =>
          simp [kuhnNestedPointAt, extendedCoordinate, i.isLt]
      | cast k =>
          rcases Fin.eq_castSucc_or_eq_last i with ⟨l,rfl⟩ | rfl
          · simpa [kuhnNestedPointAt, extendedCoordinate] using ih k p l
          · have hk := k.isLt
            simp [kuhnNestedPointAt, extendedCoordinate, kuhnFaceEmbed_last]

end FairDivision.FE.SpernerKuhnVertexQueryRAM
