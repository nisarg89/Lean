import LiteralWords
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-! A list traversal for evaluating a physical score without repeated word indexing. -/

set_option autoImplicit false

namespace Physical

open scoped BigOperators

private def fixedGrades (w : PairBound.Word) : List Nat :=
  ((w.toList ++ List.replicate 64 0).take 64).map (· % 128)

private theorem length_fixedGrades (w : PairBound.Word) : (fixedGrades w).length = 64 := by
  simp [fixedGrades]

private theorem get_fixedGrades (w : PairBound.Word) (x : V) :
    (fixedGrades w)[x.val]'(by rw [length_fixedGrades]; exact x.isLt) =
      (w[x.val]?.getD 0) % 128 := by
  simp only [fixedGrades, List.getElem_map, List.getElem_take]
  by_cases hx : x.val < w.size
  · have h : x.val < w.toList.length := by simpa using hx
    rw [List.getElem_append_left h, getElem?_pos w x.val hx]
    simp
  · have h : w.toList.length ≤ x.val := by simpa using Nat.le_of_not_gt hx
    rw [List.getElem_append_right h, getElem?_neg w x.val hx]
    simp only [List.getElem_replicate, Nat.zero_mod, Option.getD_none]

private def grades (b : Board) (f : Face) (m : V → Bool) (side : Bool) : List Nat :=
  if b.free then List.ofFn fun v : V => if m v then f.h % 128 else f.g % 128
  else fixedGrades (if side then f.right else f.left)

private theorem length_grades (b : Board) (f : Face) (m : V → Bool) (side : Bool) :
    (grades b f m side).length = 64 := by
  simp only [grades]
  split <;> simp [length_fixedGrades]

private theorem get_grades (b : Board) (f : Face) (m : V → Bool) (side : Bool) (x : V) :
    (grades b f m side)[x.val]'(by rw [length_grades]; exact x.isLt) =
      rawGrade b f m (side, x) := by
  classical
  cases hf : b.free
  · simp [grades, rawGrade, hf, get_fixedGrades]
  · simp only [grades, rawGrade, hf, ite_true, List.getElem_ofFn, Fin.eta]
    split <;> rfl

private def zipCredit (h a b : List Nat) : List Nat :=
  List.zipWith (fun h (a, b) => PairBound.credit h a b) h (List.zip a b)

private theorem sum_zipCredit (b : Board) (h a a' : Face) (mk l r : V → Bool) (side : Bool) :
    (zipCredit (grades b h mk side) (grades b a l side) (grades b a' r side)).sum =
      ∑ x : V, PairBound.credit (rawGrade b h mk (side, x))
        (rawGrade b a l (side, x)) (rawGrade b a' r (side, x)) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [zipCredit, length_grades]
  · intro i h₁ h₂
    simp only [List.length_ofFn] at h₂
    simp only [zipCredit, List.getElem_zipWith, List.getElem_zip, List.getElem_ofFn]
    rw [get_grades b h mk side ⟨i, h₂⟩, get_grades b a l side ⟨i, h₂⟩,
      get_grades b a' r side ⟨i, h₂⟩]

/-- Evaluate the same score as `literalScore` by reading each fixed grade word once. -/
def fastScore (b : Board) (h : K) (a a' : Face) (l r : V → Bool)
    (ix bits : Nat) : Nat :=
  let f := responseFace b h ix
  let score (side : Bool) := (zipCredit (grades b f (fun v => bits.testBit v.val) side)
    (grades b a l side) (grades b a' r side)).sum
  if b.free then (b.leftWeight + b.rightWeight) * score false
  else (if b.leftWeight = 0 then 0 else b.leftWeight * score false) +
    (if b.rightWeight = 0 then 0 else b.rightWeight * score true)

theorem fastScore_eq_literalScore (b : Board) (h : K) (a a' : Face) (l r : V → Bool)
    (ix bits : Nat) : fastScore b h a a' l r ix bits = literalScore b h a a' l r ix bits := by
  unfold fastScore literalScore
  dsimp only
  simp only [sum_zipCredit]
  cases hf : b.free
  · simp
  · simp only [hf, ite_true, rawGrade]
    rw [Nat.add_mul]
    split_ifs <;> simp_all

end Physical
