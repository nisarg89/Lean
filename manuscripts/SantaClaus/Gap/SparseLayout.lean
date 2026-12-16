import SantaClaus.Gap.QueryTag

/-! A common submatrix adapter for the XOR array and the equality blocks. -/
noncomputable section
namespace SantaClaus

structure SparseLayout (p : CodePair) (J d P : ℕ) where
  count : Fin J → ℕ
  row : Fin J → Fin d → Fin P
  col : Fin J → Fin d → Fin P
  rowInj : ∀ i, Function.Injective (row i)
  colInj : ∀ i, Function.Injective (col i)
  matrix : ∀ i, Fin (count i) → Fin P → Fin P → Symbols p.r
  coded : ∀ i a j k, matrix i a j k ∈ p.C
  support : ∀ i a j k, matrix i a j k ≠ 0 → j ∈ Set.range (row i) ∧ k ∈ Set.range (col i)
  bound : P ≤ J*(d+2)

namespace SparseLayout
variable {p : CodePair} {J d P : ℕ} (S : SparseLayout p J d P)

def pad (a : CodeField) (v : Symbols d) : Symbols (d+2) :=
  Fin.cons a (Fin.snoc v 0)

def localMatrix (i : Fin J) (a : Fin (S.count i)) : LocalArray p.r (d+1) :=
  fun t => Matrix.of (Fin.cons (0 : Symbols (d+2))
    (Fin.snoc (fun j => pad 0 (fun k => S.matrix i a (S.row i j) (S.col i k) t)) 0))

def left (x : Query p P) (i : Fin J) (t : Fin p.r) :=
  pad 0 (fun j => (x.1 (S.row i j)).val t)

def right (x : Query p P) (i : Fin J) (t : Fin p.r) :=
  pad 1 (fun k => (x.2 (S.col i k)).val t)

private theorem sumRestrict (f : Fin P → CodeField) (g : Fin d → Fin P)
    (hg : Function.Injective g) (hf : ∀ i, i ∉ Set.range g → f i = 0) :
    (∑ j, f (g j)) = ∑ i, f i := by
  rw [← Finset.sum_image hg.injOn]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ h => hf i (by simpa using h))

private theorem padDot (a b : CodeField) (u v : Symbols d) :
    dotProduct (pad a u) (pad b v) = a*b + dotProduct u v := by
  unfold dotProduct pad
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc,mul_zero,add_zero]

private theorem product (i : Fin J) (a : Fin (S.count i)) (x : Query p P) (t : Fin p.r) :
    (S.localMatrix i a t).mulVec (S.right x i t) =
      pad 0 (fun j => ∑ k, S.matrix i a (S.row i j) (S.col i k) t * (x.2 (S.col i k)).val t) := by
  funext b
  change dotProduct ((S.localMatrix i a t) b) (S.right x i t) = _
  refine Fin.cases ?_ (fun j => ?_) b
  · simp [localMatrix,pad, dotProduct]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [localMatrix,pad, dotProduct]
    · have he : S.localMatrix i a t k.castSucc.succ =
          pad 0 (fun l => S.matrix i a (S.row i k) (S.col i l) t) := by
        funext l
        simp only [localMatrix,Matrix.of_apply, Fin.cons_succ, Fin.snoc_castSucc]
      rw [he,right,padDot,zero_mul,zero_add]
      simp only [pad, Fin.cons_succ,Fin.snoc_castSucc,dotProduct]

theorem compatible (i : Fin J) (a : Fin (S.count i)) (x : Query p P) (t : Fin p.r) :
    dotProduct (S.left x i t) ((S.localMatrix i a t).mulVec (S.right x i t)) =
      bilinear (S.matrix i a) x t := by
  rw [product,left,padDot,mul_zero,zero_add]
  unfold dotProduct bilinear
  let f (j k : Fin P) := (x.1 j).val t * S.matrix i a j k t * (x.2 k).val t
  have zero (j k : Fin P) (h : S.matrix i a j k = 0) : f j k = 0 := by simp [f,h]
  have hr (j : Fin P) (hj : j ∉ Set.range (S.row i)) : (∑ k, f j k) = 0 :=
    Finset.sum_eq_zero fun k _ => zero j k (by
      by_contra hne
      exact hj (S.support i a j k hne).1)
  apply Eq.trans _ (sumRestrict (fun j => ∑ k, f j k) (S.row i) (S.rowInj i) hr)
  apply Finset.sum_congr rfl
  intro j _
  have hc (k : Fin P) (hk : k ∉ Set.range (S.col i)) : f (S.row i j) k = 0 :=
    zero _ k (by
      by_contra hne
      exact hk (S.support i a _ k hne).2)
  rw [Finset.mul_sum]
  simpa only [f,mul_assoc] using sumRestrict (f (S.row i j)) (S.col i) (S.colInj i) hc

def network (hp : p.Good) : QueryNetwork p J (d+1) P where
  count := S.count
  localX := S.localMatrix
  globalX := S.matrix
  u := S.left
  v := S.right
  first := fun _ _ _ => rfl
  coded := S.coded
  compatible := S.compatible
  tag := QueryTag.tag (p.rankBounds hp).1 S.bound
  balanced := QueryTag.balanced _ _ hp

end SparseLayout
end SantaClaus
