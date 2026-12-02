import FairDivision.Topology.ThreeTorusObstruction.Parity.Local
import Mathlib.Algebra.BigOperators.Intervals

/-! Sum local parity identities over square and cube grids. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.Topology.ThreeTorusObstruction.Parity

private theorem bit_sub_eq_add (a b : Bit) : a - b = a + b := by
  calc
    a - b = a - b + (b + b) := by rw [bit_add_self, add_zero]
    _ = a + b := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

theorem telescopes (N : ℕ) (f : ℕ → Bit) :
    (∑ k ∈ Finset.range N, (f k + f (k + 1))) = f 0 + f N := by
  have h := Finset.sum_range_succ_sub_sum (n := N) f
  rw [Finset.sum_range_succ', bit_sub_eq_add] at h
  rw [Finset.sum_add_distrib]
  calc
    _ = (∑ k ∈ Finset.range N, f k) + (∑ k ∈ Finset.range N, f (k + 1)) + (f 0 + f 0) := by
      simp
    _ = _ := by
      convert congrArg (fun x => x + f 0) h using 1 <;> ac_rfl

theorem edgeCoboundary_squareCount (N : ℕ) (f : EdgeCochain) (g : ℕ → ℕ → Label) :
    squareCount N (edgeCoboundary f) g =
      segmentCount N f (g 0) + segmentCount N f (g N) +
      segmentCount N f (fun i => g i 0) + segmentCount N f (fun i => g i N) := by
  have hlocal (a b c d : Label) : square (edgeCoboundary f) a b c d =
      (f a b + f c d) + (f a c + f b d) := by
    calc
      _ = (f a b + f c d) + (f a c + f b d) + (f a d + f a d) := by
        unfold square edgeCoboundary
        ac_rfl
      _ = _ := by simp
  have hHoriz :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (f (g i j) (g (i + 1) j) + f (g i (j + 1)) (g (i + 1) (j + 1)))) =
      segmentCount N f (fun i => g i 0) + segmentCount N f (fun i => g i N) := by
    calc
      _ = ∑ i ∈ Finset.range N, (f (g i 0) (g (i + 1) 0) + f (g i N) (g (i + 1) N)) :=
        Finset.sum_congr rfl (fun i _ => telescopes N (fun j => f (g i j) (g (i + 1) j)))
      _ = _ := Finset.sum_add_distrib
  have hVert :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (f (g i j) (g i (j + 1)) + f (g (i + 1) j) (g (i + 1) (j + 1)))) =
      segmentCount N f (g 0) + segmentCount N f (g N) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j ∈ Finset.range N, (f (g 0 j) (g 0 (j + 1)) + f (g N j) (g N (j + 1))) :=
        Finset.sum_congr rfl (fun j _ => telescopes N (fun i => f (g i j) (g i (j + 1))))
      _ = _ := Finset.sum_add_distrib
  simp_rw [squareCount, hlocal, Finset.sum_add_distrib]
  -- Regroup the contributions by edges parallel to the two coordinate axes.
  calc
    _ = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (f (g i j) (g (i + 1) j) + f (g i (j + 1)) (g (i + 1) (j + 1)))) +
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (f (g i j) (g i (j + 1)) + f (g (i + 1) j) (g (i + 1) (j + 1)))) := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by rw [hHoriz, hVert]; ac_rfl

private theorem boundaryAxisSum (N : ℕ) (f : ℕ → ℕ → ℕ → Bit) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (f i j k + f (i + 1) j k)) =
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, f 0 j k) +
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, f N j k) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N,
        (f i j k + f (i + 1) j k) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (f 0 j k + f N j k) :=
      Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => telescopes N (fun i => f i j k)))
    _ = _ := by simp only [Finset.sum_add_distrib]

private theorem cubeSum_eq_boundary (N : ℕ) (f : TriangleCochain) (g : Grid) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      localCube f (g i j k) (g (i + 1) j k) (g i (j + 1) k) (g (i + 1) (j + 1) k)
        (g i j (k + 1)) (g i (j + 1) (k + 1))
        (g (i + 1) j (k + 1)) (g (i + 1) (j + 1) (k + 1))) = cubeBoundaryCount N f g := by
  let X : ℕ → ℕ → ℕ → Bit := fun i j k =>
    square f (g i j k) (g i (j + 1) k) (g i j (k + 1)) (g i (j + 1) (k + 1))
  let Y : ℕ → ℕ → ℕ → Bit := fun j i k =>
    square f (g i j k) (g (i + 1) j k) (g i j (k + 1)) (g (i + 1) j (k + 1))
  let Z : ℕ → ℕ → ℕ → Bit := fun k i j =>
    square f (g i j k) (g (i + 1) j k) (g i (j + 1) k) (g (i + 1) (j + 1) k)
  have hY :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (Y j i k + Y (j + 1) i k)) =
      squareCount N f (fun i k => g i 0 k) + squareCount N f (fun i k => g i N k) := by
    rw [Finset.sum_comm]
    exact boundaryAxisSum N Y
  have hZ :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (Z k i j + Z (k + 1) i j)) =
      squareCount N f (fun i j => g i j 0) + squareCount N f (fun i j => g i j N) := by
    calc
      _ = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (Z k i j + Z (k + 1) i j) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (Z k i j + Z (k + 1) i j) := Finset.sum_comm
      _ = _ := boundaryAxisSum N Z
  change (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
    (X i j k + X (i + 1) j k + Y j i k + Y (j + 1) i k + Z k i j + Z (k + 1) i j)) = _
  calc
    _ = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (X i j k + X (i + 1) j k)) +
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (Y j i k + Y (j + 1) i k)) +
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (Z k i j + Z (k + 1) i j)) := by simp only [Finset.sum_add_distrib] <;> ac_rfl
    _ = _ := by
      rw [boundaryAxisSum N X, hY, hZ]
      simp only [cubeBoundaryCount, X, squareCount]
      ac_rfl

theorem cubeBoundary_eq_zero (N : ℕ) (g : Grid) (hc : CellCompatible N g) :
    cubeBoundaryCount N positiveTriangle g = 0 := by
  rw [← cubeSum_eq_boundary]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro k hk
  apply localCube_eq_zero
  let vertex : (Fin 2 × Fin 2 × Fin 2) → Label := fun u =>
    g (i + u.1) (j + u.2.1) (k + u.2.2)
  have pairwise (corners : List (Fin 2 × Fin 2 × Fin 2)) :
      List.Pairwise Compatible (corners.map vertex) := by
    induction corners with
    | nil => simp
    | cons a tail ih =>
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro b hb
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
      exact hc i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
        k (Finset.mem_range.mp hk) a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
  exact pairwise [(0,0,0), (1,0,0), (0,1,0), (1,1,0),
    (0,0,1), (0,1,1), (1,0,1), (1,1,1)]

end FairDivision.Topology.ThreeTorusObstruction.Parity
