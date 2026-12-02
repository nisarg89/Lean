import FairDivision.Topology.ThreeTorusObstruction.Parity.Summation

/-! Parity on the paired boundary of the fundamental cube. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.Topology.ThreeTorusObstruction.Parity

open Label

private theorem squareCount_transpose (N : ℕ) (f : TriangleCochain) (g : ℕ → ℕ → Label) :
    squareCount N f (fun i j => g j i) = squareCount N f g := by
  unfold squareCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact add_comm _ _

private theorem squareCount_pullback (N : ℕ) (f : TriangleCochain) (r : Label → Label)
    (u v : ℕ → ℕ → Label) (h : ∀ i ≤ N, ∀ j ≤ N, u i j = r (v i j)) :
    squareCount N f u = squareCount N (onTriangle f r) v := by
  unfold squareCount
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  simp only [square, onTriangle, h i hi'.le j hj'.le, h (i + 1) hi' j hj'.le,
    h i hi'.le (j + 1) hj', h (i + 1) hi' (j + 1) hj']

private theorem squareCount_add (N : ℕ) (f f' : TriangleCochain) (v : ℕ → ℕ → Label) :
    squareCount N f v + squareCount N f' v = squareCount N (addTriangles f f') v := by
  have h (a b c d : Label) : square (addTriangles f f') a b c d =
      square f a b c d + square f' a b c d := by
    unfold square addTriangles
    ac_rfl
  simp only [squareCount, h, Finset.sum_add_distrib]

private theorem paired_squareCount (N : ℕ) (r : Label → Label) (e : EdgeCochain)
    (v : ℕ → ℕ → Label)
    (hc : ∀ i < N, ∀ j < N, ∀ (a b c d : Fin 2),
      Compatible (v (i + a) (j + b)) (v (i + c) (j + d)))
    (hPair : ∀ a b c, Compatible a b → Compatible a c → Compatible b c →
      positiveTriangle a b c + onTriangle positiveTriangle r a b c = edgeCoboundary e a b c) :
    squareCount N positiveTriangle v + squareCount N (onTriangle positiveTriangle r) v =
      squareCount N (edgeCoboundary e) v := by
  rw [squareCount_add]
  unfold squareCount
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h := hc i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  unfold square addTriangles
  rw [hPair (v i j) (v (i + 1) j) (v (i + 1) (j + 1))
        (h 0 0 1 0) (h 0 0 1 1) (h 1 0 1 1),
    hPair (v i j) (v i (j + 1)) (v (i + 1) (j + 1))
        (h 0 0 0 1) (h 0 0 1 1) (h 0 1 1 1)]

private theorem segmentCount_pullback (N : ℕ) (e : EdgeCochain) (r : Label → Label)
    (u v : ℕ → Label) (h : ∀ i ≤ N, u i = r (v i)) :
    segmentCount N e u = segmentCount N (onEdge e r) v := by
  unfold segmentCount
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h i hi'.le, h (i + 1) hi']
  rfl

private theorem paired_segmentCount (N : ℕ) (e₀ e₁ e₂ e₃ : EdgeCochain) (p : PointCochain)
    (v : ℕ → Label) (hc : ∀ i < N, Compatible (v i) (v (i + 1)))
    (hPair : ∀ a b, Compatible a b → e₀ a b + e₁ a b + e₂ a b + e₃ a b =
      pointCoboundary p a b) :
    segmentCount N e₀ v + segmentCount N e₁ v + segmentCount N e₂ v + segmentCount N e₃ v = p (v 0) + p (v N) := by
  unfold segmentCount
  simp_rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ Finset.range N, (p (v i) + p (v (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hPair _ _ (hc i (Finset.mem_range.mp hi))
    _ = _ := telescopes N (p ∘ v)

private theorem boundary_face_pairs (N : ℕ) (hN : 0 < N) (g : Grid)
    (hc : CellCompatible N g) (hb : BoundaryMatching N g) :
    cubeBoundaryCount N positiveTriangle g =
      squareCount N (edgeCoboundary leftPair) (fun j k => g 0 j k) +
      squareCount N (edgeCoboundary rightPair) (fun i k => g i 0 k) +
      squareCount N (edgeCoboundary parentPair) (fun i j => g i j 0) := by
  have hp : squareCount N positiveTriangle (fun i j => g i j N) =
      squareCount N (onTriangle positiveTriangle swapParent) (fun i j => g i j 0) := by
    calc
      _ = squareCount N (onTriangle positiveTriangle swapParent) (fun i j => g j i 0) :=
        squareCount_pullback N _ _ _ _ hb.2.2
      _ = _ := squareCount_transpose N _ _
  unfold cubeBoundaryCount
  rw [squareCount_pullback N _ flipLeft _ _ hb.1,
    squareCount_pullback N _ flipRight _ _ hb.2.1, hp]
  calc
    _ = (squareCount N positiveTriangle (fun j k => g 0 j k) +
          squareCount N (onTriangle positiveTriangle flipLeft) (fun j k => g 0 j k)) +
        (squareCount N positiveTriangle (fun i k => g i 0 k) +
          squareCount N (onTriangle positiveTriangle flipRight) (fun i k => g i 0 k)) +
        (squareCount N positiveTriangle (fun i j => g i j 0) +
          squareCount N (onTriangle positiveTriangle swapParent) (fun i j => g i j 0)) := by ac_rfl
    _ = _ := by
      rw [paired_squareCount N flipLeft leftPair (fun j k => g 0 j k)
            (fun j hj k hk a b c d => hc 0 hN j hj k hk 0 a b 0 c d)
            (fun a b c ha hb hc => (pairedFaces a b c ha hb hc).1),
        paired_squareCount N flipRight rightPair (fun i k => g i 0 k)
            (fun i hi k hk a b c d => hc i hi 0 hN k hk a 0 b c 0 d)
            (fun a b c ha hb hc => (pairedFaces a b c ha hb hc).2.1),
        paired_squareCount N swapParent parentPair (fun i j => g i j 0)
            (fun i hi j hj a b c d => hc i hi j hj 0 hN a b 0 c d 0)
            (fun a b c ha hb hc => (pairedFaces a b c ha hb hc).2.2)]

/-- The three glued faces reduce to the three endpoint sign changes. -/
theorem cubeBoundary_eq_one (N : ℕ) (hN : 0 < N) (g : Grid)
    (hc : CellCompatible N g) (hb : BoundaryMatching N g) :
    cubeBoundaryCount N positiveTriangle g = 1 := by
  let x := fun i => g i 0 0
  let y := fun j => g 0 j 0
  let t := fun k => g 0 0 k
  have ht : ∀ k < N, Compatible (t k) (t (k + 1)) :=
    fun k hk => hc 0 hN 0 hN k hk 0 0 0 0 0 1
  have hy : ∀ j < N, Compatible (y j) (y (j + 1)) :=
    fun j hj => hc 0 hN j hj 0 hN 0 0 0 0 1 0
  have hx : ∀ i < N, Compatible (x i) (x (i + 1)) :=
    fun i hi => hc i hi 0 hN 0 hN 0 0 0 1 0 0
  rw [boundary_face_pairs N hN g hc hb,
    edgeCoboundary_squareCount, edgeCoboundary_squareCount, edgeCoboundary_squareCount]
  rw [segmentCount_pullback N leftPair flipRight _ t (fun k hk => hb.2.1 0 (Nat.zero_le _) k hk),
    segmentCount_pullback N leftPair swapParent _ x (fun j hj => hb.2.2 0 (Nat.zero_le _) j hj),
    segmentCount_pullback N rightPair flipLeft _ t (fun k hk => hb.1 0 (Nat.zero_le _) k hk),
    segmentCount_pullback N rightPair swapParent _ y (fun i hi => hb.2.2 i hi 0 (Nat.zero_le _)),
    segmentCount_pullback N parentPair flipLeft _ y (fun j hj => hb.1 j hj 0 (Nat.zero_le _)),
    segmentCount_pullback N parentPair flipRight _ x (fun i hi => hb.2.1 i hi 0 (Nat.zero_le _))]
  calc
    _ = (segmentCount N leftPair t + segmentCount N (onEdge leftPair flipRight) t +
           segmentCount N rightPair t + segmentCount N (onEdge rightPair flipLeft) t) +
        (segmentCount N parentPair y + segmentCount N (onEdge parentPair flipLeft) y +
           segmentCount N leftPair y + segmentCount N (onEdge rightPair swapParent) y) +
        (segmentCount N parentPair x + segmentCount N (onEdge parentPair flipRight) x +
           segmentCount N rightPair x + segmentCount N (onEdge leftPair swapParent) x) := by
      dsimp [x, y, t]
      ac_rfl
    _ = (pointIndicator parentPos (t 0) + pointIndicator parentPos (t N)) +
        (pointIndicator rightPos (y 0) + pointIndicator rightPos (y N)) +
        (pointIndicator leftPos (x 0) + pointIndicator leftPos (x N)) := by
      rw [paired_segmentCount N leftPair (onEdge leftPair flipRight) rightPair
            (onEdge rightPair flipLeft) (pointIndicator parentPos) t ht
            (fun a b h => (pairedEdges a b h).1),
        paired_segmentCount N parentPair (onEdge parentPair flipLeft) leftPair
            (onEdge rightPair swapParent) (pointIndicator rightPos) y hy
            (fun a b h => (pairedEdges a b h).2.1),
        paired_segmentCount N parentPair (onEdge parentPair flipRight) rightPair
            (onEdge leftPair swapParent) (pointIndicator leftPos) x hx
            (fun a b h => (pairedEdges a b h).2.2)]
    _ = _ := by
      dsimp [x, y, t]
      rw [hb.2.2 0 (Nat.zero_le _) 0 (Nat.zero_le _),
        hb.2.1 0 (Nat.zero_le _) 0 (Nat.zero_le _), hb.1 0 (Nat.zero_le _) 0 (Nat.zero_le _)]
      exact pairedVertices (g 0 0 0)

theorem no_compatible_labeling (N : ℕ) (hN : 0 < N) (g : Grid)
    (hc : CellCompatible N g) (hb : BoundaryMatching N g) : False := by
  have h := cubeBoundary_eq_one N hN g hc hb
  rw [cubeBoundary_eq_zero N g hc] at h
  exact zero_ne_one h

end FairDivision.Topology.ThreeTorusObstruction.Parity
