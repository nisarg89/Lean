import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Parameters
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.ClippedWords
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.MeshLabel
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.GridResidual
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.BarycentricWords
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnMeshFrame

/-! Construct the public Kuhn frame and compute the exact numerical query at its encoded vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace FairDivision.FE.MixedManna.DivisibleMembership.GridWords

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open UniformLaxProgramFP RationalWordOpsFP BoundedLaxFieldsFP
open SquareUpdateWords CRNT.Analysis.SpernerN
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding

def dimension (z : Word) : ℕ := stateDimension (CloneWords.squareSize z)
def meshExponent (z : Word) : ℕ := (z.length + 1) ^ 24
def meshSize (z : Word) : ℕ := 2 ^ meshExponent z
def meshWord (z : Word) : Word := FoldedDyadicParameters.powerField (meshExponent z)
def rationalMesh (z : Word) : Word := field 0 ++ meshWord z ++ field 1

def frame (z : Word) : Word :=
  pair z (pair (List.replicate (dimension z) true) (meshWord z))

private theorem dimension_unary : UnaryFn dimension := by
  have n : UnaryFn CloneWords.squareSize := SpernerPublicInputValidation.count_unary
  exact (n.mul n).add (n.add (n.add n))

private theorem pow_unary {f : Word → ℕ} (hf : UnaryFn f) (e : ℕ) :
    UnaryFn (fun z => f z ^ e) := by
  induction e with
  | zero => simpa only [pow_zero] using (UnaryFn.const 1)
  | succ e ih => simpa only [pow_succ] using (ih.mul hf)

private theorem meshWord_fp : meshWord ∈ FP :=
  FoldedDyadicParameters.powerField_fp (pow_unary ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)) 24)

theorem frame_fp : frame ∈ FP := by
  exact KuhnMeshFrame.pack_fp id_mem_FP dimension_unary meshWord_fp

theorem frame_exact (z : Word) : frame z = KuhnMeshFrame.pack z (dimension z) (meshSize z) := by
  simp only [frame, KuhnMeshFrame.pack, meshWord, FoldedDyadicParameters.powerField_exact, meshSize]
  rfl

def count (u : Word) : ℕ := dimension (pairFst u) + 1

def pointArgument (u : Word) : Word :=
  pair (pair (List.replicate (count u) true) (pair (rat 0) (rationalMesh (pairFst u))))
    (pairSnd u)

noncomputable def pointVector : Word → Word := Interval.BarycentricWords.output ∘ pointArgument

noncomputable def point (u : Word) : Word :=
  RationalWordInputsFP.readAt (fun t => 3 * idx t) (pointVector ∘ pairFst) u

noncomputable def pointInBox (t : Word) : Word :=
  RationalWordFieldFP.smaller (rat 1)
    (ClippedWords.larger (rat 0)
      (run .mul (FoldedWordLinear.natRat (dimension (pairFst (pairFst t)))) (point t)))

noncomputable def stateEntry (t : Word) : Word :=
  let original := pairFst (pairFst t)
  let N := CloneWords.squareSize original
  let k := idx t
  let x := pointInBox t
  if k < N * N then run .mul (rat 2) x
  else if k < N * N + N + N then
    let P := Parameters.priceLimitWord original
    run .sub (run .mul (run .mul (rat 2) P) x) P
  else
    let δ := Parameters.floorWord original
    run .add δ (run .mul (run .sub (rat 1) δ) x)

noncomputable def squarePacket (u : Word) : Word :=
  let z := pairFst u
  pair (pair (List.replicate (CloneWords.squareSize z) true)
    (pair (Parameters.floorWord z) (Parameters.priceLimitWord z)))
    (pair (CloneWords.expandedTable z) (emit (fun u => dimension (pairFst u)) stateEntry u))

noncomputable def imageArgument (t : Word) : Word := pair (squarePacket (pairFst t)) (pairSnd t)

noncomputable def image : Word → Word := ClippedWords.simplexImage ∘ imageArgument

noncomputable def label : Word → Word := labelWord count point image

private theorem pointVector_fp : pointVector ∈ FP := by
  have fst := Cobham.fstBlock_mem_FP
  have hcount : UnaryFn count := (dimension_unary.comp fst).add (UnaryFn.const 1)
  have hMesh : rationalMesh ∈ FP := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP (field 0)) meshWord_fp) (constFn_mem_FP (field 1))
  have harg : pointArgument ∈ FP :=
    mem_FP_pair (mem_FP_pair hcount.mem_FP
      (mem_FP_pair (constFn_mem_FP (rat 0)) (mem_FP_comp (g := rationalMesh) fst hMesh)))
      Cobham.sndBlock_mem_FP
  unfold pointVector
  exact mem_FP_comp (g := Interval.BarycentricWords.output) harg Interval.BarycentricWords.output_fp

private theorem point_fp : point ∈ FP := RationalWordInputsFP.readAt_fp
  ((UnaryFn.const 3).mul UnaryFn.index) (mem_FP_comp Cobham.fstBlock_mem_FP pointVector_fp)

private theorem stateEntry_fp : stateEntry ∈ FP := by
  classical
  have fst := Cobham.fstBlock_mem_FP
  have ff := mem_FP_comp fst fst
  have n : UnaryFn CloneWords.squareSize := SpernerPublicInputValidation.count_unary
  have hN := n.comp ff
  have cells := hN.mul hN
  have col := (cells.add hN).add hN
  have hden := FoldedWordLinear.nat_fp (dimension_unary.comp ff)
  have scaled := run_mem_FP .mul hden point_fp
  have pos := (RationalWordOrderFP.le_pred (constFn_mem_FP (rat 0)) scaled).ite_mem_FP scaled
    (constFn_mem_FP (rat 0))
  have inBox : pointInBox ∈ FP :=
    RationalWordFieldFP.minimum_fp (constFn_mem_FP _) pos
  have hP := mem_FP_comp ff Parameters.fields_fp.2.2
  have hδ := mem_FP_comp ff Parameters.fields_fp.2.1
  have c2 : (fun _ : Word => rat 2) ∈ FP := constFn_mem_FP _
  have c1 : (fun _ : Word => rat 1) ∈ FP := constFn_mem_FP _
  exact (FPPred.lt UnaryFn.index cells).ite_mem_FP (run_mem_FP .mul c2 inBox)
    ((FPPred.lt UnaryFn.index col).ite_mem_FP
      (run_mem_FP .sub (run_mem_FP .mul (run_mem_FP .mul c2 hP) inBox) hP)
      (run_mem_FP .add hδ (run_mem_FP .mul (run_mem_FP .sub c1 hδ) inBox)))

theorem physical : squarePacket ∈ FP ∧ label ∈ FP := by
  have fst := Cobham.fstBlock_mem_FP
  have n : UnaryFn CloneWords.squareSize := SpernerPublicInputValidation.count_unary
  have hD := dimension_unary.comp fst
  have hcount : UnaryFn count := hD.add (UnaryFn.const 1)
  have emitState : (emit (fun u => dimension (pairFst u)) stateEntry) ∈ FP := emit_fp hD stateEntry_fp
  have hpkt : squarePacket ∈ FP := by
    unfold squarePacket
    exact mem_FP_pair (mem_FP_pair (n.comp fst).mem_FP
      (mem_FP_pair (mem_FP_comp (g := Parameters.floorWord) fst Parameters.fields_fp.2.1)
        (mem_FP_comp (g := Parameters.priceLimitWord) fst Parameters.fields_fp.2.2)))
      (mem_FP_pair (mem_FP_comp (g := CloneWords.expandedTable) fst CloneWords.expandedTable_fp)
        emitState)
  have harg : imageArgument ∈ FP :=
    mem_FP_pair (mem_FP_comp (g := squarePacket) fst hpkt) Cobham.sndBlock_mem_FP
  have hi : image ∈ FP := mem_FP_comp harg ClippedWords.simplexImage_fp
  exact ⟨hpkt, labelWord_fp hcount point_fp hi⟩

private theorem mesh_positive (z : Word) : 0 < meshSize z :=
  Nat.pow_pos (by decide)

private theorem rationalMesh_exact (z : Word) : rationalMesh z = rat (meshSize z) := by
  rw [rationalMesh, meshWord, FoldedDyadicParameters.powerField_exact]
  exact FoldedWordLinear.nat_word _

private theorem pointVector_exact {d q : ℕ} (z : Word) (hd : dimension z = d) (hq : meshSize z = q)
    (p : Pt d q) :
    pointVector (pair z (block (List.ofFn p.1))) = block (encodeVector (kuhnRationalGridPoint p)) := by
  have hpos : 0 < q := hq ▸ mesh_positive z
  have he : pointVector (pair z (block (List.ofFn p.1))) =
      Interval.BarycentricWords.output (Interval.BarycentricWords.input 0 p) := by
    rw [pointVector, Function.comp_apply, pointArgument, count, pairFst_pair, pairSnd_pair, hd,
      rationalMesh_exact, hq]
    rfl
  rw [he, Interval.BarycentricWords.spells hpos]
  have hcoord : Interval.BarycentricWords.weights 0 p = kuhnRationalGridPoint p := by
    funext i
    simp [Interval.BarycentricWords.weights, kuhnRationalGridPoint]
  rw [hcoord]

theorem point_exact {d q : ℕ} (z : Word) (hd : dimension z = d) (hq : meshSize z = q)
    (p : Pt d q) (i : Fin (d + 1)) :
    point (child (pair z (block (List.ofFn p.1))) i.val) =
      rat (kuhnRationalGridPoint p i) := by
  apply RationalWordInputsFP.readAt_agrees _ (encodeVector (kuhnRationalGridPoint p))
    _ (3 * i.val) _ _ _ (FixedBlockWordSlices.vector_slice (kuhnRationalGridPoint p) i)
  · simp only [Function.comp_apply, child, pairFst_pair, pointVector_exact z hd hq]
  · simp [idx, child]
  · rw [encodeVector_length]
    omega

theorem packet_exact {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℚ)
    (p : Pt (stateDimension (n * m)) (meshSize (rationalInstanceBits v))) :
    let z := rationalInstanceBits v
    ∃ a : PacketData (n * m),
      a.v = cloneValues v ∧ a.δ = Parameters.floor z.length (n * m) ∧
      a.P = Parameters.priceLimit z.length (n * m) ∧
      squarePacket (pair z (block (List.ofFn p.1))) = a.word ∧
      a.toState = unitToState (a.δ : ℝ) (a.P : ℝ) (decodeBox (realGridPoint p)) := by
  dsimp only
  let z := rationalInstanceBits v
  let N := n * m
  let D := stateDimension N
  let δ := Parameters.floor z.length N
  let P := Parameters.priceLimit z.length N
  let t := pair z (block (List.ofFn p.1))
  let b (j : Fin D) := min 1 (max 0 ((D : ℚ) * kuhnRationalGridPoint p j.castSucc))
  let y (j : Fin D) := if j.val < N * N then 2 * b j else
    if j.val < N * N + N + N then 2 * P * b j - P else δ + (1 - δ) * b j
  let a : PacketData N := {
    v := cloneValues v
    x := fun i g => y (stateCode N (.inl (i, g)))
    ξ := fun i => y (stateCode N (.inr (.inl i)))
    p := fun g => y (stateCode N (.inr (.inr (.inl g))))
    w := fun i => y (stateCode N (.inr (.inr (.inr i))))
    δ := δ
    P := P }
  have hN : CloneWords.squareSize z = N := CloneWords.squareSize_on_input hn hm v
  have hD : dimension z = D := by simp [dimension, hN, D]
  have hδ : Parameters.floorWord z = rat δ := by
    simpa only [hN, δ] using (Parameters.fields_exact z).2.1
  have hP : Parameters.priceLimitWord z = rat P := by
    simpa only [hN, P] using (Parameters.fields_exact z).2.2
  have hp (j : Fin D) : point (child t j.val) = rat (kuhnRationalGridPoint p j.castSucc) := by
    simpa [t, D] using point_exact z hD rfl p j.castSucc
  have hb (j : Fin D) : pointInBox (child t j.val) = rat (b j) := by
    let q := (D : ℚ) * kuhnRationalGridPoint p j.castSucc
    have hmax : ClippedWords.larger (rat 0) (rat q) = rat (max 0 q) := by
      classical
      by_cases h : 0 ≤ q
      · simp [ClippedWords.larger, RationalWordOrderFP.le_exact, h, max_eq_right h]
      · simp [ClippedWords.larger, RationalWordOrderFP.le_exact, h, max_eq_left (le_of_not_ge h)]
    have hdim : dimension (pairFst (pairFst (child t j.val))) = D := by simp [child, t, hD]
    rw [pointInBox, hdim, hp j, FoldedWordLinear.nat_word, run_rat]
    change RationalWordFieldFP.smaller (rat 1) (ClippedWords.larger (rat 0) (rat q)) = _
    rw [hmax, RationalWordFieldFP.minimum_exact]
  have hy (j : Fin D) : stateEntry (child t j.val) = rat (y j) := by
    have hsrc : pairFst (pairFst (child t j.val)) = z := by simp [t, child]
    have hidx : idx (child t j.val) = j.val := by simp [idx, child]
    rw [stateEntry, hsrc, hidx, hN, hb j, hP, hδ]
    simp only [y]
    split_ifs <;> simp [run_rat, Op.eval]
  have hsize : dimension (pairFst t) = D := by simp [t, hD]
  have hstate : emit (fun t => dimension (pairFst t)) stateEntry t = block (encodeVector y) :=
    OptimalPrimalWordFP.emit_vector _ _ _ _ hsize hy
  have hacoord : a.coord ∘ (stateCode N).symm = y := by
    funext j
    obtain ⟨j,rfl⟩ := (stateCode N).surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with ⟨i,g⟩ | (i | (g | i)) <;> rfl
  refine ⟨a, rfl, rfl, rfl, ?_, ?_⟩
  · change squarePacket t = a.word
    simp only [squarePacket, show pairFst t = z by simp [t]]
    change pair (pair (List.replicate (CloneWords.squareSize z) true)
        (pair (Parameters.floorWord z) (Parameters.priceLimitWord z)))
        (pair (CloneWords.expandedTable z) (emit (fun u => dimension (pairFst u)) stateEntry t)) =
      pair (pair (List.replicate N true) (pair (rat δ) (rat P)))
        (pair (block (encodeRows (cloneValues v))) (block (encodeVector (a.coord ∘ (stateCode N).symm))))
    rw [hN, hδ, hP, CloneWords.expandedTable_on_input hn hm v, hstate, hacoord]
  · have hb_cast (j : Fin D) : (b j : ℝ) = decodeBox (realGridPoint p) j := by
      simp only [b, Rat.cast_min, Rat.cast_max, Rat.cast_mul, Rat.cast_one, Rat.cast_zero,
        Rat.cast_natCast, decodeBox, realGridPoint, clip]
      rfl
    have hval (k : StateCoordinate N) :
        (y (stateCode N k) : ℝ) =
          coordinateLow δ P k + (coordinateHigh P k - coordinateLow δ P k) *
            decodeBox (realGridPoint p) (stateCode N k) := by
      rcases k with ⟨i,g⟩ | (i | (g | i))
      · have hk : ((stateCode N (.inl (i,g))).val) < N * N := by
          simpa [stateCode] using (finProdFinEquiv (i,g)).isLt
        simp [y, hk, hb_cast, coordinateLow, coordinateHigh]
      · have hi : (stateCode N (.inr (.inl i))).val = N * N + i.val := by
          simp [stateCode, finSumFinEquiv, Nat.add_comm]
        have hl : ¬ N * N + i.val < N * N := by omega
        have hh : N * N + i.val < N * N + N + N := by omega
        simp [y, hi, hl, hh, hb_cast, coordinateLow, coordinateHigh]
        ring
      · have hg : (stateCode N (.inr (.inr (.inl g)))).val = N * N + N + g.val := by
          simp [stateCode, finSumFinEquiv, Nat.add_assoc, Nat.add_comm] <;> omega
        have hl : ¬ N * N + N + g.val < N * N := by omega
        have hh : N * N + N + g.val < N * N + N + N := by omega
        simp [y, hg, hl, hh, hb_cast, coordinateLow, coordinateHigh]
        ring
      · have hi : (stateCode N (.inr (.inr (.inr i)))).val = N * N + N + N + i.val := by
          simp [stateCode, finSumFinEquiv, Nat.add_assoc, Nat.add_comm] <;> omega
        have hl : ¬ N * N + N + N + i.val < N * N := by omega
        have hh : ¬ N * N + N + N + i.val < N * N + N + N := by omega
        simp [y, hi, hl, hh, hb_cast, coordinateLow, coordinateHigh]
    have h := congrArg stateOfCoordinates (funext hval)
    exact h

end FairDivision.FE.MixedManna.DivisibleMembership.GridWords
