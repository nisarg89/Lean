import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.GridWords

/-! The native label is a legal support label and certifies a nonnegative displacement coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.MixedManna.DivisibleMembership.GridLabel

open Complexity FairDivision.Optimization UniformLaxProgramFP BoundedLaxFieldsFP RationalWordOpsFP
open SquareUpdateWords CRNT.Analysis.SpernerN

theorem typed_labels {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℚ) :
    let source := rationalInstanceBits v
    let d := stateDimension (n * m)
    let q := GridWords.meshSize source
    let v' : Fin (n * m) → Fin (n * m) → ℝ :=
      fun i g => ((cloneValues v i g : ℚ) : ℝ)
    let F := inducedSimplexMap (unitUpdate v' (Parameters.floor source.length (n * m))
      (Parameters.priceLimit source.length (n * m)))
    ∃ top : SpernerColoring d q,
      (∀ p : Pt d q, GridWords.label (pair source (block (List.ofFn p.1))) =
        List.replicate (top.color p).val true) ∧
      ∀ p, F (realGridPoint p) (top.color p) ≤ realGridPoint p (top.color p) := by
  dsimp only
  classical
  let source := rationalInstanceBits v
  let N := n * m
  let d := stateDimension N
  let q := GridWords.meshSize source
  let δ := Parameters.floor source.length N
  let P := Parameters.priceLimit source.length N
  let v' (i g : Fin N) : ℝ := (cloneValues v i g : ℚ)
  let F := inducedSimplexMap (unitUpdate v' (δ : ℝ) (P : ℝ))
  have hdim : GridWords.dimension source = d := by
    change stateDimension (CloneWords.squareSize (rationalInstanceBits v)) = stateDimension (n*m)
    rw [CloneWords.squareSize_on_input hn hm v]
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hδ : δ < 1 := by
    unfold δ Parameters.floor
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
  have hP : 0 < P := by unfold P Parameters.priceLimit Parameters.valuationBound; positivity
  have hδR : (δ : ℝ) < 1 := by exact_mod_cast hδ
  have hPR : 0 < (P : ℝ) := by exact_mod_cast hP
  have hf (p : Pt d q) : InSimplex (F (realGridPoint p)) :=
    encodeBox_in_simplex _ (unitUpdate_in_box v' δ P hδR hPR (decodeBox (realGridPoint p)))
  have lbl (p : Pt d q) : ∃ j : Fin (d + 1),
      GridWords.label (pair source (block (List.ofFn p.1))) = List.replicate j.val true ∧
      0 < p.1 j ∧ F (realGridPoint p) j ≤ realGridPoint p j := by
    let t := pair source (block (List.ofFn p.1))
    obtain ⟨a, ha, haδ, haP, hw, hs⟩ := GridWords.packet_exact hn hm v p
    obtain ⟨f, hfWord, hfReal⟩ := ClippedWords.simplexImage_exact a (Nat.mul_pos hn hm)
      (haδ ▸ hδ) (haP ▸ hP)
    have he (i : Fin (d + 1)) : (f i : ℝ) = F (realGridPoint p) i := by
      rw [hfReal i, hs, haδ, haP, ha]
      rfl
    have hcount : GridWords.count t = d + 1 := by
      simp only [GridWords.count, t, pairFst_pair, hdim]
    have himage (i : Fin (d + 1)) : GridWords.image (child t i.val) = rat (f i) := by
      change GridWords.squarePacket t = a.word at hw
      simpa only [GridWords.image, GridWords.imageArgument, Function.comp_apply,
        child, pairFst_pair, pairSnd_pair, hw] using hfWord i
    obtain ⟨i, hi, hp, hr⟩ := labelWord_agrees t hcount (kuhnRationalGridPoint p) f
      (realGridPoint_in_simplex hq p) (by simpa only [he] using hf p)
      (GridWords.point_exact source hdim rfl p) himage
    refine ⟨i, hi, (kuhnRationalGridPoint_pos_iff hq p i).mp hp, ?_⟩
    rw [← he]
    exact Rat.cast_le.mpr hr
  choose color hlabel hsupport hres using lbl
  exact ⟨⟨color, fun p i h => h ▸ hsupport p⟩, hlabel, hres⟩

end FairDivision.FE.MixedManna.DivisibleMembership.GridLabel
