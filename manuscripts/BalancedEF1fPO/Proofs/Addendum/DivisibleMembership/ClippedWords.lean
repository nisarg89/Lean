import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.SquareUpdateWords
import ArithmeticPrograms.Rational.RationalWordSumFP
import ArithmeticPrograms.Rational.RationalWordFieldFP

/-! The bounded normalized update and its lift to the simplex on rational words. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace FairDivision.FE.MixedManna.DivisibleMembership.ClippedWords

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open RationalWordOpsFP UniformLaxProgramFP SquareWords SquareUpdateWords

def dimension (z : Word) : ℕ := stateDimension (size z)

noncomputable def larger (a b : Word) : Word := by
  classical
  exact if RationalWordOrderFP.le a b then b else a

noncomputable def normalize (lo hi x : Word) : Word :=
  run .mul (run .sub (RationalWordFieldFP.smaller hi (larger lo x)) lo)
    (RationalWordFieldFP.inverse (run .sub hi lo))

noncomputable def normalizedCoordinate (u : Word) : Word := by
  let z := pairFst u
  let N := size z
  let k := idx u
  let cells := N * N
  let P := priceLimitWord z
  let negP := run .sub (rat 0) P
  exact if k < cells then
    normalize (rat 0) (rat 2) (allocationRaw (query z (k / N) (k % N)))
  else if k < cells + N then
    normalize negP P (priceRaw false (child z (k - cells)))
  else if k < cells + N + N then
    normalize negP P (priceRaw true (child z (k - (cells + N))))
  else normalize (floorWord z) (rat 1) (weightRaw (child z (k - (cells + N + N))))

noncomputable def shrunk (u : Word) : Word :=
  run .mul (normalizedCoordinate u) (RationalWordOrderFP.inverseNat (dimension (pairFst u)))

noncomputable def simplexImage (u : Word) : Word :=
  if idx u < dimension (pairFst u) then shrunk u else
    run .sub (rat 1) (RationalWordSumFP.sum dimension shrunk (pairFst u))

private theorem dimension_unary : UnaryFn dimension := by
  exact (size_unary.mul size_unary).add (size_unary.add (size_unary.add size_unary))

private theorem normalize_fp {a b x : Word → Word}
    (ha : a ∈ FP) (hb : b ∈ FP) (hx : x ∈ FP) : (fun z => normalize (a z) (b z) (x z)) ∈ FP := by
  classical
  have hmax : (fun z => larger (a z) (x z)) ∈ FP :=
    (RationalWordOrderFP.le_pred ha hx).ite_mem_FP hx ha
  exact run_mem_FP .mul (run_mem_FP .sub (RationalWordFieldFP.minimum_fp hb hmax) ha)
    (mem_FP_comp (g := RationalWordFieldFP.inverse) (run_mem_FP .sub hb ha)
      RationalWordFieldFP.physical.1)

private theorem normalized_fp : normalizedCoordinate ∈ FP := by
  classical
  have fst := Cobham.fstBlock_mem_FP
  have n := size_unary.comp fst
  have k : UnaryFn idx := UnaryFn.index
  have cells := n.mul n
  have rows := cells.add n
  have cols := rows.add n
  have limit := mem_FP_comp fst fields_fp.2.1
  have floor := mem_FP_comp fst fields_fp.1
  have negLimit := run_mem_FP .sub (constFn_mem_FP (rat 0)) limit
  have alloc := mem_FP_comp (mem_FP_pair (mem_FP_pair fst (k.div n).mem_FP) (k.mod n).mem_FP)
    raw_update_fp.1
  have row := mem_FP_comp (mem_FP_pair fst (k.sub cells).mem_FP) (raw_update_fp.2.1 false)
  have col := mem_FP_comp (mem_FP_pair fst (k.sub rows).mem_FP) (raw_update_fp.2.1 true)
  have weight := mem_FP_comp (mem_FP_pair fst (k.sub cols).mem_FP) raw_update_fp.2.2
  exact (FPPred.lt k cells).ite_mem_FP (normalize_fp (constFn_mem_FP _) (constFn_mem_FP _) alloc)
    ((FPPred.lt k rows).ite_mem_FP (normalize_fp negLimit limit row)
      ((FPPred.lt k cols).ite_mem_FP (normalize_fp negLimit limit col)
        (normalize_fp floor (constFn_mem_FP _) weight)))

theorem simplexImage_fp : simplexImage ∈ FP := by
  have hD := dimension_unary.comp Cobham.fstBlock_mem_FP
  have hshrunk : shrunk ∈ FP :=
    run_mem_FP .mul normalized_fp (RationalWordOrderFP.inverse_fp hD)
  exact (FPPred.lt UnaryFn.index hD).ite_mem_FP hshrunk
    (run_mem_FP .sub (constFn_mem_FP _)
      (mem_FP_comp Cobham.fstBlock_mem_FP (RationalWordSumFP.sum_fp dimension_unary hshrunk)))

private theorem normalize_exact (lo hi x : ℚ) (h : lo < hi) :
    normalize (rat lo) (rat hi) (rat x) = rat ((min hi (max lo x) - lo) / (hi - lo)) := by
  classical
  have hmax : larger (rat lo) (rat x) = rat (max lo x) := by
    rcases le_total lo x with hh | hh
    · simp [larger, RationalWordOrderFP.le_exact, hh]
    · by_cases h' : lo ≤ x
      · have he := le_antisymm hh h'
        simp [larger, RationalWordOrderFP.le_exact, he]
      · simp [larger, RationalWordOrderFP.le_exact, h', max_eq_left hh]
  rw [normalize, hmax, RationalWordFieldFP.minimum_exact, run_rat, run_rat]
  simp only [Op.eval, RationalWordFieldFP.inverse_pos (hi - lo) (sub_pos.mpr h), run_rat, div_eq_mul_inv]

theorem normalizedCoordinate_exact {N : ℕ} (a : PacketData N)
    (hδ : a.δ < 1) (hP : 0 < a.P) (j : Fin (stateDimension N)) :
    ∃ q : ℚ, normalizedCoordinate (child a.word j.val) = rat q ∧
      (q : ℝ) = stateToUnit (a.δ : ℝ) (a.P : ℝ)
        (update (fun i g => (a.v i g : ℝ)) (a.δ : ℝ) (a.P : ℝ) a.toState) j := by
  obtain ⟨k, rfl⟩ := (stateCode N).surjective j
  have hsize : size a.word = N := by simp [PacketData.word]
  have hfloor : floorWord a.word = rat a.δ := by simp [PacketData.word]
  have hlimit : priceLimitWord a.word = rat a.P := by simp [PacketData.word]
  have hfirst (k : ℕ) : pairFst (child a.word k) = a.word := by simp [child]
  have hindex (k : ℕ) : idx (child a.word k) = k := by simp [idx, child]
  have hnegLimit : run .sub (rat 0) (priceLimitWord a.word) = rat (-a.P) := by
    rw [hlimit, run_rat]
    simp [Op.eval]
  simp only [stateToUnit, Equiv.symm_apply_apply]
  rcases k with ⟨i, g⟩ | (i | (g | i))
  · have hN : 0 < N := (Nat.zero_le i.val).trans_lt i.isLt
    have haddr : (stateCode N (.inl (i, g))).val = g.val + N * i.val := by
      simp [stateCode, finProdFinEquiv_apply_val]
    have hsmall : g.val + N * i.val < N * N := (finProdFinEquiv (i,g)).isLt
    have hrow : (g.val + N * i.val) / N = i.val := by
      rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt g.isLt, zero_add]
    have hcol : (g.val + N * i.val) % N = g.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt g.isLt]
    let r := a.x i g + a.w i * a.v i g - a.ξ i - a.p g
    refine ⟨(min 2 (max 0 r) - 0) / (2 - 0), ?_, ?_⟩
    · rw [normalizedCoordinate, hfirst, hindex, haddr, hsize, ite_eq_left hsmall, hrow, hcol,
        allocationRaw_exact]
      exact normalize_exact 0 2 r (by norm_num)
    · simp [r, coordinateValue, coordinateLow, coordinateHigh, update, PacketData.toState, clip]
  · have haddr : (stateCode N (.inr (.inl i))).val = N * N + i.val := by
      simp [stateCode, finSumFinEquiv, Nat.add_comm]
    have hsmall : N * N + i.val < N * N + N := Nat.add_lt_add_left i.isLt _
    have hnot : ¬ N * N + i.val < N * N := by omega
    let r := a.ξ i + (∑ g, a.x i g) - 1
    refine ⟨(min a.P (max (-a.P) r) - (-a.P)) / (a.P - (-a.P)), ?_, ?_⟩
    · rw [normalizedCoordinate, hfirst, hindex, haddr, hsize, ite_eq_right hnot, ite_eq_left hsmall,
        Nat.add_sub_cancel_left, hnegLimit, hlimit, priceRaw_exact]
      exact normalize_exact (-a.P) a.P r (by linarith)
    · simp [r, coordinateValue, coordinateLow, coordinateHigh, update, PacketData.toState, clip]
  · have haddr : (stateCode N (.inr (.inr (.inl g)))).val = N * N + N + g.val := by
      simp [stateCode, finSumFinEquiv, Nat.add_assoc, Nat.add_comm]
      omega
    have hsmall : N * N + N + g.val < N * N + N + N := Nat.add_lt_add_left g.isLt _
    have hnot₁ : ¬ N * N + N + g.val < N * N := by omega
    have hnot₂ : ¬ N * N + N + g.val < N * N + N := by omega
    let r := a.p g + (∑ i, a.x i g) - 1
    refine ⟨(min a.P (max (-a.P) r) - (-a.P)) / (a.P - (-a.P)), ?_, ?_⟩
    · rw [normalizedCoordinate, hfirst, hindex, haddr, hsize, ite_eq_right hnot₁,
        ite_eq_right hnot₂, ite_eq_left hsmall, Nat.add_sub_cancel_left,
        hnegLimit, hlimit, priceRaw_exact]
      exact normalize_exact (-a.P) a.P r (by linarith)
    · simp [r, coordinateValue, coordinateLow, coordinateHigh, update, PacketData.toState, clip]
  · have haddr : (stateCode N (.inr (.inr (.inr i)))).val = N * N + N + N + i.val := by
      simp [stateCode, finSumFinEquiv, Nat.add_assoc, Nat.add_comm]
      omega
    have hnot₁ : ¬ N * N + N + N + i.val < N * N := by omega
    have hnot₂ : ¬ N * N + N + N + i.val < N * N + N := by omega
    have hnot₃ : ¬ N * N + N + N + i.val < N * N + N + N := by omega
    let r := a.w i + (∑ j, max 0 ((∑ g, a.x j g * a.v i g) - (∑ g, a.x i g * a.v i g))) -
      ∑ j, max 0 ((∑ g, a.x i g * a.v j g) - (∑ g, a.x j g * a.v j g))
    refine ⟨(min 1 (max a.δ r) - a.δ) / (1 - a.δ), ?_, ?_⟩
    · rw [normalizedCoordinate, hfirst, hindex, haddr, hsize, ite_eq_right hnot₁,
        ite_eq_right hnot₂, ite_eq_right hnot₃, Nat.add_sub_cancel_left, hfloor, weightRaw_exact]
      exact normalize_exact a.δ 1 r hδ
    · simp [r, coordinateValue, coordinateLow, coordinateHigh, update, PacketData.toState, clip,
        envyUpdate, envyFlow, Hardness.crossValue]

theorem simplexImage_exact {N : ℕ} (a : PacketData N)
    (hN : 0 < N) (hδ : a.δ < 1) (hP : 0 < a.P) :
    ∃ f : Fin (stateDimension N + 1) → ℚ,
      (∀ j, simplexImage (child a.word j.val) = rat (f j)) ∧
      ∀ j, (f j : ℝ) = encodeBox (stateToUnit (a.δ : ℝ) (a.P : ℝ)
        (update (fun i g => (a.v i g : ℝ)) (a.δ : ℝ) (a.P : ℝ) a.toState)) j := by
  choose q hq he using normalizedCoordinate_exact a hδ hP
  let d := stateDimension N
  have hD : dimension a.word = d := by simp [dimension, PacketData.word, d]
  have hd : 0 < d := by dsimp [d, stateDimension]; positivity
  let f : Fin (d + 1) → ℚ := Fin.lastCases (1 - ∑ i, q i / (d : ℚ)) (fun i => q i / (d : ℚ))
  have hs (j : Fin d) : shrunk (child a.word j.val) = rat (q j / (d : ℚ)) := by
    rw [shrunk, hq j, show pairFst (child a.word j.val) = a.word by simp [child],
      hD, RationalWordOrderFP.inverse_exact hd, run_rat]
    simp only [Op.eval, div_eq_mul_inv]
  have hsum : RationalWordSumFP.sum dimension shrunk a.word = rat (∑ j, q j / (d : ℚ)) :=
    sum_fin_exact _ _ _ _ hD hs
  refine ⟨f, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change simplexImage (child a.word (Fin.last d).val) = rat (f (Fin.last d))
      simp only [simplexImage, child, idx, pairFst_pair, pairSnd_pair, List.length_replicate,
        Fin.val_last, hD, lt_irrefl, ite_false, hsum, run_rat, Op.eval, f, Fin.lastCases_last]
    · change simplexImage (child a.word (Fin.castSucc i : Fin (d + 1)).val) =
        rat (f (Fin.castSucc i))
      have hidx : idx (child a.word i.val) = i.val := by simp [idx, child]
      have hs' : (idx (child a.word i.val)) < dimension (pairFst (child a.word i.val)) :=
        by rw [hidx, show pairFst (child a.word i.val) = a.word by simp [child], hD]; exact i.isLt
      rw [Fin.val_castSucc, simplexImage, ite_eq_left hs']
      simpa only [f, Fin.lastCases_castSucc] using hs i
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hlast : f (Fin.last (stateDimension N)) = 1 - ∑ i : Fin d, q i / (d : ℚ) := by
        change f (Fin.last d) = _
        simp only [f, Fin.lastCases_last]
        rfl
      rw [hlast]
      simp only [encodeBox, Fin.lastCases_last, Rat.cast_sub, Rat.cast_sum, Rat.cast_div,
        Rat.cast_natCast, Rat.cast_one, he, d]
    · simp only [f, encodeBox, Fin.lastCases_castSucc, Rat.cast_div, Rat.cast_natCast, he]
      rfl

end FairDivision.FE.MixedManna.DivisibleMembership.ClippedWords
