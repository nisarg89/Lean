import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptBundleWords
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerRationalFirstMinimumPrefix
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FiniteRegularizationParameters

/-! Exact physical implementation of the manuscript's rational shifted-divergence colour. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace FairDivision.FE.MixedManna.ManuscriptColourWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open UniformLaxProgramFP (child)
open FairDivision.FE.MixedManna.Interval
open FairDivision.FE.MixedManna.Interval.LabelBundle (W idx base query)
open SpernerRationalFirstMinimumPrefix

noncomputable def raw (u : W) :=
  let z := base u
  let wi := LabelSource.wt z (idx (pairFst u))
  let wj := LabelSource.wt z (idx u)
  run .sub (run .add (run .mul wi (ManuscriptBundleWords.residual u)) (run .mul (rat membershipGamma) (run .sub wj wi)))
    (run .mul (rat 4) (LabelSource.delta z))

noncomputable def arc (u : W) : W := by
  classical
  exact if idx (pairFst u) = idx u then rat 0
    else if RationalWordOrderFP.nonneg (raw u) then raw u else rat 0

def reverse (u : W) := query (base u) (idx u) (idx (pairFst u))
def count (z : W) := LabelSource.N (pairFst z)
noncomputable def divergence (u : W) :=
  run .sub (RationalWordSumFP.sum count arc u) (RationalWordSumFP.sum count (arc ∘ reverse) u)
noncomputable def colour := RationalWordExtremumFP.index false LabelSource.N divergence

theorem physical : UnaryFn colour := by
  classical
  have fst := Cobham.fstBlock_mem_FP
  have baseFP : base ∈ FP := mem_FP_comp fst fst
  have firstIndex := UnaryFn.index.comp fst
  have wi := (LabelSource.reads baseFP firstIndex (UnaryFn.const 0)).2.1
  have wj := (LabelSource.reads baseFP UnaryFn.index (UnaryFn.const 0)).2.1
  have delta := mem_FP_comp (g := LabelSource.delta) baseFP LabelSource.fields.2.2
  have rawFP : raw ∈ FP := run_mem_FP .sub
    (run_mem_FP .add (run_mem_FP .mul wi ManuscriptBundleWords.physical)
      (run_mem_FP .mul (constFn_mem_FP _) (run_mem_FP .sub wj wi)))
    (run_mem_FP .mul (constFn_mem_FP _) delta)
  have diagonal : FPPred (fun u => idx (pairFst u) = idx u) :=
    FPPred.eq firstIndex UnaryFn.index
  have zero : (fun _ : W => rat 0) ∈ FP := constFn_mem_FP _
  have flow : arc ∈ FP :=
    diagonal.ite_mem_FP zero ((RationalWordOrderFP.nonneg_pred.comp rawFP).ite_mem_FP rawFP zero)
  have reverseFP : reverse ∈ FP :=
    mem_FP_pair (mem_FP_pair baseFP UnaryFn.index.mem_FP) firstIndex.mem_FP
  have countFP : UnaryFn count := LabelSource.fields.1.comp fst
  have divFP : divergence ∈ FP := run_mem_FP .sub
    (RationalWordSumFP.sum_fp countFP flow)
    (RationalWordSumFP.sum_fp countFP (mem_FP_comp reverseFP flow))
  exact RationalWordExtremumFP.index_unary false LabelSource.fields.1 divFP

theorem exact {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) (z : W)
    (v : Fin n → Fin m → ℚ) (rho delta : ℚ) (w : Fin n → ℚ) (A : BalancedAllocation n m)
    (sp : LabelSource.Spells z v A.1 (spernerRationalWeight n rho w) delta) :
    colour z = (spernerRationalShiftedLabel hn hm v rho membershipGamma delta w A).val := by
  classical
  let flow := spernerRationalShiftedFlow hn hm v rho membershipGamma delta w A
  have arcWord (i j : Fin n) : arc (query z i j) = rat (flow i j) := by
    have diagonal : (idx (pairFst (query z i j)) = idx (query z i j)) ↔ i = j := by
      simpa only [idx, query, child, pairFst_pair, pairSnd_pair, List.length_replicate] using
        (Fin.ext_iff.symm : i.val = j.val ↔ i = j)
    by_cases same : i = j
    · have sameWord := diagonal.mpr same
      simp only [arc, ite_eq_left sameWord, flow, spernerRationalShiftedFlow, ite_eq_left same]
    · have rawWord : raw (query z i j) = rat
          (spernerRationalWeight n rho w i * rationalFairnessResidual hn hm v A i j +
            membershipGamma * (spernerRationalWeight n rho w j - spernerRationalWeight n rho w i) -
            4 * delta) := by
        unfold raw
        rw [ManuscriptBundleWords.exact_residual hn hm z v A (spernerRationalWeight n rho w) delta sp i j]
        simp only [base, idx, query, child, pairFst_pair, pairSnd_pair, List.length_replicate,
          sp.hw, sp.hd, run_rat, Op.eval]
      simp only [arc, ite_eq_right (fun h => same (diagonal.mp h)), rawWord,
        RationalWordOrderFP.nonneg_exact, flow, spernerRationalShiftedFlow, ite_eq_right same]
      split_ifs with h
      · rw [max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h)]
  let d := spernerRationalShiftedDivergence hn hm v rho membershipGamma delta w A
  have divWord (i : Fin n) : divergence (child z i) = rat (d i) := by
    have countWord : count (child z i) = n := by
      simp only [count, child, pairFst_pair, sp.hn]
    let out (j : ℕ) := if h : j < n then flow i ⟨j,h⟩ else 0
    let incoming (j : ℕ) := if h : j < n then flow ⟨j,h⟩ i else 0
    have outWord (j : ℕ) (hj : j < count (child z i)) :
        arc (child (child z i) j) = rat (out j) := by
      rw [countWord] at hj
      simpa only [out,dite_eq_left hj,query] using arcWord i ⟨j,hj⟩
    have inWord (j : ℕ) (hj : j < count (child z i)) :
        (arc ∘ reverse) (child (child z i) j) = rat (incoming j) := by
      rw [countWord] at hj
      have reversed : reverse (child (child z i) j) = query z j i := by
        simp only [reverse, query, base, idx, child, pairFst_pair, pairSnd_pair, List.length_replicate]
      simpa only [Function.comp_apply, reversed, incoming, dite_eq_left hj] using arcWord ⟨j,hj⟩ i
    rw [divergence, RationalWordSumFP.sum_exact _ out outWord,
      RationalWordSumFP.sum_exact _ incoming inWord, countWord,
      ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, run_rat]
    have outIndex (j : Fin n) : out j.val = flow i j := dite_eq_left j.isLt
    have inIndex (j : Fin n) : incoming j.val = flow j i := dite_eq_left j.isLt
    simp only [d, spernerRationalShiftedDivergence, Op.eval, outIndex, inIndex, flow]
  obtain ⟨i, index, _, minimum, first⟩ := RationalWordExtremumFP.correct_first false
    (k := LabelSource.N) (entry := divergence) z sp.hn hn d divWord
  have argmin : List.argmin d (List.finRange n) = some i :=
    List.argmin_eq_some_iff.mpr
      ⟨List.mem_finRange i, fun j _ => minimum j,
        fun j _ hj => by simpa only [List.idxOf_finRange] using first j hj⟩
  have label := firstMinimumPrefix_divergence_label hn hm v rho membershipGamma delta w A
  rw [firstMinimumPrefix_full, argmin] at label
  exact index.trans (congrArg Fin.val (Option.some.inj label))

end FairDivision.FE.MixedManna.ManuscriptColourWords
