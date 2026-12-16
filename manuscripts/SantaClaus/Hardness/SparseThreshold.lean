import SantaClaus.Hardness.SparseWires
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudget

/-! Compute the exact dyadic branching threshold with a bounded unary search. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

def threshold (s : ℕ) := SparseBudget.chooseM 3 1 s (by decide)

def adequate (s m : ℕ) : Prop :=
  2 ≤ m ∧ 16 ≤ m ∧ 16 * Nat.clog 2 (4 * (4 * (1 + 3*m)) * m) * s ≤ 1 * m

-- uses:
theorem adequate_iff (s i : ℕ) :
    adequate s (2^i) ↔ SparseBudget.parameterTest 3 1 s i = true := by
  unfold SparseBudget.parameterTest adequate
  have hd : SparseCharging.depthConstant 3 (2^i) = 4 * (1 + 3 * 2^i) := by
    simp [SparseCharging.depthConstant, Finset.sum_range_succ]
  have hr : SparseCharging.rightConstant 3 = 16 := by
    norm_num [SparseCharging.rightConstant, Finset.sum_range_succ]
  rw [decide_eq_true_eq, hr, hd]

-- uses:
theorem adequate_fp {s m : Word → ℕ} (hs : UnaryFn s) (hm : UnaryFn m) :
    FPPred (fun z => adequate (s z) (m z)) := by
  have hd := (UnaryFn.const 4).mul ((UnaryFn.const 1).add ((UnaryFn.const 3).mul hm))
  have hl := (UnaryFn.const 2).clog (((UnaryFn.const 4).mul hd).mul hm)
  exact (FPPred.le (UnaryFn.const 2) hm).and
    ((FPPred.le (UnaryFn.const 16) hm).and
      (FPPred.le (((UnaryFn.const 16).mul hl).mul hs) ((UnaryFn.const 1).mul hm)))

-- uses: adequate_iff adequate_fp
theorem threshold_fp {s : Word → ℕ} (hs : UnaryFn s) (hp : ∀ z, 0 < s z) :
    UnaryFn (fun z => threshold (s z)) := by
  classical
  obtain ⟨K, _, hK⟩ := SparseBudget.choose_encoding_bounds 3
  let e := fun z => SparseBudget.chooseExponent 3 1 (s z) (by decide)
  let bound := fun z => K * (s z)^2
  have hb : UnaryFn bound := (UnaryFn.const K).mul (hs.pow_const 2)
  have hcap (z : Word) : 2 ^ e z ≤ bound z := (hK 1 (s z) (by decide) (hp z)).1
  have he : UnaryFn e := by
    have ht := adequate_fp hs.lift ((UnaryFn.const 2).powMin UnaryFn.index hb.lift)
    apply ((hb.add (UnaryFn.const 1)).find ht).of_eq
    intro z
    have hlt : e z < bound z + 1 := Nat.lt_two_pow_self.trans_le ((hcap z).trans
      (Nat.le_succ _))
    apply (List.findIdx_eq (by simpa using hlt)).mpr
    constructor
    · simp only [List.getElem_range, pairFst_pair, pairSnd_pair, List.length_replicate,
        decide_eq_true_eq, min_eq_left (hcap z)]
      exact (adequate_iff _ _).mpr (SparseBudget.chooseExponent_spec _ _ _ _)
    · intro i hi
      have hi' := (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans (hcap z)
      simp only [List.getElem_range, pairFst_pair, pairSnd_pair, List.length_replicate,
        decide_eq_false_iff_not, min_eq_left hi']
      exact fun h => (not_le_of_gt hi) (SparseBudget.chooseExponent_le _ _ _ i _
        ((adequate_iff _ _).mp h))
  exact (UnaryFn.const 2).pow_of_le he hb hcap

-- uses:
theorem threshold_pos (s : ℕ) : 2 ≤ threshold s := by
  exact (SparseBudget.chooseM_spec 3 1 s (by decide)).1

end SantaClaus.Sparse
