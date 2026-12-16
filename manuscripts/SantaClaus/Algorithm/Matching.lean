import Algorithms.SC.SupportPermutation
import Algorithms.SC.LPWriter
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowWordProgram

/-! A uniform matching function on the positive support of a square rational matrix. -/
noncomputable section
namespace SantaClaus
open Complexity

open Complexity.Tactic.PolyTime FairDivision.FE FairDivision.Optimization
open RationalWordOpsFP BoundedFlowWordProgram
open Lax109476.RationalEncoding
namespace SupportNetwork

variable {n : ℕ}

def data (A : Fin n → Fin n → ℚ) : BoundedFlowProgram.Data (n+n) (n*n) where
  tail e := finSumFinEquiv (.inl (finProdFinEquiv.symm e).1)
  head e := finSumFinEquiv (.inr (finProdFinEquiv.symm e).2)
  supply v := if v.val < n then 1 else -1
  cap e := if 0 < A (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2 then 1 else 0
  primary _ := 0
  secondary := BoundedFlowRadix.tie 2

def matrix (y : Fin (n*n) → ℚ) (i j : Fin n) : ℚ := y (finProdFinEquiv (i,j))

def admissible (A : Fin n → Fin n → ℚ) (y : Fin (n*n) → ℚ) : Prop :=
  let D := data A
  BoundedRationalFlowFeasible D.tail D.head D.supply D.cap y

variable (A : Fin n → Fin n → ℚ)

theorem constraints (y : Fin (n*n) → ℚ) : admissible A y ↔
    (∀ i j, 0 ≤ matrix y i j ∧ matrix y i j ≤ (if 0 < A i j then 1 else 0)) ∧
    (∀ i, ∑ j, matrix y i j = 1) ∧ (∀ j, ∑ i, matrix y i j = 1) := by
  let D := data A
  have cap (i j : Fin n) : (((data A).cap (finProdFinEquiv (i,j))) : ℚ) =
      (if 0 < A i j then 1 else 0) := by
    simp only [data, Equiv.symm_apply_apply]
    split <;> simp
  have lhs (i : Fin n) :
      (∑ e, directedIncidenceRat D.tail D.head (finSumFinEquiv (.inl i)) e * y e) =
        ∑ j, matrix y i j := by
    rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp
      (fun e => directedIncidenceRat D.tail D.head (finSumFinEquiv (.inl i)) e * y e),
      Fintype.sum_prod_type, Finset.sum_comm]
    simp only [D, data, directedIncidenceRat, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
      Sum.inl.injEq, reduceCtorEq, ite_false, sub_zero, ite_mul, one_mul, zero_mul]
    simp [matrix]
  have rhs (j : Fin n) :
      (∑ e, directedIncidenceRat D.tail D.head (finSumFinEquiv (.inr j)) e * y e) =
        -(∑ i, matrix y i j) := by
    rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp
      (fun e => directedIncidenceRat D.tail D.head (finSumFinEquiv (.inr j)) e * y e),
      Fintype.sum_prod_type]
    simp only [D, data, directedIncidenceRat, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
      Sum.inr.injEq, reduceCtorEq, ite_false, zero_sub, neg_mul, ite_mul, one_mul, zero_mul]
    simp [matrix]
  have left (i : Fin n) : (D.supply (finSumFinEquiv (.inl i)) : ℚ) = 1 := by
    simp [D, data]
  have right (j : Fin n) : (D.supply (finSumFinEquiv (.inr j)) : ℚ) = -1 := by
    simp [D, data]
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨fun i j => ?_, fun i => (lhs i).symm.trans ((hs _).trans (left i)), fun j => ?_⟩
    · rw [← cap]
      exact h _
    · exact neg_injective ((rhs j).symm.trans ((hs _).trans (right j)))
  · rintro ⟨h,hr,hc⟩
    constructor
    · intro e
      obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective e
      rw [cap]
      exact h i j
    · intro v
      obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective v
      rcases v with i|j
      · exact (lhs i).trans ((hr i).trans (left i).symm)
      · exact (rhs j).trans ((congrArg Neg.neg (hc j)).trans (right j).symm)

theorem exists_flow (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, 0 < A i (σ i)) :
    ∃ y, admissible A y := by
  let y : Fin (n*n) → ℚ := fun e =>
    if (finProdFinEquiv.symm e).2 = σ (finProdFinEquiv.symm e).1 then 1 else 0
  have hy (i j : Fin n) : matrix y i j = (if j = σ i then 1 else 0) := by
    simp only [matrix, y, Equiv.symm_apply_apply]
  refine ⟨y, (constraints A y).mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j
    by_cases h : j = σ i
    · simp [hy, h, hσ]
    · rw [hy, ite_eq_right h]
      split <;> norm_num
  · intro i
    simp [hy]
  · intro j
    simp [hy, ← Equiv.symm_apply_eq]

theorem recover (y : Fin (n*n) → ℚ) (hf : admissible A y)
    (hi : BoundedFlowUniqueOptimum.IntegralFlow y) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, 0 < A i (σ i)) ∧
      ∀ i j : Fin n, 0 < matrix y i j ↔ j = σ i := by
  obtain ⟨hb,hr,hc⟩ := (constraints A y).mp hf
  obtain ⟨σ, hσ⟩ := integralPermutation (matrix y) (fun i j => (hb i j).1)
    (fun i j => hi _) hr hc
  refine ⟨σ, fun i => ?_, hσ⟩
  by_contra h
  have hl := (hb i (σ i)).2
  rw [ite_eq_right h] at hl
  exact ((hσ i (σ i)).mpr rfl).not_ge hl

def input := pack [natBits n, tab (fun i => tab (fun j => ratBits (A i j)))]
def dim (z : Word) := cappedNat (fieldAt z 0) (fieldAt z 1).length
def entry (z : Word) (i j : ℕ) := rationalFields (fieldAt (fieldAt (fieldAt z 1) i) j)
def weight (e : ℕ) := rationalFields (pack [[false], List.replicate e false ++ [true], [true]])
def flag (i j : ℕ) := if i = j then rat 1 else rat 0

open scoped Classical in
def fields : Fields where
  n z := dim z + dim z
  k z := dim z * dim z
  inc z i e := if i < dim z + dim z ∧ e < dim z * dim z then
    run .sub (flag i (e / dim z)) (flag i (dim z + e % dim z)) else rat 0
  cap z e := if e < dim z * dim z then
    if RationalWordOrderFP.le (entry z (e / dim z) (e % dim z)) (rat 0) then rat 0 else rat 1
    else rat 0
  sup z i := if i < dim z then rat 1 else if i < dim z + dim z then rat (-1) else rat 0
  pri _ _ := rat 0
  sec z e := if e < dim z * dim z then weight e else rat 0

theorem dim_fp : UnaryFn dim := by
  exact cappedNat_fp (fieldAt_fp id_mem_FP (UnaryFn.const 0))
    (UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const 1)))
theorem polynomial : BoundedFlowWordProgram.Polynomial fields := by
  classical
  have fflag {u v : Word → ℕ} (hu : UnaryFn u) (hv : UnaryFn v) :
      (fun z => flag (u z) (v z)) ∈ FP :=
    (FPPred.eq hu hv).ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)
  have h0 := constFn_mem_FP (rat 0)
  have h1 := constFn_mem_FP (rat 1)
  have hk := dim_fp.mul dim_fp
  refine ⟨dim_fp.add dim_fp, hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro z i e hz hi he
    have h := dim_fp.comp hz
    have g := (FPPred.lt hi (h.add h)).and (FPPred.lt he (h.mul h))
    exact g.ite_mem_FP (run_mem_FP .sub (fflag hi (he.div h))
      (fflag hi (h.add (he.mod h)))) h0
  · intro z e hz he
    have h := dim_fp.comp hz
    have r := mem_FP_comp (fieldAt_fp (fieldAt_fp
      (fieldAt_fp hz (UnaryFn.const 1)) (he.div h)) (he.mod h)) rationalFields_fp
    exact (FPPred.lt he (hk.comp hz)).ite_mem_FP
      ((RationalWordOrderFP.le_pred r h0).ite_mem_FP h0 h1) h0
  · intro z i hz hi
    have h := dim_fp.comp hz
    exact (FPPred.lt hi h).ite_mem_FP h1
      ((FPPred.lt hi (h.add h)).ite_mem_FP (constFn_mem_FP _) h0)
  · intro z e hz he
    exact h0
  · intro z e hz he
    have b := Cobham.appendFn_mem_FP (he.replicate_mem_FP false) (constFn_mem_FP [true])
    have u := Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false]))
      (Cobham.appendFn_mem_FP (frame_fp b) (constFn_mem_FP (pack [[true]])))
    exact (FPPred.lt he (hk.comp hz)).ite_mem_FP (mem_FP_comp u rationalFields_fp) h0
theorem weight_exact (e : ℕ) : weight e = rat ((2 : ℚ)^e) := by
  have hb : (2^e).bits = List.replicate e false ++ [true] := by
    induction e with
    | zero => decide
    | succ e ih => rw [pow_succ, Nat.mul_comm, Nat.bit0_bits _ (by positivity),
        ih, List.replicate_succ]; rfl
  have he : (2 : ℚ)^e = ((2^e : ℕ) : ℚ) := by simp
  rw [he, ← rationalFields_ratBits]
  have hs : ¬ (2 : ℚ)^e < 0 := not_lt.mpr (by positivity)
  simp [ratBits, weight, natBits, hb, hs, show Nat.bits 1 = [true] by decide]
theorem dim_exact : dim (input A) = n := by
  let rows := tab (fun i => tab (fun j => ratBits (A i j)))
  have h0 : fieldAt (input A) 0 = natBits n :=
    fieldAt_pack [natBits n, rows] 0 (by simp)
  have h1 : fieldAt (input A) 1 = rows :=
    fieldAt_pack [natBits n, rows] 1 (by simp)
  rw [dim, h0, h1, cappedNat_bits (table_width _)]
theorem entry_exact (i j : Fin n) : entry (input A) i j = rat (A i j) := by
  let rows := tab (fun i => tab (fun j => ratBits (A i j)))
  have h1 : fieldAt (input A) 1 = rows :=
    fieldAt_pack [natBits n, rows] 1 (by simp)
  rw [entry, h1]
  unfold rows
  rw [fieldAt_tab, fieldAt_tab, rationalFields_ratBits]
theorem spells : Spells fields (input A) (data A) := by
  have h := dim_exact A
  have inc (i : Fin (n+n)) (e : Fin (n*n)) :
      run .sub (flag i.val (e.val/n)) (flag i.val (n + e.val%n)) =
        rat (directedIncidenceRat (data A).tail (data A).head i e) := by
    change run .sub (flag i.val ((data A).tail e).val) (flag i.val ((data A).head e).val) = _
    simp only [flag, directedIncidenceRat, Fin.ext_iff]
    split_ifs <;> rw [run_rat] <;> rfl
  refine ⟨by simp only [fields,h], by simp only [fields,h], ?_, ?_, ?_, ?_, ?_⟩
  · intro i e
    by_cases hi : i < n+n
    · by_cases he : e < n*n
      · simpa only [fields,h,hi,he,and_self,ite_true,fill,dite_eq_left] using
          inc ⟨i,hi⟩ ⟨e,he⟩
      · simp [fields,h,hi,he,fill]
    · simp [fields,h,hi,fill]
  · intro e
    by_cases he : e < n*n
    · simp only [fields,h,he,ite_true,fill,dite_eq_left]
      let a : Fin (n*n) := ⟨e,he⟩
      have r : entry (input A) (e / n) (e % n) =
          rat (A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) :=
        entry_exact A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
      change _ = rat (((data A).cap a : ℕ) : ℚ)
      split <;> rename_i hc <;> rw [h,r,RationalWordOrderFP.le_exact] at hc
      · simp only [data, ite_eq_right (not_lt.mpr hc), Nat.cast_zero]
      · simp only [data, ite_eq_left (lt_of_not_ge hc), Nat.cast_one]
    · simp [fields,h,he,fill]
  · intro i
    by_cases hi : i < n
    · simp [fields,h,hi,show i < n+n by omega,fill,data]
    · by_cases hh : i < n+n <;> simp [fields,h,hi,hh,fill,data]
  · intro i
    simp [fields, fill, data]
  · intro e
    by_cases he : e < n*n <;>
      simp [fields,h,he,fill,data,BoundedFlowRadix.tie,weight_exact]

def firstTable (z : Word) := word fields false (pair z (rat 0))
def reply := BoundedFlowWordCalls.runBoth fields.k firstTable (word fields true)
def edge (z : Word) (i j : ℕ) : Prop :=
  ¬ RationalWordOrderFP.le (OptimalPrimalWordFP.read (fun _ => j + dim z * i) reply z) (rat 0)
open scoped Classical in
def output := scanRows dim edge

theorem reply_fp : reply ∈ FP := by
  have hi : firstTable ∈ FP := mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP (rat 0)))
    (word_fp fields polynomial false)
  exact BoundedFlowWordCalls.runBoth_fp polynomial.hk hi (word_fp fields polynomial true)
theorem output_fp : output ∈ FP := by
  classical
  apply scanRows_fp dim_fp
  have root := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have offset := UnaryFn.index.add ((dim_fp.comp root).mul
    (UnaryFn.index.comp Cobham.fstBlock_mem_FP))
  have r := OptimalPrimalWordFP.read_fp offset (mem_FP_comp root reply_fp)
  exact (RationalWordOrderFP.le_pred r (constFn_mem_FP (rat 0))).not
theorem output_exact (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, 0 < A i (σ i)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ i, 0 < A i (τ i)) ∧
      output (input A) = tab (fun i => natBits (τ i).val) := by
  classical
  let z := input A
  let D := data A
  have h := spells A
  have hc (e : Fin (n*n)) : D.cap e < 2 := by
    simp only [D, data]
    split <;> decide
  obtain ⟨y,d,hr,hf,hi,_⟩ := BoundedFlowWordCalls.runBoth_exact D 2 (by decide) hc
    rfl (exists_flow A σ hσ) fields.k firstTable (word fields true) z h.hk
    (word_exact D none fields z h) (fun t => word_exact D (some t) fields z h)
  change reply z = UniformLaxProgramFP.chunk (encodeCertificate (.optimal y d)) at hr
  let x := BoundedFlowProgram.flow (BoundedFlowQueries.named (k := n*n) y)
  obtain ⟨τ,hτ,he⟩ := recover A x hf hi
  refine ⟨τ,hτ,scanRows_exact τ z (dim_exact A) ?_⟩
  intro i j
  let u : Fin (n*n+2) := finSumFinEquiv (.inl (finProdFinEquiv (i,j)))
  have ha : j.val + dim z * i.val = u.val := by
    rw [show dim z = n from dim_exact A]
    rfl
  unfold edge
  rw [OptimalPrimalWordFP.read_correct y d u _ reply z ha hr,
    RationalWordOrderFP.le_exact, not_le]
  exact he i j

end SupportNetwork

theorem perfectMatching_fp :
    ∃ f ∈ FP, ∀ n (A : Fin n → Fin n → ℚ),
      (∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < A i (σ i)) →
      ∃ σ : Equiv.Perm (Fin n), (∀ i, 0 < A i (σ i)) ∧
        f (pack [natBits n, tab (fun i => tab (fun j => ratBits (A i j)))]) =
          tab (fun i => natBits (σ i).val) := by
  refine ⟨SupportNetwork.output, SupportNetwork.output_fp, ?_⟩
  rintro n A ⟨σ, hσ⟩
  exact SupportNetwork.output_exact A σ hσ

end SantaClaus
