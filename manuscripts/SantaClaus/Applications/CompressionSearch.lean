import SantaClaus.Applications.CompressionRows
import Algorithms.SC.TrialAmplification

/-! Exact checking and recovery by successive restrictions. A wrong
decision has a first point of divergence from the fixed ideal path.
No independence between the prefixes is needed. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity
open scoped Classical

variable {k q n : ℕ}

def advance (test : Word → Bool) (w : Word) := w ++ [!test (w ++ [false])]

def walk (test : Word → Bool) (j : ℕ) := (advance test)^[j] []

def exactTest (P : Pick k q → Prop) := fun w => decide (possible P w)

-- uses:
theorem walk_succ (f : Word → Bool) (j : ℕ) :
    walk f (j+1) = advance f (walk f j) := by
  exact Function.iterate_succ_apply' _ _ _

-- uses:
theorem exhaustive (P : Pick k q → Prop) :
    (∃ i < 2^(k*q), P (recover k q (Nat.toBitsLE (k*q) i))) ↔ ∃ a, P a := by
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨_,hi⟩
  · rintro ⟨a,ha⟩
    let v := fun z : Fin k × Fin q => a z.1 z.2
    let e : (Fin k × Fin q) ≃ Fin (k*q) := finProdFinEquiv
    refine ⟨_,Enumeration.code_lt e v,?_⟩
    suffices h : recover k q (Nat.toBitsLE (k*q) (Enumeration.code e v)) = a by rwa [h]
    funext i j
    change (Nat.toBitsLE _ _)[q*i.val+j.val]?.getD false = _
    rw [add_comm]
    exact congrFun (Enumeration.decode_code e v) (i,j)

-- uses: walk_succ
theorem walk_size (f : Word → Bool) (j : ℕ) : (walk f j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [walk_succ,advance,ih]

-- uses: walk_succ root split finish walk_size
theorem exact_search {P : Pick k q → Prop} (hp : ∃ a, P a) :
    P (recover k q (walk (exactTest P) (k*q))) := by
  have ok (j : ℕ) (hj : j ≤ k*q) : possible P (walk (exactTest P) j) := by
    induction j with
    | zero => exact (root P).mpr hp
    | succ j ih =>
      let v := walk (exactTest P) j
      have hl : v.length < k*q := by rw [show v.length = j from walk_size _ _]; exact hj
      rw [walk_succ]
      change possible P (v ++ [!decide (possible P (v ++ [false]))])
      by_cases h : possible P (v ++ [false])
      · simp only [h,decide_true,Bool.not_true]
      obtain ⟨b,hb⟩ := split P v hl (ih (by omega))
      cases b
      · exact (h hb).elim
      · simp only [h,decide_false,Bool.not_false]
        exact hb
  exact finish _ _ (walk_size _ _).ge (ok _ le_rfl)

-- uses: walk_succ unionProb_le bitAverage_const
theorem mismatch {δ : ℝ} (f : Word → Bool) (test : Word → Word → Bool)
    (h : ∀ w, eventProb n (fun b => test b w ≠ f w) ≤ δ) (j : ℕ) :
    eventProb n (fun b => walk (test b) j ≠ walk f j) ≤ j*δ := by
  induction j with
  | zero =>
    simp only [show ∀ g, walk g 0 = [] from fun g => rfl,ne_eq,not_true_eq_false,
      eventProb,ite_false,bitAverage_const,Nat.cast_zero,zero_mul,le_refl]
  | succ j ih =>
    let u := walk f j ++ [false]
    apply le_trans _ ((add_le_add ih (h u)).trans_eq (by push_cast; ring))
    apply unionProb_le
    intro b hb
    by_contra! he
    apply hb
    rw [walk_succ,walk_succ,he.1]
    unfold advance
    rw [show test b (walk f j ++ [false]) = _ from he.2]

-- uses: mismatch exact_search bitAverage_mono
theorem recovery_error {δ : ℝ} {P : Pick k q → Prop} (hp : ∃ a, P a)
    (test : Word → Word → Bool)
    (h : ∀ w, eventProb n (fun b => test b w ≠ exactTest P w) ≤ δ) :
    eventProb n (fun b => ¬ P (recover k q (walk (test b) (k*q)))) ≤ ↑(k*q)*δ := by
  apply le_trans _ (mismatch (exactTest P) test h (k*q))
  unfold eventProb
  apply bitAverage_mono
  intro b _
  by_cases h₀ : walk (test b) (k*q) = walk (exactTest P) (k*q)
  · simp [h₀,exact_search hp]
  · simp only [h₀,ne_eq,not_false_eq_true,ite_true]
    split <;> norm_num

-- uses: walk_succ walk_size
theorem walk_fp {test : Word → Word → Bool} {j : Word → ℕ} (hj : UnaryFn j)
    (h : ∀ {x w : Word → Word}, x ∈ FP → w ∈ FP →
      (fun z => [test (x z) (w z)]) ∈ FP) :
    (fun z => walk (test z) (j z)) ∈ FP := by
  let step := fun z => pair (pairFst z) (advance (test (pairFst z)) (pairSnd z))
  let start := fun z => pair z []
  have hs : step ∈ FP := by
    have bit := h Cobham.fstBlock_mem_FP
      (Cobham.appendFn_mem_FP Cobham.sndBlock_mem_FP (constFn_mem_FP [false]))
    have neg : (fun z => [!test (pairFst z) (pairSnd z ++ [false])]) ∈ FP := by
      apply mem_FP_of_eq ((FPPred.getBit bit (UnaryFn.const 0)).not.flag_mem_FP)
      intro z
      simp
    exact mem_FP_pair Cobham.fstBlock_mem_FP (Cobham.appendFn_mem_FP Cobham.sndBlock_mem_FP neg)
  have h₀ : start ∈ FP := mem_FP_pair id_mem_FP (constFn_mem_FP [])
  have eq (z : Word) (i : ℕ) : step^[i] (start z) = pair z (walk (test z) i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,walk_succ]
      simp only [step,pairFst_pair,pairSnd_pair]
  have short (z : Word) (i : ℕ) (_ : i < (List.replicate (j z) true).length) :
      (step^[i+1] (start z)).length ≤ (step^[i] (start z)).length + 1 := by
    rw [eq,eq,pair_length,pair_length,walk_size,walk_size]
    omega
  have it := iterate_mem_FP_of_step_le hs h₀ hj.mem_FP 1 short
  apply mem_FP_of_eq (mem_FP_comp it Cobham.sndBlock_mem_FP)
  intro z
  simp only [Function.comp_apply,List.length_replicate,eq,pairSnd_pair]

end SantaClaus.Compression

