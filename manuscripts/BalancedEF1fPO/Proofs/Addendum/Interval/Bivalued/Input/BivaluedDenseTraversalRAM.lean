import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedDenseAxesRAM
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedDenseTable

/-! A fixed finite signed-input RAM program for every cell in the comparison word. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedDenseTraversalRAM

open EF1FPO.V5RamSize OAI.Optimization.LinearProgramming RAM BivaluedCostQuery BivaluedCostQueryRAM
open BivaluedDenseAxesRAM

def walk : ℕ → ℕ → Block
  | 0, _ => BivaluedDenseSweepRAM.sweep
  | d+1, a => axis a (walk d (a+1))

def budget (N r : ℕ) : ℕ → ℕ
  | 0 => (2*r+1)*23+3
  | d+1 => N*(budget N r d+3)+2

def word (N r : ℕ) (v : ℕ → ℚ) : ℕ → ℕ → (ℕ → ℕ) → List ℚ
  | 0, _, pick => List.ofFn fun j : Fin (2*r+1) =>
    if left (v (pick 0)) (v (pick 1)) (v (pick 2)) (v (pick 3)) ((j.val:ℚ)-r) <
        right (v (pick 0)) (v (pick 1)) (v (pick 2)) then 1 else 0
  | d+1, a, pick => wordPrefix (fun i => word N r v d (a+1) (Function.update pick a i)) N

def denseBlock : Block := walk 4 0

private theorem walk_spec {H r N : ℕ} (v : ℕ → ℚ) (d a : ℕ) (arity : a+d = 4)
    (pick : ℕ → ℕ) (s : Memory ℚ) (hs : safe (3+16*(H+1)) s)
    (base : 16 ≤ s.index 7) (stop : s.index 8 = s.index 7+N) (target : s.index 8 ≤ s.index 4)
    (inputs : ∀ i < N, s.data (s.index 7+i) = v i ∧ Height H (v i))
    (one : s.data 12 = 1) (low : s.data 13 = -(r:ℚ)) (size : s.index 6 = 2*r+1)
    (shifts : ∀ j ≤ 2*r+1, Height H ((j:ℚ)-r))
    (chosen : ∀ i < a, pick i < N ∧ s.index i = s.index 7 + pick i) :
    ∃ t k, k ≤ budget N r d ∧ Block.Eval (safe (3+16*(H+1))) (walk d a) s k t ∧
      Appends a s t (word N r v d a pick) := by
  induction d generalizing a pick s with
  | zero =>
    have aeq : a = 4 := by omega
    subst a
    have ent (i : ℕ) (hi : i < 4) : BivaluedDenseCellRAM.entry s i = v (pick i) := by
      simp only [BivaluedDenseCellRAM.entry,(chosen i hi).2]
      exact (inputs _ (chosen i hi).1).1
    have raw (i : ℕ) (hi : i < 4) : 16 ≤ s.index i ∧ s.index i < s.index 4 ∧
        Height H (BivaluedDenseCellRAM.entry s i) := by
      have pair := chosen i hi
      refine ⟨by rw [pair.2];omega,by rw [pair.2];omega,?_⟩
      rw [ent i hi]
      exact (inputs _ pair.1).2
    obtain ⟨t,k,hk,run,cursor,flags,indices,frame⟩ :=
      BivaluedDenseSweepRAM.execution s hs one low size raw (by omega) shifts
    refine ⟨t,k,hk,run,⟨?_,?_,?_,?_⟩⟩
    · simpa [word] using cursor
    · intro i hi
      have h : i < 2*r+1 := by simpa [word] using hi
      simpa only [word,List.getElem_ofFn,BivaluedDenseSweepRAM.flagAt,ent 0 (by decide),ent 1 (by decide),
        ent 2 (by decide),ent 3 (by decide)] using flags i h
    · intro i h
      dsimp [keep] at h
      exact indices i (by omega) (by omega)
    · simpa [word] using frame
  | succ d ih =>
    have ha : a < 4 := by omega
    apply run_axis ha _ s hs (by omega) stop
    intro j hj t gt prior ptr
    let next := Function.update pick a j
    have t6 : t.index 6 = s.index 6 := prior.indices 6 (Or.inr (by decide))
    have t7 : t.index 7 = s.index 7 := prior.indices 7 (Or.inr (by decide))
    have t8 : t.index 8 = s.index 8 := prior.indices 8 (Or.inr (by decide))
    have below (i : ℕ) (hi : i < N) : s.index 7+i < s.index 4 := by omega
    have raw (i : ℕ) (hi : i < N) : t.data (t.index 7+i) = v i ∧ Height H (v i) := by
      rw [t7,prior.data _ (by omega) (Or.inl (below i hi))]
      exact inputs i hi
    have old12 : t.data 12 = 1 := (prior.data 12 (by decide) (Or.inl (by omega))).trans one
    have old13 : t.data 13 = -(r:ℚ) := (prior.data 13 (by decide) (Or.inl (by omega))).trans low
    have extend (i : ℕ) (hi : i < a+1) : next i < N ∧ t.index i = t.index 7 + next i := by
      by_cases z : i = a
      · subst i
        simpa [next,ptr,t7] using hj
      · have h : i < a := by omega
        simpa [next,Function.update_of_ne z,t7,prior.indices i (Or.inl h)] using chosen i h
    exact ih (a+1) (by omega) next t gt (t7 ▸ base) (by rw [t8,t7];exact stop)
      (by rw [t8,prior.cursor];omega) raw old12 old13 (t6.trans size) extend

theorem execution {H r N : ℕ} (v : ℕ → ℚ) (s : Memory ℚ) (hs : safe (3+16*(H+1)) s)
    (base : 16 ≤ s.index 7) (stop : s.index 8 = s.index 7+N) (target : s.index 8 ≤ s.index 4)
    (inputs : ∀ i < N, s.data (s.index 7+i) = v i ∧ Height H (v i))
    (one : s.data 12 = 1) (low : s.data 13 = -(r:ℚ)) (size : s.index 6 = 2*r+1)
    (shifts : ∀ j ≤ 2*r+1, Height H ((j:ℚ)-r)) :
    ∃ t k, k ≤ budget N r 4 ∧ Block.Eval (safe (3+16*(H+1))) denseBlock s k t ∧
      Appends 0 s t (word N r v 4 0 (fun _ => 0)) := by
  exact walk_spec v 4 0 rfl (fun _ => 0) s hs base stop target inputs one low size shifts (by simp)

private theorem wordPrefix_eq (f : ℕ → List ℚ) (n : ℕ) :
    wordPrefix f n = (List.ofFn (fun i : Fin n => f i.val)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordPrefix,List.ofFn_succ_last,List.flatten_append]
    simpa only [Fin.val_castSucc,Fin.val_last,List.flatten_singleton] using
      congrArg (fun l => l ++ f n) ih

private theorem ofFn_product {α : Type*} (n m : ℕ) (f : Fin (n*m) → α) :
    List.ofFn f = (List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin m =>
      f (finProdFinEquiv (i,j))))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply Fin.ext
  change i.val*m+j.val = j.val+m*i.val
  ring

private theorem index_tuple {N r : ℕ} (a b c d : Fin N) (j : Fin (2*r+1)) :
    (BivaluedDenseTable.index N r).symm
      (finProdFinEquiv (a,finProdFinEquiv (b,finProdFinEquiv (c,finProdFinEquiv (d,j))))) =
        (a,b,c,d,j) := by
  exact (BivaluedDenseTable.index N r).symm_apply_apply (a,b,c,d,j)

theorem public_word (N r : ℕ) (v : ℕ → ℚ) :
    word N r v 4 0 (fun _ => 0) =
      (BivaluedDenseTable.encode r (fun i : Fin N => v i.val)).map
        (fun b => if b then (1:ℚ) else 0) := by
  simp only [word,wordPrefix_eq,BivaluedDenseTable.encode,BivaluedDenseTable.count,
    List.map_ofFn,Function.comp_apply]
  simp only [ofFn_product N (N*(N*(N*(2*r+1)))),ofFn_product N (N*(N*(2*r+1))),
    ofFn_product N (N*(2*r+1)),ofFn_product N (2*r+1)]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext b
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext c
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext d
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  erw [index_tuple a b c d j]
  simp [BivaluedDenseTable.evaluate,BivaluedDenseTable.shift,Function.update]

end FairDivision.FE.MixedManna.Interval.BivaluedDenseTraversalRAM
