import Algorithms.SC.TrialAmplification

/-! The repeated verifier test as one deterministic polynomial-time computation. -/
namespace SantaClaus
noncomputable section
open Complexity

def tapeSlice (k : ℕ) (w : Word) (i : ℕ) := (w.drop (i*k)).take k

theorem repeatTape_flags (k r : ℕ) (f : Word → Option Bool) (w : Word) :
    (repeatTape k f r w = some true ↔ ∃ i < r, f (tapeSlice k w i) = some true) ∧
    (repeatTape k f r w = some false ↔ ∀ i < r, f (tapeSlice k w i) = some false) := by
  have ht (a b : Option Bool) :
      combineVote a b = some true ↔ a = some true ∨ b = some true := by
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> decide
  have hf (a b : Option Bool) :
      combineVote a b = some false ↔ a = some false ∧ b = some false := by
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> decide
  induction r generalizing w with
  | zero => simp [repeatTape]
  | succ r ih =>
    have h0 : tapeSlice k w 0 = w.take k := by simp [tapeSlice]
    have hs (i : ℕ) : tapeSlice k w (i+1) = tapeSlice k (w.drop k) i := by
      rw [tapeSlice,tapeSlice,List.drop_drop,Nat.succ_mul,Nat.add_comm]
    rw [repeatTape,ht,hf,(ih _).1,(ih _).2]
    constructor
    · constructor
      · rintro (h|⟨i,hi,h⟩)
        · exact ⟨0,Nat.zero_lt_succ _,by rw [h0,h]⟩
        · exact ⟨i+1,by omega,by rw [hs,h]⟩
      · rintro ⟨(_|i),hi,h⟩
        · exact .inl (by rwa [h0] at h)
        · exact .inr ⟨i,by omega,by rwa [hs] at h⟩
    · constructor
      · rintro ⟨h,hh⟩ (_|i) hi
        · rw [h0,h]
        · rw [hs,hh i (by omega)]
      · intro h
        exact ⟨by rw [← h0,h 0 (by omega)], fun i hi => by rw [← hs,h (i+1) (by omega)]⟩

-- uses: tapeResult_fp stackAction_fp frame_fp
theorem vote_fp (M : RandomMachine) {check : Word → Bool} (hc : (fun w => [check w]) ∈ FP)
    {x y t : Word → Word} (hx : x ∈ FP) (hy : y ∈ FP) (ht : t ∈ FP) :
    (fun z => (vote M (x z) (fun w => check (frame (y z) ++ w)) (t z)).toList) ∈ FP := by
  have hu := tapeResult_fp M hx ht
  have hp := FPPred.eq (UnaryFn.length hu) (UnaryFn.const 0)
  have hr := Cobham.appendFn_mem_FP (frame_fp hy) (stackAction_fp hu .pop)
  have hd := hp.ite_mem_FP (constFn_mem_FP []) (mem_FP_comp hr hc)
  refine mem_FP_of_eq hd fun z => ?_
  by_cases h : (execute M (x z) (t z)).state = none <;>
    simp [tapeResult,vote,h,StackAction.apply]

-- uses: repeatTape_flags vote_fp stackObservation_fp
theorem repeatVote_fp (M : RandomMachine) {check : Word → Bool} (hc : (fun w => [check w]) ∈ FP)
    {k r : Word → ℕ} {x y t : Word → Word} (hk : UnaryFn k) (hr : UnaryFn r)
    (hx : x ∈ FP) (hy : y ∈ FP) (ht : t ∈ FP) :
    (fun z => (repeatTape (k z) (vote M (x z) (fun w => check (frame (y z) ++ w))) (r z)
      (t z)).toList) ∈ FP := by
  let f := fun z => vote M (x z) (fun w => check (frame (y z) ++ w))
  let v := fun z => repeatTape (k z) (f z) (r z) (t z)
  let slot := fun w => tapeSlice (k (pairFst w)) (t (pairFst w)) (pairSnd w).length
  have hs : slot ∈ FP :=
    take_mem_FP (drop_mem_FP (mem_FP_comp pairFst_mem_FP ht) (UnaryFn.index.mul hk.lift)) hk.lift
  have test (b : Bool) : FPPred fun w => f (pairFst w) (slot w) = some b := by
    have h := vote_fp M hc (mem_FP_comp pairFst_mem_FP hx) (mem_FP_comp pairFst_mem_FP hy) hs
    refine (stackObservation_fp h (some b)).of_iff fun w => ?_
    simp [f]
  have ht' : FPPred fun z => v z = some true := by
    refine (FPPred.exists_lt hr (test true)).of_iff fun z => ?_
    simp only [v,(repeatTape_flags ..).1,slot,pairFst_pair,pairSnd_pair,List.length_replicate]
  have hf' : FPPred fun z => v z = some false := by
    refine (FPPred.forall_lt hr (test false)).of_iff fun z => ?_
    simp only [v,(repeatTape_flags ..).2,slot,pairFst_pair,pairSnd_pair,List.length_replicate]
  refine mem_FP_of_eq (ht'.ite_mem_FP (constFn_mem_FP [true]) (hf'.ite_mem_FP
    (constFn_mem_FP [false]) (constFn_mem_FP []))) fun z => ?_
  change (if v z = some true then [true] else if v z = some false then [false] else []) = (v z).toList
  rcases v z with _|(_|_) <;> decide

def ignoreCoins (B : Machine) : RandomMachine where
  states := B.states
  extra := B.extra
  start := B.start
  step q a _ := B.step q a ()

def constructorResult (B : Machine) (x : Word) (n : ℕ) :=
  tapeResult (ignoreCoins B) x (List.replicate n false)

-- uses: tapeResult_fp
theorem constructorResult_fp (B : Machine) {x : Word → Word} {k : Word → ℕ}
    (hx : x ∈ FP) (hk : UnaryFn k) :
    (fun z => constructorResult B (x z) (k z)) ∈ FP := by
  exact tapeResult_fp (ignoreCoins B) hx (hk.replicate_mem_FP false)

-- uses: execute_append
theorem constructorResult_eq (B : Machine) (x : Word) (n : ℕ) :
    constructorResult B x n =
      let c := execute B x (List.replicate n ())
      if c.state = none then true :: c.revOut.reverse else [] := by
  let lift := fun c : Config B => (⟨c.state,c.workStacks,c.revOut⟩ : Config (ignoreCoins B))
  have hs (c : Config B) : advance (lift c) false = lift (advance c ()) := by
    cases c with
    | mk q s r => cases q <;> rfl
  have he : execute (ignoreCoins B) x (List.replicate n false) =
      lift (execute B x (List.replicate n ())) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ',List.replicate_succ',execute_append,execute_append,
        List.foldl_cons,List.foldl_nil,List.foldl_cons,List.foldl_nil,ih,hs]
  rw [constructorResult,tapeResult,he]
  rfl

-- uses: constructorResult_eq execute_append_of_halted
theorem constructorComplete {B : Machine} {x y : Word} {T : ℝ} {n : ℕ}
    (h : Runs B x y T) (hn : T ≤ n) : constructorResult B x n = true::y := by
  obtain ⟨k,hk,hh,ho⟩ := h
  have hl : k ≤ n := by exact_mod_cast hk.trans hn
  have he : execute B x (List.replicate n ()) = execute B x (List.replicate k ()) := by
    conv_lhs => rw [← Nat.add_sub_of_le hl,List.replicate_add]
    exact execute_append_of_halted hh _
  simp only [constructorResult_eq,he,hh,ite_true,ho]

-- uses: constructorResult_eq
theorem constructorSound (B : Machine) (x : Word) (n : ℕ) :
    constructorResult B x n = [] ∨
      ∃ y, constructorResult B x n = true :: y ∧ Runs B x y n := by
  simp only [constructorResult_eq]
  split
  · rename_i h
    exact .inr ⟨_,rfl,n,le_rfl,h,rfl⟩
  · exact .inl rfl

end
end SantaClaus
