import Algorithms.SC.Frame

/-! Deterministic evaluation of a randomized stack program on an explicit finite tape. -/
namespace SantaClaus
noncomputable section
open Complexity

def tapeResult (M : RandomMachine) (x coins : Word) : Word :=
  let c := execute M x coins
  if c.state = none then true :: c.revOut.reverse else []

variable {M : RandomMachine}

def tapeConfig (c : Config M) (coins : Word) : Word :=
  pack [List.replicate (c.state.elim 0 fun q => q.val + 1) true,coins,c.revOut,tab c.workStacks]

theorem fixedTable_fp {n : ℕ} {f : Word → Fin n → Word}
    (hf : ∀ i, (fun z => f z i) ∈ FP) : (fun z => tab (f z)) ∈ FP := by
  induction n with
  | zero => simpa [tab,pack] using constFn_mem_FP ([] : Word)
  | succ n ih =>
    have ht := ih (f := fun z i => f z i.succ) (fun i => hf i.succ)
    refine mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp (hf 0)) ht) fun z => ?_
    simp only [tab,pack,List.ofFn_succ,List.flatMap_cons]

theorem fixedTable_growth {n : ℕ} {f g : Fin n → Word}
    (h : ∀ i, (f i).length ≤ (g i).length + 1) : (tab f).length ≤ (tab g).length + 2*n := by
  induction n with
  | zero => simp [tab,pack]
  | succ n ih =>
    have ht := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    have h0 := h 0
    simp only [tab,pack,List.ofFn_succ,List.flatMap_cons,frame,List.length_append,
      List.length_cons,List.length_replicate] at ht ⊢
    omega

theorem stackObservation_fp {f : Word → Word} (hf : f ∈ FP) (b : Option Bool) :
    FPPred fun z => (f z).head? = b := by
  have he := FPPred.eq (UnaryFn.length hf) (UnaryFn.const 0)
  have hb := FPPred.getBit hf (UnaryFn.const 0)
  cases b with
  | none =>
    refine he.of_iff fun z => ?_
    cases f z <;> simp
  | some b =>
    cases b
    · refine (he.not.and hb.not).of_iff fun z => ?_
      cases f z with
      | nil => simp
      | cons v l => cases v <;> simp
    · refine hb.of_iff fun z => ?_
      cases f z with
      | nil => simp
      | cons v l => cases v <;> simp

theorem stackAction_fp {f : Word → Word} (hf : f ∈ FP) (a : StackAction) :
    (fun z => a.apply (f z)) ∈ FP := by
  cases a with
  | keep => exact hf
  | pop =>
    refine mem_FP_of_eq (drop_mem_FP hf (UnaryFn.const 1)) fun z => ?_
    simp [StackAction.apply]
  | push b => exact Cobham.appendFn_mem_FP (constFn_mem_FP [b]) hf

theorem finiteTest_fp {α : Type} [Fintype α] {P : α → Word → Prop}
    (h : ∀ a, FPPred (P a)) : FPPred fun z => ∀ a, P a z := by
  classical
  have aux (s : Finset α) : FPPred fun z => ∀ a ∈ s, P a z := by
    induction s using Finset.induction_on with
    | empty => simpa using FPPred.const True
    | insert i s _ ih => simpa only [Finset.forall_mem_insert] using (h i).and ih
  simpa using aux Finset.univ

theorem finiteDispatch_fp {α : Type} [Fintype α] {P : α → Word → Prop} {f : α → Word → Word}
    (hp : ∀ a, FPPred (P a)) (hf : ∀ a, f a ∈ FP) :
    ∃ g : Word → Word, g ∈ FP ∧ ∀ z a, P a z → (∀ i, P i z → i = a) → g z = f a z := by
  classical
  have aux (s : Finset α) : ∃ g : Word → Word, g ∈ FP ∧ ∀ z a, a ∈ s →
      P a z → (∀ i, P i z → i = a) → g z = f a z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,constFn_mem_FP [],by simp⟩
    | insert i s _ ih =>
      obtain ⟨g,hg,hh⟩ := ih
      refine ⟨_,(hp i).ite_mem_FP (hf i) hg,?_⟩
      intro z a ha he hu
      split
      · rename_i h
        rw [hu i h]
      · rename_i h
        exact hh z a ((Finset.mem_insert.mp ha).resolve_left (fun h' => h (h' ▸ he))) he hu
  simpa using aux Finset.univ

theorem packFour_fp {a b c d : Word → Word} (ha : a ∈ FP) (hb : b ∈ FP) (hc : c ∈ FP)
    (hd : d ∈ FP) : (fun z => pack [a z,b z,c z,d z]) ∈ FP := by
  exact Cobham.appendFn_mem_FP (frame_fp ha) (Cobham.appendFn_mem_FP (frame_fp hb)
    (Cobham.appendFn_mem_FP (frame_fp hc)
      (Cobham.appendFn_mem_FP (frame_fp hd) (constFn_mem_FP []))))

abbrev TapeView (M : RandomMachine) :=
  Option (Fin M.states) × (Fin (M.extra+1) → Option Bool) × Bool

def tapeView (c : Config M) (b : Bool) : TapeView M :=
  (c.state,(fun i => (c.workStacks i).head?),b)

def tapeMatch (s : TapeView M) (w : Word) : Prop :=
  (fieldAt w 0).length = s.1.elim 0 (fun q => q.val+1) ∧
  (fieldAt w 1).head? = some s.2.2 ∧
  ∀ i : Fin (M.extra+1), (fieldAt (fieldAt w 3) i.val).head? = s.2.1 i

def tapeAction (M : RandomMachine) (s : TapeView M) :
    Option (Fin M.states) × (Fin (M.extra+1) → StackAction) × Option Bool :=
  match s.1 with
  | none => (none,fun _ => .keep,none)
  | some q => M.step q s.2.1 s.2.2

def tapeBranch (M : RandomMachine) (s : TapeView M) (w : Word) :=
  let a := tapeAction M s
  pack [List.replicate (a.1.elim 0 (fun q => q.val+1)) true,
    (fieldAt w 1).tail,a.2.2.toList ++ fieldAt w 2,
    tab fun i => (a.2.1 i).apply (fieldAt (fieldAt w 3) i.val)]

-- uses: finiteTest_fp stackObservation_fp
theorem tapeMatch_fp (s : TapeView M) : FPPred (tapeMatch s) := by
  have hf (i : ℕ) : (fun z => fieldAt z i) ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const i)
  exact (FPPred.eq (UnaryFn.length (hf 0)) (UnaryFn.const _)).and
    ((stackObservation_fp (hf 1) _).and (finiteTest_fp fun i : Fin (M.extra+1) =>
      stackObservation_fp (fieldAt_fp (hf 3) (UnaryFn.const i.val)) (s.2.1 i)))

-- uses: fieldAt_pack fieldAt_tab
theorem tapeMatch_exact (s : TapeView M) (c : Config M) (b : Bool) (v : Word) :
    tapeMatch s (tapeConfig c (b::v)) ↔ s = tapeView c b := by
  rcases s with ⟨q,u,r⟩
  have ho (q t : Option (Fin M.states)) :
      t.elim 0 (fun q => q.val+1) = q.elim 0 (fun q => q.val+1) ↔ q = t := by
    cases q <;> cases t <;> simp [Fin.ext_iff,eq_comm]
  simp (disch := simp) only [tapeMatch,tapeConfig,fieldAt_pack,List.getElem_cons_succ,
    List.getElem_cons_zero,List.length_replicate,fieldAt_tab,ho,List.head?_cons,
    Option.some.injEq,tapeView,Prod.mk.injEq]
  simp only [funext_iff,eq_comm]
  tauto

-- uses: stackAction_fp fixedTable_fp packFour_fp
theorem tapeBranch_fp (M : RandomMachine) (s : TapeView M) : tapeBranch M s ∈ FP := by
  let a := tapeAction M s
  have hf (i : ℕ) : (fun z => fieldAt z i) ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const i)
  have hw := fixedTable_fp (f:=fun w i => (a.2.1 i).apply (fieldAt (fieldAt w 3) i.val))
    (fun i => stackAction_fp (fieldAt_fp (hf 3) (UnaryFn.const i.val)) _)
  exact packFour_fp (constFn_mem_FP _) (stackAction_fp (hf 1) .pop)
    (Cobham.appendFn_mem_FP (constFn_mem_FP a.2.2.toList) (hf 2)) hw

-- uses: fieldAt_pack fieldAt_tab
theorem tapeBranch_exact (c : Config M) (b : Bool) (v : Word) :
    tapeBranch M (tapeView c b) (tapeConfig c (b::v)) = tapeConfig (advance c b) v := by
  simp (disch := simp) only [tapeBranch,tapeConfig,fieldAt_pack,List.getElem_cons_succ,
    List.getElem_cons_zero,fieldAt_tab,List.tail_cons,tapeAction,tapeView,advance]
  cases hc : c.state <;> simp [StackAction.apply,hc]

-- uses: fixedTable_growth advance_length
theorem tapeConfig_step (c : Config M) (b : Bool) (v : Word) :
    (tapeConfig (advance c b) v).length ≤
      (tapeConfig c (b::v)).length + (2*M.states + 4*(M.extra+1) + 2) := by
  have hs : (advance c b).state.elim 0 (fun q => q.val+1) ≤ M.states := by
    cases (advance c b).state with
    | none => exact Nat.zero_le _
    | some q => exact q.isLt
  have ht : (tab (advance c b).workStacks).length ≤ (tab c.workStacks).length + 2*(M.extra+1) := by
    apply fixedTable_growth
    intro i
    unfold advance
    split
    · exact Nat.le_succ _
    · simp only
      generalize (M.step _ _ b).2.1 i = a
      cases a <;> simp [StackAction.apply]
      omega
  have hr := advance_length c b
  simp only [tapeConfig,pack,List.flatMap_cons,List.flatMap_nil,frame,
    List.length_replicate,List.length_cons,List.length_nil,List.length_append]
  omega

-- uses: fixedTable_fp packFour_fp
theorem tapeConfig_init (M : RandomMachine) {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun z => tapeConfig (execute M (f z) []) (g z)) ∈ FP := by
  let st := fun z (i : Fin (M.extra+1)) => if i.val = 0 then f z else []
  have hs (i : Fin (M.extra+1)) : (fun z => st z i) ∈ FP := by
    by_cases hi : i.val = 0
    · simpa only [st,hi,↓reduceIte] using hf
    · simpa only [st,hi,↓reduceIte] using constFn_mem_FP ([] : Word)
  exact packFour_fp (constFn_mem_FP _) hg (constFn_mem_FP []) (fixedTable_fp (f:=st) hs)

theorem tapeConfig_finish (M : RandomMachine) :
    ∃ f : Word → Word, f ∈ FP ∧ ∀ x b,
      f (tapeConfig (execute M x b) []) = tapeResult M x b := by
  have hf (i : ℕ) : (fun z => fieldAt z i) ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const i)
  have he := FPPred.eq (UnaryFn.length (hf 0)) (UnaryFn.const 0)
  have hy := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (mem_FP_comp (hf 2) reverse_mem_FP)
  refine ⟨_,he.ite_mem_FP hy (constFn_mem_FP []),fun x b => ?_⟩
  simp (disch := simp) only [tapeConfig,fieldAt_pack,List.getElem_cons_succ,List.getElem_cons_zero,
    List.length_replicate,tapeResult,Function.comp_apply]
  cases (execute M x b).state <;> simp

-- uses: finiteDispatch_fp tapeMatch_fp tapeMatch_exact tapeBranch_fp tapeBranch_exact
theorem tapeTick (M : RandomMachine) :
    ∃ tick : Word → Word, tick ∈ FP ∧ ∀ (c : Config M) (b : Bool) (v : Word),
      tick (tapeConfig c (b::v)) = tapeConfig (advance c b) v := by
  obtain ⟨tick,ht,he⟩ := finiteDispatch_fp (tapeMatch_fp (M:=M)) (tapeBranch_fp M)
  refine ⟨tick,ht,fun c b v => ?_⟩
  exact (he _ (tapeView c b) ((tapeMatch_exact _ c b v).mpr rfl)
    (fun i => (tapeMatch_exact i c b v).mp)).trans (tapeBranch_exact c b v)

theorem tick_fold {tick : Word → Word}
    (h : ∀ (c : Config M) (b : Bool) (v : Word),
      tick (tapeConfig c (b::v)) = tapeConfig (advance c b) v)
    (c : Config M) (u v : Word) :
    tick^[u.length] (tapeConfig c (u++v)) = tapeConfig (u.foldl advance c) v := by
  induction u generalizing c with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.cons_append,h,ih,List.foldl_cons]

-- uses: tapeConfig_step tapeConfig_init tapeConfig_finish tapeTick tick_fold
theorem tapeResult_fp (M : RandomMachine) {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun z => tapeResult M (f z) (g z)) ∈ FP := by
  obtain ⟨tick,ht,he⟩ := tapeTick M
  obtain ⟨finish,hf',hout⟩ := tapeConfig_finish M
  let init := fun z => tapeConfig (execute M (f z) []) (g z)
  have hi (z : Word) (k : ℕ) (hk : k ≤ (g z).length) :
      tick^[k] (init z) =
        tapeConfig (execute M (f z) ((g z).take k)) ((g z).drop k) := by
    have hh := tick_fold he (execute M (f z) []) ((g z).take k) ((g z).drop k)
    rw [List.take_append_drop,List.length_take,min_eq_left hk] at hh
    exact hh
  have hh := iterate_mem_FP_of_step_le ht (tapeConfig_init M hf hg) hg
    (2*M.states + 4*(M.extra+1) + 2) (by
      intro z k hk
      change (tick^[k+1] (init z)).length ≤ (tick^[k] (init z)).length + _
      rw [Function.iterate_succ_apply',hi z k hk.le]
      cases h : (g z).drop k with
      | nil =>
        have hz := congrArg List.length h
        rw [List.length_drop,List.length_nil] at hz
        omega
      | cons b v =>
        rw [he]
        exact tapeConfig_step _ _ _)
  refine mem_FP_of_eq (mem_FP_comp hh hf') fun z => ?_
  change finish (tick^[(g z).length] (init z)) = _
  rw [hi _ _ le_rfl,List.take_length,List.drop_length,hout]

end
end SantaClaus
