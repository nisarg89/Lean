import Algorithms.SC.UniformDraw

/-! A fixed leading input bit for randomized stack machines. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

def withLeader (p : Bool) (M : RandomMachine) : RandomMachine where
  states := M.states + 1
  extra := M.extra
  start := 0
  step q a b := Fin.cases
    (some M.start.succ,(fun i => if i.val = 0 then .push p else .keep),none)
    (fun j => let s := M.step j a b
              (s.1.map Fin.succ,s.2)) q

variable (p : Bool) {M : RandomMachine}

def leaderConfig (c : Config M) : Config (withLeader p M) :=
  ⟨c.state.map Fin.succ,c.workStacks,c.revOut⟩

theorem leaderStep (c : Config M) (b : Bool) :
    advance (leaderConfig p c) b = leaderConfig p (advance c b) := by
  cases c with
  | mk q s r =>
    cases q with
    | none => rfl
    | some q =>
      simp [leaderConfig,advance,withLeader]

theorem leaderStart (M : RandomMachine) (x : Word) (b : Bool) :
    advance (execute (withLeader p M) x []) b = leaderConfig p (execute M (p::x) []) := by
  simp only [execute,List.foldl_nil,advance,withLeader,Fin.cases_zero,leaderConfig,
    Option.map_some,Option.toList_none,List.nil_append]
  congr 1
  funext i
  by_cases h : i.val = 0 <;> simp [h,StackAction.apply]

-- uses: leaderStart leaderStep
theorem leaderExecution (M : RandomMachine) (x : Word) (b : Bool) (w : Word) :
    execute (withLeader p M) x (b::w) = leaderConfig p (execute M (p::x) w) := by
  have fold (c : Config M) :
      w.foldl advance (leaderConfig p c) = leaderConfig p (w.foldl advance c) := by
    induction w generalizing c with
    | nil => rfl
    | cons a w ih => rw [List.foldl_cons,leaderStep,ih,List.foldl_cons]
  change w.foldl advance (advance (execute (withLeader p M) x []) b) = _
  rw [leaderStart,fold]
  rfl

-- uses: leaderExecution coinAverage_append coinAverage_const
theorem leaderCoin (M : RandomMachine) (x : Word) (n : ℕ) (P : Config (withLeader p M) → Prop) :
    coinMass (withLeader p M) x (n+1) P =
      coinMass M (p::x) n (fun c => P (leaderConfig p c)) := by
  classical
  let f := fun w => if P (execute (withLeader p M) x w) then (1:ℝ≥0∞) else 0
  rw [Nat.add_comm n 1]
  change coinAverage (1+n) (fun a => f (List.ofFn a)) = _
  rw [coinAverage_append]
  have he (b : Fin 1 → Bool) : coinAverage n (fun c => f (List.ofFn b ++ List.ofFn c)) =
      coinMass M (p::x) n (fun c => P (leaderConfig p c)) := by
    simp only [coinAverage,coinMass,f,List.ofFn_succ,List.ofFn_zero,List.cons_append,
      List.nil_append,leaderExecution]
  simp_rw [he,coinAverage_const]

-- uses: leaderCoin outputBy_mono
theorem leaderMass (M : RandomMachine) (x : Word) (E : Word → Prop) :
    Mass (withLeader p M) x E = Mass M (p::x) E := by
  have he (n : ℕ) : outputBy (withLeader p M) x E (n+1) = outputBy M (p::x) E n := by
    rw [outputBy,leaderCoin,outputBy]
    congr 1
    funext c
    cases h : c.state <;> simp [leaderConfig,h,Option.map]
  change (⨆ n, outputBy (withLeader p M) x E n).toReal = (⨆ n, outputBy M (p::x) E n).toReal
  apply congrArg ENNReal.toReal
  apply le_antisymm
  · refine iSup_le fun n => ?_
    exact (outputBy_mono _ _ _ (Nat.le_succ n)).trans ((he n).le.trans (le_iSup _ n))
  · exact iSup_le fun n => (he n).ge.trans (le_iSup _ (n+1))

-- uses: leaderCoin
theorem leaderTime (M : RandomMachine) (x : Word) :
    MeanTime (withLeader p M) x = 1 + MeanTime M (p::x) := by
  rw [MeanTime,tsum_eq_zero_add' ENNReal.summable,MeanTime]
  congr 1
  · simp [coinMass,execute]
  · apply tsum_congr
    intro n
    rw [leaderCoin]
    congr 1
    funext c
    cases h : c.state <;> simp [leaderConfig,h,Option.map]

-- uses: leaderExecution
theorem leaderHalt (x : Word) {T : ℝ} (h : HaltsBy M (p::x) T) :
    HaltsBy (withLeader p M) x (T + 1) := by
  obtain ⟨k,hk,hb⟩ := h
  refine ⟨k+1,by push_cast; linarith,fun b => ?_⟩
  rw [List.ofFn_succ,leaderExecution,leaderConfig]
  simp only [hb]
  rfl

end
end SantaClaus
