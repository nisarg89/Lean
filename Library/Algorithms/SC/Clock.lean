import Algorithms.SC.Search

/-! Clock a deterministic trial with a unary prefix. Delay its last bit until
the program actually halts. Return the empty word when time runs out. -/
noncomputable section
namespace SantaClaus

private abbrev TimerQ (M : Machine) := Option (Option Bool × Option (Fin M.states))
private abbrev TimerK (M : Machine) := Option (Fin (M.extra+1))

private def timer (M : Machine) : FiniteProgram (TimerQ M) (TimerK M) where
  start := none
  input := some 0
  step
    | none, top =>
      let more := top (some 0) = some true
      (some (if more then none else some (none, some M.start)), fun
        | none => if more then .push true else .keep
        | some i => if i = 0 then .pop else .keep, none)
    | some (bit, none), _ => (none, fun _ => .keep, bit)
    | some (bit, some q), top =>
      match top none with
      | none => (none, fun _ => .keep, none)
      | some _ =>
        let a := M.step q (fun i => top (some i)) ()
        (some (some (a.2.2.or bit, a.1)), fun
          | none => .pop
          | some i => a.2.1 i, none)

def clockTrial (M : Machine) := (timer M).compile

def clockAnswer (M : Machine) (x : Word) (k : ℕ) : Word :=
  let c := execute M x (List.replicate k ())
  if c.state = none then c.revOut.head?.toList else []

private def timerStore {M : Machine} (k : ℕ) (s : Fin (M.extra+1) → Word) : TimerK M → Word
  | none => List.replicate k true
  | some i => s i

private def timerInput {M : Machine} (x : Word) : Fin (M.extra+1) → Word :=
  fun i => if i.val = 0 then x else []

private def timed {M : Machine} (c : Config M) (k : ℕ) : Word :=
  let d := (List.replicate k ()).foldl advance c
  if d.state = none then d.revOut.head?.toList else []

private theorem timed_terminal {M : Machine} (c : Config M) (h : c.state = none) (k : ℕ) :
    timed c k = c.revOut.head?.toList := by
  induction k with
  | zero => simp [timed,h]
  | succ k ih =>
    unfold timed at *
    rw [List.replicate_succ,List.foldl_cons,advance_of_halted h]
    exact ih

private theorem timerSim {M : Machine} (c : Config M) (k : ℕ) :
    (timer M).Done (some (some (c.revOut.head?, c.state))) (timerStore k c.workStacks)
      [] (timed c k) (k+1) := by
  induction k generalizing c with
  | zero =>
    rcases c with ⟨_|q,s,r⟩
    · apply FiniteProgram.Done.step
      apply FiniteProgram.Done.halt
      cases he : r.head? <;> simp [timed,FiniteProgram.transition,timer,he]
    · apply FiniteProgram.Done.step
      exact .halt rfl
  | succ k ih =>
    rcases c with ⟨_|q,s,r⟩
    · rw [timed_terminal _ rfl]
      apply FiniteProgram.Done.step
      apply FiniteProgram.Done.halt
      cases he : r.head? <;> simp [FiniteProgram.transition,timer]
    · apply FiniteProgram.Done.step
      have hx := ih (advance (M := M) ⟨some q,s,r⟩ ())
      have he (b : Option Bool) : (b.toList ++ r).head? = b.or r.head? := by
        cases b <;> rfl
      simp only [FiniteProgram.transition,timer,timerStore,List.replicate_succ,List.head?_cons]
      change (timer M).Done _ _ _ (timed ⟨some q,s,r⟩ (k+1)) _
      rw [show timed (M := M) ⟨some q,s,r⟩ (k+1) =
          timed (advance (M := M) ⟨some q,s,r⟩ ()) k from by
        unfold timed; rw [List.replicate_succ,List.foldl_cons]]
      simp only [advance, he] at hx
      convert hx using 1 <;> try rfl
      funext i
      cases i <;> rfl

private theorem timerLoad {M : Machine} (x y : Word) (j k t : ℕ)
    (h : (timer M).Done (some (some (none,some M.start)))
      (timerStore (j+k) (timerInput x)) [] y t) :
    (timer M).Done (some none)
      (timerStore j (timerInput (searchInput x k))) [] y (t+1+k) := by
  induction k generalizing j with
  | zero =>
    apply FiniteProgram.Done.step
    simp only [FiniteProgram.transition, timer, timerStore, timerInput, searchInput, Fin.val_zero, ite_true,
      List.replicate_zero, List.nil_append, List.head?_cons]
    convert h using 1 <;> try rfl
    funext i
    rcases i with _|i
    · rfl
    · by_cases hi : i = 0 <;> simp [timerStore, timerInput, hi, StackAction.apply]
  | succ k ih =>
    apply FiniteProgram.Done.step
    have hh := ih (j+1) (by rwa [show j+1+k = j+(k+1) by omega])
    simp only [FiniteProgram.transition,timer,timerStore,timerInput,searchInput, Fin.val_zero,
      List.replicate_succ,List.cons_append,List.head?_cons,ite_true]
    convert hh using 1 <;> try rfl
    funext i
    rcases i with _|i
    · simp [timerStore, StackAction.apply, List.replicate_succ]
    · by_cases hi : i = 0 <;> simp [timerStore, timerInput, hi, searchInput, StackAction.apply]

theorem clockTrial_runs (M : Machine) (x : Word) (k : ℕ) :
    Runs (clockTrial M) (searchInput x k) (clockAnswer M x k) (2*(k : ℝ)+2) := by
  have hs := timerSim (M := M) ⟨some M.start, timerInput x, []⟩ k
  have h := timerLoad (M := M) x (clockAnswer M x k) 0 k (k+1) (by
    rw [Nat.zero_add]
    exact hs)
  have hinit : (fun i => if i = (timer M).input then searchInput x k else []) =
      timerStore (M := M) 0 (timerInput (searchInput x k)) := by
    funext i
    rcases i with _|i
    · rfl
    · simp [timer,timerStore,timerInput]
  apply Runs.mono (t := ((k+1+1+k : ℕ) : ℝ))
  · apply (timer M).runs
    rw [hinit]
    exact h
  · push_cast
    linarith

theorem clockAnswer_of_halt {M : Machine} {x y : Word} {k : ℕ}
    (h : Runs M x y k) : clockAnswer M x k = y.reverse.head?.toList := by
  obtain ⟨i,hi,hh,hy⟩ := h
  have hl : i ≤ k := by exact_mod_cast hi
  have he := execute_append_of_halted hh (List.replicate (k-i) ())
  rw [← List.replicate_add, Nat.add_sub_of_le hl] at he
  unfold clockAnswer
  rw [he]
  simp only [hh, ite_true, ← hy, List.reverse_reverse]

theorem clockAnswer_sound {M : Machine} {x : Word} {k : ℕ} {b : Bool}
    (hall : ∀ y T, Runs M x y T → y = [] ∨ y = [b]) :
    clockAnswer M x k = [] ∨ clockAnswer M x k = [b] := by
  let c := execute M x (List.replicate k ())
  by_cases h : c.state = none
  · have hr : Runs M x c.revOut.reverse k := ⟨k, le_rfl, h, rfl⟩
    rw [clockAnswer_of_halt hr]
    rcases hall _ _ hr with e|e
    · left; rw [e]; rfl
    · right; rw [e]; rfl
  · exact Or.inl (ite_eq_right h)

end SantaClaus
