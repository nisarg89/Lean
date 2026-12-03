import EF1FPO.StronglyPolynomial.DecisionDialogue

/-! Join an outer deterministic search with an inner decision dialogue for
each requested stage. Silent transitions and boundary work may be charged
separately from the comparisons. -/

set_option autoImplicit false
namespace EF1FPO.V5StrictRecorder.Dialogue.Nested

inductive Action (Outer Inner Result Reply : Type) where
  | done (value : Result)
  | advance (state : Outer)
  | call (entry : Inner) (next : Reply → Outer)

inductive State (Outer Inner Reply : Type) where
  | outer (state : Outer)
  | inner (state : Inner) (next : Reply → Outer)

def step {Outer Inner Result Reply : Type}
    (outer : Outer → Action Outer Inner Result Reply) (inner : Inner → Step Inner Reply) :
    State Outer Inner Reply → Step (State Outer Inner Reply) Result
  | .outer s => match outer s with
    | .done x => .done x
    | .advance s' => .advance (.outer s')
    | .call t next => .advance (.inner t next)
  | .inner t next => match inner t with
    | .done a => .advance (.outer (next a))
    | .advance t' => .advance (.inner t' next)
    | .ask r thenRun => .ask r (fun b => .inner (thenRun b) next)

theorem add_fuel {StateTy Result : Type} (flow : StateTy → Step StateTy Result) (test : ℚ → Bool)
    (f g : ℕ) (s : StateTy) (a : Result) (done : (run flow test f s).result = some a) :
    run flow test (f+g) s = run flow test f s := by
  induction f generalizing s with
  | zero => simp [run] at done
  | succ f ih =>
    rw [Nat.succ_add]
    cases h : flow s with
    | done r => simp only [run,h]
    | advance t =>
      rw [run,h,run,h]
      exact ih t (by simpa only [run,h] using done)
    | ask r next =>
      rw [run,h,run,h]
      dsimp only
      rw [ih (next (test r)) (by simpa only [run,h] using done)]

theorem resume {Outer Inner Result Reply : Type}
    (outer : Outer → Action Outer Inner Result Reply) (inner : Inner → Step Inner Reply)
    (test : ℚ → Bool) (t : Inner) (next : Reply → Outer) (a : Reply) (b : Result)
    (f g : ℕ) (ht : (run inner test f t).result = some a)
    (hs : (run (step outer inner) test g (.outer (next a))).result = some b) :
    let out := run (step outer inner) test (f+g) (.inner t next)
    out.answers = (run inner test f t).answers ++ (run (step outer inner) test g (.outer (next a))).answers ∧
      out.result = some b := by
  induction f generalizing t with
  | zero => simp [run] at ht
  | succ f ih =>
    dsimp only
    cases h : inner t with
    | done r =>
      have eq : r = a := by simpa only [run,h,Option.some.injEq] using ht
      subst r
      have nextStep : step outer inner (.inner t next) = .advance (.outer (next a)) := by simp [step,h]
      have long : run (step outer inner) test ((f+g)+1) (.inner t next) =
          run (step outer inner) test (f+g) (.outer (next a)) := by rw [run,nextStep]
      rw [Nat.succ_add,long,Nat.add_comm f g,add_fuel (step outer inner) test g f _ b hs]
      exact ⟨by simp only [run,h,List.nil_append],hs⟩
    | advance t' =>
      have nextStep : step outer inner (.inner t next) = .advance (.inner t' next) := by simp [step,h]
      rw [Nat.succ_add,run,nextStep]
      simp only [run,h]
      exact ih t' (by simpa only [run,h] using ht)
    | ask r go =>
      have nextStep : step outer inner (.inner t next) = .ask r (fun k => .inner (go k) next) := by simp [step,h]
      have out := ih (go (test r)) (by simpa only [run,h] using ht)
      dsimp only at out
      rw [Nat.succ_add,run,nextStep]
      simp only [run,h,List.cons_append,List.cons.injEq,true_and]
      exact out

end EF1FPO.V5StrictRecorder.Dialogue.Nested
