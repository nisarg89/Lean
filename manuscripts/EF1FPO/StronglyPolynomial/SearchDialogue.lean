import EF1FPO.StronglyPolynomial.ControllerDialogue
import EF1FPO.StronglyPolynomial.NestedDialogue
import EF1FPO.StronglyPolynomial.SignSearch

/-! Each center runs the same contraction controller. Its returned word, with
the current center, determines the native cut or accepted readout. -/

set_option autoImplicit false
namespace EF1FPO.V5StrictRecorder.Dialogue.Search

open OAI.Optimization.LinearProgramming OracleSpec BitRAM
open V5SignSearch (State advance)
open Controller (Batches)

structure Center (p : BitProgram) (D : ℕ) (R : Type) where
  batches : Batches
  start : p.Config
  finish : p.Config → Sum R (Fin D → ℤ)

abbrev Next (D : ℕ) (R : Type) := Sum (ℕ × State D) R

def outer {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R) :
    Next D R → Nested.Action (Next D R) (Batches × Controller.Control p) R p.Config
  | .inr v => .done v
  | .inl (k,s) =>
    let c := center k s
    .call (c.batches,.machine c.start) fun last =>
      match c.finish last with
      | .inl v => .inr v
      | .inr cut => .inl (k+1,advance k s (.inr cut : Sum R _))

def inner (p : BitProgram) : (Batches × Controller.Control p) → Step (Batches × Controller.Control p) p.Config
  | (B,s) => match Controller.step p B s with
    | .done a => .done a
    | .advance t => .advance (B,t)
    | .ask root go => .ask root (fun b => (B,go b))

abbrev control {D : ℕ} {R : Type} (p : BitProgram) :=
  Nested.State (Next D R) (Batches × Controller.Control p) p.Config

def flow {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R) :
    control (D := D) (R := R) p → Step (control (D:=D) (R:=R) p) R :=
  Nested.step (outer p center) (inner p)

theorem inner_run (p : BitProgram) (B : Batches) (s : Controller.Control p) (test : ℚ → Bool) (fuel : ℕ) :
    run (inner p) test fuel (B,s) = run (Controller.step p B) test fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih => cases h : Controller.step p B s <;> simp only [run,inner,h,ih]

/-- One verified query and the exact transcript appended by this query. -/
structure Visit {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R)
    (test : ℚ → Bool) (k : ℕ) (s : State D) (elapsed : ℕ) (out : p.Config)
    (events : Transcript) : Prop where
  actual : p.Run ((center k s).batches.oracle test) (center k s).start elapsed out
  stop : out.pc = none
  transcript : out.transcript = events.reverse ++ (center k s).start.transcript

def observations {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R)
    (test : ℚ → Bool) (k : ℕ) (s : State D) (events : Transcript) : List (ℚ × Bool) :=
  events.flatMap (fun row => (center k s).batches.observations test row.1)

inductive Run {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R)
    (test : ℚ → Bool) (B : ℕ) (v : R) :
    ℕ → State D → ℕ → List (ℚ × Bool) → Prop
  | hit {k s elapsed out events} (now : Visit p center test k s elapsed out events)
      (within : elapsed ≤ B) (hit : (center k s).finish out = .inl v) :
      Run p center test B v k s 1 (observations p center test k s events)
  | cut {k s elapsed out events cut rest hist} (now : Visit p center test k s elapsed out events)
      (within : elapsed ≤ B) (miss : (center k s).finish out = .inr cut)
      (tail : Run p center test B v (k+1) (advance k s (.inr cut : Sum R _)) rest hist) :
      Run p center test B v k s (rest+1) (observations p center test k s events ++ hist)

theorem follows {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R)
    (test : ℚ → Bool) (B cap : ℕ) (v : R)
    (limited : ∀ k s w, ((center k s).batches.roots w).length ≤ cap)
    (k : ℕ) (s : State D) (calls : ℕ) (hist : List (ℚ × Bool))
    (actual : Run p center test B v k s calls hist) :
    ∃ fuel ≤ ((cap+2)*B+2)*calls+1,
      (run (flow p center) test fuel (.outer (.inl (k,s)))).answers = hist ∧
      (run (flow p center) test fuel (.outer (.inl (k,s)))).result = some v := by
  have finish {j t elapsed out events} (now : Visit p center test j t elapsed out events) :
      ∃ fuel ≤ (cap+2)*elapsed+1,
        (run (inner p) test fuel ((center j t).batches,.machine (center j t).start)).answers =
          observations p center test j t events ∧
        (run (inner p) test fuel ((center j t).batches,.machine (center j t).start)).result = some out := by
    obtain ⟨fuel,clock,ex,eq,found,outcome⟩ := Controller.follows p (center j t).batches test _ _ elapsed cap
      now.actual now.stop (limited j t)
    have he : ex = events := List.reverse_injective (List.append_left_injective _
      (eq.symm.trans now.transcript))
    subst ex
    exact ⟨fuel,clock,by simpa only [inner_run,observations] using found,by simpa only [inner_run] using outcome⟩
  have launch {j t} :
      flow p center (.outer (.inl (j,t))) = .advance (.inner
        ((center j t).batches,.machine (center j t).start)
        (fun last => match (center j t).finish last with
          | .inl a => .inr a
          | .inr cut => .inl (j+1,advance j t (.inr cut : Sum R _)))) := rfl
  induction actual with
  | @hit j t elapsed last events now within success =>
    obtain ⟨f,clock,hist,out⟩ := finish now
    have part : (cap+2)*elapsed ≤ (cap+2)*B := Nat.mul_le_mul_left _ within
    let nex : p.Config → Next D R := fun last => match (center j t).finish last with
      | .inl value => .inr value
      | .inr cut => .inl (j+1,advance j t (.inr cut : Sum R _))
    have next : nex last = .inr v := by simp only [nex,success]
    have h : (run (flow p center) test 1 (.outer (nex last))).result = some v := by
      rw [next]; rfl
    obtain ⟨answers,result⟩ := Nested.resume (outer p center) (inner p) test _ nex last v f 1 out h
    refine ⟨(f+1)+1,by simp only [Nat.mul_one]; omega,?_,?_⟩
    · rw [run,launch]
      change (run (flow p center) test (f+1) (.inner _ nex)).answers = _
      rw [flow,answers,hist,next]
      simp [run,Nested.step,outer]
    · rw [run,launch]
      exact result
  | @cut j t elapsed last events cut rest xs now within miss tail ih =>
    obtain ⟨f,clock,hist,out⟩ := finish now
    obtain ⟨g,time,hs,result⟩ := ih
    have part : (cap+2)*elapsed ≤ (cap+2)*B := Nat.mul_le_mul_left _ within
    let nex : p.Config → Next D R := fun last => match (center j t).finish last with
      | .inl value => .inr value
      | .inr cut => .inl (j+1,advance j t (.inr cut : Sum R _))
    have next : nex last = .inl (j+1,advance j t (.inr cut : Sum R _)) := by simp only [nex,miss]
    have h : (run (flow p center) test g (.outer (nex last))).result = some v := by rwa [next]
    obtain ⟨answers,verdict⟩ := Nested.resume (outer p center) (inner p) test _ nex last v f g out h
    refine ⟨(f+g)+1,by rw [Nat.mul_succ]; omega,?_,?_⟩
    · rw [run,launch]
      change (run (flow p center) test (f+g) (.inner _ nex)).answers = _
      rw [flow,answers,hist,next]
      exact congrArg (observations p center test j t events ++ ·) hs
    · rw [run,launch]
      exact verdict

end EF1FPO.V5StrictRecorder.Dialogue.Search
