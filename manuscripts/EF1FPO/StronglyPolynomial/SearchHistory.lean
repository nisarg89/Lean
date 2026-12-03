import EF1FPO.StronglyPolynomial.StrictSearchDialogue

/-! Preserve chronological append order across the ellipsoid search rounds. -/
set_option autoImplicit false
namespace EF1FPO.SearchHistory

open OAI.Optimization.LinearProgramming OracleSpec
open V5StrictRecorder.Dialogue.Search
open V5SignSearch (State advance)

def Before {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R)
    (test : ℚ → Bool) (B k : ℕ) (s : State D) (hist : List (ℚ × Bool)) : Prop :=
  ∀ v calls tail, Run p center test B v k s calls tail →
    Run p center test B v 0 (1,0) (k+calls) (hist++tail)

theorem initial {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R)
    (test : ℚ → Bool) (B : ℕ) :
    Before p center test B 0 (1,0) [] := by
  intro v calls tail run
  simpa using run

theorem cut {D : ℕ} {R : Type} {p : BitProgram}
    {center : ℕ → State D → Center p D R} {test : ℚ → Bool} {B k : ℕ} {s : State D}
    {hist : List (ℚ × Bool)} {elapsed : ℕ} {out : p.Config} {events : Transcript} {a : Fin D → ℤ}
    (past : Before p center test B k s hist)
    (now : Visit p center test k s elapsed out events)
    (clock : elapsed ≤ B) (miss : (center k s).finish out = .inr a) :
    Before p center test B (k+1) (advance k s (.inr a : Sum R _))
      (hist++observations p center test k s events) := by
  intro v calls tail rest
  have run := past v (calls+1) (observations p center test k s events ++ tail)
    (Run.cut now clock miss rest)
  simpa only [Nat.add_assoc,Nat.add_comm calls 1,List.append_assoc] using run

theorem hit {D : ℕ} {R : Type} {p : BitProgram}
    {center : ℕ → State D → Center p D R} {test : ℚ → Bool} {B k : ℕ} {s : State D}
    {hist : List (ℚ × Bool)} {elapsed : ℕ} {out : p.Config} {events : Transcript} {v : R}
    (past : Before p center test B k s hist)
    (now : Visit p center test k s elapsed out events)
    (clock : elapsed ≤ B) (success : (center k s).finish out = .inl v) :
    Run p center test B v 0 (1,0) (k+1) (hist++observations p center test k s events) := by
  exact past v 1 (observations p center test k s events) (Run.hit now clock success)

end EF1FPO.SearchHistory
