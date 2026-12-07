import Lax218471.Programs
import Lax218471Proofs.RoutineComposition

set_option backward.isDefEq.respectTransparency false

namespace Lax218471Proofs.Atom

open Turing Lax218471.Subroutine Lax218471.Programs RoutineComposition

variable {K A σ : Type} [DecidableEq K]

def stmt (o : Op K A σ) :
    TM2.Stmt (Sum.elim (fun _ : K => A) (fun _ : Empty => A)) Unit (σ × Unit) :=
  match o with
  | .push k f => .push (.inl k) (fun v => f v.1) .halt
  | .pop k f => .pop (.inl k) (fun v a => (f v.1 a, ())) .halt
  | .peek k f => .peek (.inl k) (fun v a => (f v.1 a, ())) .halt
  | .load f => .load (fun v => (f v.1, ())) .halt

def routine (o : Op K A σ) : Routine (fun _ : K => A) σ where
  W := Empty
  Δ := fun _ => A
  τ := Unit
  initial := ()
  Label := Unit
  entry := ()
  code _ := stmt o

theorem executes (o : Op K A σ) (s : Store (fun _ : K => A) σ) :
    (routine o).Executes s (o.apply s) 1 := by
  apply Runs.iterate
  apply Runs.one
  change some (TM2.stepAux (stmt o) (s.state, ())
    ((routine o).boundary (some ()) s).stk) = some ((routine o).boundary none (o.apply s))
  congr 1
  cases o with
  | push k f =>
      apply cfg_ext
      · rfl
      · rfl
      · funext j
        cases j with
        | inl j =>
            by_cases h : j = k
            · subst j; simp [stmt, TM2.stepAux, Routine.boundary, Op.apply, routine]
            · simp [stmt, TM2.stepAux, Routine.boundary, Op.apply, routine, h]
        | inr j => exact j.elim
  | pop k f =>
      apply cfg_ext
      · rfl
      · rfl
      · funext j
        cases j with
        | inl j =>
            by_cases h : j = k
            · subst j; simp [stmt, TM2.stepAux, Routine.boundary, Op.apply, routine]
            · simp [stmt, TM2.stepAux, Routine.boundary, Op.apply, routine, h]
        | inr j => exact j.elim
  | peek k f => rfl
  | load f => rfl

end Lax218471Proofs.Atom
