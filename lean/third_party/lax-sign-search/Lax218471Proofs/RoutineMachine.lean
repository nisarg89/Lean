import Lax218471.Substitution
import Lax218471Proofs.RoutineComposition

set_option backward.isDefEq.respectTransparency false

namespace Lax218471Proofs.RoutineMachine

open Turing Lax218471.Subroutine Lax218471.Substitution RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype K] [Fintype A] [Fintype σ]

def machine (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) : FinTM2 where
  K := K ⊕ r.W
  k₀ := .inl input
  k₁ := .inl output
  Γ := Sum.elim (fun _ => A) r.Δ
  Γk₀Fin := inferInstanceAs (Fintype A)
  Λ := r.Label
  main := r.entry
  σ := σ × r.τ
  initialState := (initial, r.initial)
  m := r.code

theorem init_eq (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) (xs : List A) :
    initList (machine r input output initial) xs =
      r.boundary (some r.entry) (ioStore input initial xs) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = input
        · subst k; simp [initList, machine, Routine.boundary, ioStore]
        · simp [initList, machine, Routine.boundary, ioStore, h]
    | inr w => simp [initList, machine, Routine.boundary]

theorem halt_eq (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ) (ys : List A) :
    haltList (machine r input output initial) ys =
      r.boundary none (ioStore output initial ys) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = output
        · subst k; simp [haltList, machine, Routine.boundary, ioStore]
        · simp [haltList, machine, Routine.boundary, ioStore, h]
    | inr w => simp [haltList, machine, Routine.boundary]

theorem outputs (r : Routine (fun _ : K => A) σ) (input output : K) (initial : σ)
    (xs ys : List A) (n : ℕ)
    (h : r.Executes (ioStore input initial xs) (ioStore output initial ys) n) :
    Nonempty (TM2OutputsInTime (machine r input output initial) xs (some ys) n) := by
  refine ⟨⟨⟨n, ?_⟩, le_rfl⟩⟩
  change (fun c => c.bind (machine r input output initial).step)^[n]
    (some (initList (machine r input output initial) xs)) =
      some (haltList (machine r input output initial) ys)
  rw [init_eq, halt_eq]
  exact h

end Lax218471Proofs.RoutineMachine
