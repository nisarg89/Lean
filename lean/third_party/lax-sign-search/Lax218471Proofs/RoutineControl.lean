import Lax218471Proofs.RoutineComposition
import Mathlib.Data.Fintype.Option

set_option backward.isDefEq.respectTransparency false

namespace Lax218471Proofs.RoutineControl

open Turing Lax218471.Subroutine RoutineComposition

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

def identity {J S : Type} (A : J → Type) : Embedding A A S S Unit where
  stack := Function.Embedding.refl J
  symbol _ := Equiv.refl _
  state :=
    { toFun := fun v => (v, ())
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨v, u⟩; cases u; rfl }

def loop (b : σ → Bool) (p : Routine Γ σ) : Routine Γ σ where
  W := p.W
  Δ := p.Δ
  τ := p.τ
  initial := p.initial
  Label := Option p.Label
  entry := none
  code := fun
    | none => .branch (fun v => b v.1) (.goto (fun _ => some p.entry)) .halt
    | some l => (identity (Sum.elim Γ p.Δ)).stmt some (some none) (p.code l)

theorem loop_boundary (b : σ → Bool) (p : Routine Γ σ)
    (l : Option p.Label) (s : Store Γ σ) :
    (identity (Sum.elim Γ p.Δ)).cfg some (some none) () (fun _ => [])
      (p.boundary l s) =
    (loop b p).boundary (some l) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k =>
          change s.stk k = (s.stk k).map (Equiv.refl _)
          exact (List.map_id _).symm
      | inr _ => rfl
    · intro j hj; exact False.elim (hj j rfl)

theorem loop_body (b : σ → Bool) (p : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : p.Executes s t n) :
    Runs (TM2.step (loop b p).code)
      ((loop b p).boundary (some (some p.entry)) s)
      ((loop b p).boundary (some none) t) n := by
  have hh := (identity (Sum.elim Γ p.Δ)).runs some (some none) () (fun _ => [])
    p.code (loop b p).code (fun _ => rfl) (Runs.of_iterate h)
  rw [loop_boundary, loop_boundary] at hh
  exact hh

theorem loop_false (b : σ → Bool) (p : Routine Γ σ) (s : Store Γ σ)
    (h : b s.state = false) : (loop b p).Executes s s 1 := by
  apply Runs.iterate
  apply Runs.one
  simp [loop, Routine.boundary, TM2.step, TM2.stepAux, h]

theorem loop_true (b : σ → Bool) (p : Routine Γ σ) {s u t : Store Γ σ} {m n : ℕ}
    (h : b s.state = true) (hp : p.Executes s u m) (hq : (loop b p).Executes u t n) :
    (loop b p).Executes s t (m + n + 1) := by
  have hstart : Runs (TM2.step (loop b p).code)
      ((loop b p).boundary (some none) s)
      ((loop b p).boundary (some (some p.entry)) s) 1 := by
    apply Runs.one
    simp [loop, Routine.boundary, TM2.step, TM2.stepAux, h]
  have hh := hstart.trans ((loop_body b p hp).trans (Runs.of_iterate hq))
  unfold Routine.Executes
  convert hh.iterate using 1 <;> simp only [loop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def branch (b : σ → Bool) (p q : Routine Γ σ) : Routine Γ σ where
  W := p.W ⊕ q.W
  Δ := Sum.elim p.Δ q.Δ
  τ := p.τ × q.τ
  initial := (p.initial, q.initial)
  Label := Option (p.Label ⊕ q.Label)
  entry := none
  code := fun
    | none => .branch (fun v => b v.1)
        (.goto (fun _ => some (.inl p.entry))) (.goto (fun _ => some (.inr q.entry)))
    | some (.inl l) => (left p q).stmt (some ∘ Sum.inl) none (p.code l)
    | some (.inr l) => (right p q).stmt (some ∘ Sum.inr) none (q.code l)

theorem branch_left_boundary (b : σ → Bool) (p q : Routine Γ σ)
    (l : Option p.Label) (s : Store Γ σ) :
    (left p q).cfg (some ∘ Sum.inl) none q.initial (fun _ => []) (p.boundary l s) =
    (branch b p q).boundary (l.map (some ∘ Sum.inl)) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k => change s.stk k = (s.stk k).map id; simp
      | inr _ => rfl
    · intro j hj
      cases j with
      | inl k => exact False.elim (hj (.inl k) rfl)
      | inr w =>
          cases w with
          | inl w => exact False.elim (hj (.inr w) rfl)
          | inr w => rfl

theorem branch_right_boundary (b : σ → Bool) (p q : Routine Γ σ)
    (l : Option q.Label) (s : Store Γ σ) :
    (right p q).cfg (some ∘ Sum.inr) none p.initial (fun _ => []) (q.boundary l s) =
    (branch b p q).boundary (l.map (some ∘ Sum.inr)) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      cases k with
      | inl k => change s.stk k = (s.stk k).map id; simp
      | inr _ => rfl
    · intro j hj
      cases j with
      | inl k => exact False.elim (hj (.inl k) rfl)
      | inr w =>
          cases w with
          | inl w => rfl
          | inr w => exact False.elim (hj (.inr w) rfl)

theorem branch_true (b : σ → Bool) (p q : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : b s.state = true) (hp : p.Executes s t n) :
    (branch b p q).Executes s t (n + 1) := by
  have hh := (left p q).runs (some ∘ Sum.inl) none q.initial (fun _ => [])
    p.code (branch b p q).code (fun _ => rfl) (Runs.of_iterate hp)
  rw [branch_left_boundary, branch_left_boundary] at hh
  have hstart : Runs (TM2.step (branch b p q).code)
      ((branch b p q).boundary (some none) s)
      ((branch b p q).boundary (some (some (.inl p.entry))) s) 1 := by
    apply Runs.one
    simp [branch, Routine.boundary, TM2.step, TM2.stepAux, h]
  unfold Routine.Executes
  convert (hstart.trans hh).iterate using 1 <;> simp only [branch, Nat.add_comm, Option.map_none]

theorem branch_false (b : σ → Bool) (p q : Routine Γ σ) {s t : Store Γ σ} {n : ℕ}
    (h : b s.state = false) (hq : q.Executes s t n) :
    (branch b p q).Executes s t (n + 1) := by
  have hh := (right p q).runs (some ∘ Sum.inr) none p.initial (fun _ => [])
    q.code (branch b p q).code (fun _ => rfl) (Runs.of_iterate hq)
  rw [branch_right_boundary, branch_right_boundary] at hh
  have hstart : Runs (TM2.step (branch b p q).code)
      ((branch b p q).boundary (some none) s)
      ((branch b p q).boundary (some (some (.inr q.entry))) s) 1 := by
    apply Runs.one
    simp [branch, Routine.boundary, TM2.step, TM2.stepAux, h]
  unfold Routine.Executes
  convert (hstart.trans hh).iterate using 1 <;> simp only [branch, Nat.add_comm, Option.map_none]

end Lax218471Proofs.RoutineControl
