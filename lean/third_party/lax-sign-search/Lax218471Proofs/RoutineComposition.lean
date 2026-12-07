import Lax218471.Subroutine
import Lax218471Proofs.Embedding

namespace Lax218471Proofs.RoutineComposition

open Turing Lax218471.Subroutine

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

theorem cfg_ext {J Λ S : Type} {A : J → Type} {c d : TM2.Cfg A Λ S}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : c.stk = d.stk) : c = d := by
  cases c; cases d; simp_all

def left (p q : Routine Γ σ) :
    Embedding (Sum.elim Γ p.Δ) (Sum.elim Γ (Sum.elim p.Δ q.Δ))
      (σ × p.τ) (σ × (p.τ × q.τ)) q.τ where
  stack := ⟨fun | .inl k => .inl k | .inr w => .inr (.inl w), by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  symbol := fun | .inl _ => Equiv.refl _ | .inr _ => Equiv.refl _
  state := (Equiv.prodAssoc σ p.τ q.τ).symm

def right (p q : Routine Γ σ) :
    Embedding (Sum.elim Γ q.Δ) (Sum.elim Γ (Sum.elim p.Δ q.Δ))
      (σ × q.τ) (σ × (p.τ × q.τ)) p.τ where
  stack := ⟨fun | .inl k => .inl k | .inr w => .inr (.inr w), by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  symbol := fun | .inl _ => Equiv.refl _ | .inr _ => Equiv.refl _
  state :=
    { toFun := fun v => ((v.1, v.2.2), v.2.1)
      invFun := fun v => (v.1.1, (v.2, v.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def seq (p q : Routine Γ σ) : Routine Γ σ where
  W := p.W ⊕ q.W
  Δ := Sum.elim p.Δ q.Δ
  τ := p.τ × q.τ
  initial := (p.initial, q.initial)
  Label := p.Label ⊕ q.Label
  entry := .inl p.entry
  code := Sum.elim
    (fun l => (left p q).stmt Sum.inl (some (.inr q.entry)) (p.code l))
    (fun l => (right p q).stmt Sum.inr none (q.code l))

theorem left_boundary (p q : Routine Γ σ) (l : Option p.Label) (s : Store Γ σ) :
    (left p q).cfg Sum.inl (some (.inr q.entry)) q.initial (fun _ => [])
      (p.boundary l s) =
    (seq p q).boundary (l.elim (some (.inr q.entry)) (fun l => some (.inl l))) s := by
  apply cfg_ext
  · rfl
  · rfl
  apply Embedding.liftStacks_eq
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

theorem right_boundary (p q : Routine Γ σ) (l : Option q.Label) (s : Store Γ σ) :
    (right p q).cfg Sum.inr none p.initial (fun _ => []) (q.boundary l s) =
    (seq p q).boundary (l.map Sum.inr) s := by
  apply cfg_ext
  · cases l <;> rfl
  · rfl
  apply Embedding.liftStacks_eq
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

theorem seq_executes (p q : Routine Γ σ) {s u t : Store Γ σ} {m n : ℕ}
    (hp : p.Executes s u m) (hq : q.Executes u t n) :
    (seq p q).Executes s t (m + n) := by
  have hp' := (left p q).runs Sum.inl (some (.inr q.entry)) q.initial
    (fun _ => []) p.code (seq p q).code (fun _ => rfl) (Runs.of_iterate hp)
  have hq' := (right p q).runs Sum.inr none p.initial
    (fun _ => []) q.code (seq p q).code (fun _ => rfl) (Runs.of_iterate hq)
  rw [left_boundary, left_boundary] at hp'
  rw [right_boundary, right_boundary] at hq'
  exact (hp'.trans hq').iterate

end Lax218471Proofs.RoutineComposition
