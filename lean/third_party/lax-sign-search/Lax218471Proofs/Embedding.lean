import Lax218471Proofs.Runs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace Lax218471Proofs

open Turing

variable {K J S V F L N : Type} {Γ : K → Type} {Δ : J → Type}

/-- A stack injection and a decomposition of the larger finite control into
the callee's control and an untouched frame. -/
structure Embedding (Γ : K → Type) (Δ : J → Type) (S V F : Type) where
  stack : K ↪ J
  symbol : ∀ k, Γ k ≃ Δ (stack k)
  state : V ≃ S × F

namespace Embedding

variable (e : Embedding Γ Δ S V F)

noncomputable def liftStacks (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (j : J) : List (Δ j) := by
  classical
  exact if h : ∃ k, e.stack k = j then
    let k := Classical.choose h
    (s k).map (fun a => cast (congrArg Δ (Classical.choose_spec h)) (e.symbol k a))
  else base j

theorem liftStacks_apply (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k)) (k : K) :
    e.liftStacks base s (e.stack k) = (s k).map (e.symbol k) := by
  classical
  unfold liftStacks
  rw [dif_pos ⟨k, rfl⟩]
  dsimp only
  have h : ∀ (a : K) (ha : e.stack a = e.stack k),
      (s a).map (fun b => cast (congrArg Δ ha) (e.symbol a b)) =
        (s k).map (e.symbol k) := by
    intro a ha
    have hak := e.stack.injective ha
    subst a
    rfl
  exact h _ (Classical.choose_spec (show ∃ a, e.stack a = e.stack k from ⟨k, rfl⟩))

theorem liftStacks_outside (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (j : J) (h : ∀ k, e.stack k ≠ j) : e.liftStacks base s j = base j := by
  classical
  simp [liftStacks, not_exists.mpr h]

theorem liftStacks_eq (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k))
    (target : ∀ j, List (Δ j))
    (hin : ∀ k, target (e.stack k) = (s k).map (e.symbol k))
    (hout : ∀ j, (∀ k, e.stack k ≠ j) → target j = base j) :
    e.liftStacks base s = target := by
  classical
  funext j
  by_cases h : ∃ k, e.stack k = j
  · obtain ⟨k, rfl⟩ := h
    exact (e.liftStacks_apply base s k).trans (hin k).symm
  · exact (e.liftStacks_outside base s j (not_exists.mp h)).trans
      (hout j (not_exists.mp h)).symm

theorem liftStacks_update [DecidableEq K] [DecidableEq J]
    (base : ∀ j, List (Δ j)) (s : ∀ k, List (Γ k)) (k : K) (xs : List (Γ k)) :
    e.liftStacks base (Function.update s k xs) =
      Function.update (e.liftStacks base s) (e.stack k) (xs.map (e.symbol k)) := by
  classical
  funext j
  by_cases h : ∃ a, e.stack a = j
  · obtain ⟨a, rfl⟩ := h
    by_cases ha : a = k
    · subst a; simp [liftStacks_apply]
    · have hne : e.stack a ≠ e.stack k := fun h => ha (e.stack.injective h)
      simp [liftStacks_apply, Function.update_of_ne, ha, hne]
  · have hj : ∀ a, e.stack a ≠ j := not_exists.mp h
    have hne : j ≠ e.stack k := Ne.symm (hj k)
    simp [liftStacks_outside, hj, Function.update_of_ne, hne]

def stmt (label : L → N) (next : Option N) :
    TM2.Stmt Γ L S → TM2.Stmt Δ N V
  | .push k f q => .push (e.stack k) (fun v => e.symbol k (f (e.state v).1))
      (stmt label next q)
  | .peek k f q => .peek (e.stack k)
      (fun v a => e.state.symm (f (e.state v).1 (a.map (e.symbol k).symm), (e.state v).2))
      (stmt label next q)
  | .pop k f q => .pop (e.stack k)
      (fun v a => e.state.symm (f (e.state v).1 (a.map (e.symbol k).symm), (e.state v).2))
      (stmt label next q)
  | .load f q => .load (fun v => e.state.symm (f (e.state v).1, (e.state v).2))
      (stmt label next q)
  | .branch b p q => .branch (fun v => b (e.state v).1)
      (stmt label next p) (stmt label next q)
  | .goto f => .goto (fun v => label (f (e.state v).1))
  | .halt => match next with | none => .halt | some n => .goto (fun _ => n)

noncomputable def cfg (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (c : TM2.Cfg Γ L S) : TM2.Cfg Δ N V where
  l := c.l.elim next (fun l => some (label l))
  var := e.state.symm (c.var, frame)
  stk := e.liftStacks base c.stk

theorem stepAux [DecidableEq K] [DecidableEq J]
    (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (q : TM2.Stmt Γ L S) (v : S) (s : ∀ k, List (Γ k)) :
    TM2.stepAux (e.stmt label next q) (e.state.symm (v, frame)) (e.liftStacks base s) =
      e.cfg label next frame base (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_update, liftStacks_apply] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_apply, List.head?_map, Option.map_map,
        Function.comp_def] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simpa [stmt, TM2.stepAux, liftStacks_apply, liftStacks_update, List.head?_map,
        List.map_tail, Option.map_map, Function.comp_def] using
        ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa [stmt, TM2.stepAux] using ih (f v) s
  | branch b p q ihp ihq =>
      cases hb : b v <;> simp [stmt, TM2.stepAux, hb, ihp, ihq]
  | goto f => simp [stmt, TM2.stepAux, cfg]
  | halt => cases next <;> rfl

theorem runs [DecidableEq K] [DecidableEq J]
    (label : L → N) (next : Option N) (frame : F)
    (base : ∀ j, List (Δ j)) (small : L → TM2.Stmt Γ L S)
    (big : N → TM2.Stmt Δ N V)
    (hcode : ∀ l, big (label l) = e.stmt label next (small l))
    {a b : TM2.Cfg Γ L S} {n : ℕ} (h : Runs (TM2.step small) a b n) :
    Runs (TM2.step big) (e.cfg label next frame base a)
      (e.cfg label next frame base b) n := by
  induction h with
  | refl => exact .refl _
  | @cons a b c n hab hbc ih =>
      apply Runs.cons _ ih
      cases a with
      | mk l v s =>
          cases l with
          | none => simp [TM2.step] at hab
          | some l =>
              have hb : TM2.stepAux (small l) v s = b := Option.some.inj hab
              change some (TM2.stepAux (big (label l)) (e.state.symm (v, frame))
                (e.liftStacks base s)) = some (e.cfg label next frame base b)
              rw [hcode, e.stepAux, hb]

end Embedding
end Lax218471Proofs
