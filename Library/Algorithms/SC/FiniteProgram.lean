import Algorithms.SC.Run

/-! Deterministic stack programs over named finite state and stack sets.
Renumbering sends the designated input stack to zero and adds no steps. -/
noncomputable section
namespace SantaClaus

structure FiniteProgram (Q K : Type) where
  start : Q
  input : K
  step : Q → (K → Option Bool) → Option Q × (K → StackAction) × Option Bool

variable {Q K : Type} (P : FiniteProgram Q K)

def FiniteProgram.transition (q : Q) (s : K → Word) (r : Word) :
    Option Q × (K → Word) × Word :=
  let a := P.step q (fun i => (s i).head?)
  (a.1, fun i => (a.2.1 i).apply (s i), a.2.2.toList ++ r)

inductive FiniteProgram.Done (P : FiniteProgram Q K) : Option Q → (K → Word) → Word → Word → ℕ → Prop
  | halt {s : K → Word} {r w : Word} {t : ℕ} (h : r.reverse = w) : Done P none s r w t
  | step {q s r w t}
      (rest : let a := P.transition q s r
              Done P a.1 a.2.1 a.2.2 w t) : Done P (some q) s r w (t+1)

variable [Fintype Q] [Fintype K]

def FiniteProgram.stacks : K ≃ Fin (Fintype.card K - 1 + 1) := by
  have hp : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨P.input⟩
  let e := Fintype.equivFinOfCardEq (α := K)
    (show Fintype.card K = Fintype.card K - 1 + 1 by omega)
  exact e.trans (Equiv.swap (e P.input) 0)

omit [Fintype Q] in
theorem FiniteProgram.stacks_input : P.stacks P.input = 0 := by
  simp [FiniteProgram.stacks]

def FiniteProgram.compile : Machine := by
  exact {
    states := Fintype.card Q
    extra := Fintype.card K - 1
    start := Fintype.equivFin Q P.start
    step := fun q top _ =>
      let a := P.step ((Fintype.equivFin Q).symm q) (fun i => top (P.stacks i))
      (a.1.map (Fintype.equivFin Q), fun i => a.2.1 (P.stacks.symm i), a.2.2)
  }

def FiniteProgram.config (q : Option Q) (s : K → Word) (r : Word) :
    Config P.compile :=
  ⟨q.map (Fintype.equivFin Q), fun i => s (P.stacks.symm i), r⟩

theorem FiniteProgram.advance_config (q : Q) (s : K → Word) (r : Word) :
    advance (P.config (some q) s r) () =
      let a := P.transition q s r
      P.config a.1 a.2.1 a.2.2 := by
  simp [advance, FiniteProgram.compile, FiniteProgram.config, FiniteProgram.transition]

private theorem FiniteProgram.sound {q : Option Q} {s : K → Word} {r y : Word} {n : ℕ}
    (h : P.Done q s r y n) :
    ∃ t ≤ n, let c := (List.replicate t ()).foldl advance (P.config q s r)
             c.state = none ∧ c.revOut.reverse = y := by
  induction h with
  | halt h => exact ⟨0, Nat.zero_le _, rfl, h⟩
  | step _ ih =>
    obtain ⟨t, ht, he⟩ := ih
    refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
    rw [List.replicate_succ, List.foldl_cons, P.advance_config]
    exact he

theorem FiniteProgram.runs [DecidableEq K] {x y : Word} {n : ℕ}
    (h : P.Done (some P.start) (fun i => if i = P.input then x else []) [] y n) :
    Runs P.compile x y n := by
  obtain ⟨t, ht, he⟩ := P.sound h
  have hi : P.config (some P.start) (fun i => if i = P.input then x else []) [] =
      ⟨some P.compile.start, fun i => if i.val = 0 then x else [], []⟩ := by
    unfold FiniteProgram.config FiniteProgram.compile
    congr 1
    funext i
    simp only [Equiv.symm_apply_eq, P.stacks_input, Fin.ext_iff, Fin.val_zero]
  rw [hi] at he
  exact ⟨t, by exact_mod_cast ht, he⟩

end SantaClaus
