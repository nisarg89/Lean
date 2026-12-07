import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Lax218471Proofs.Embedding
import Lax218471Proofs.Transfer
import Lax218471Proofs.OutputBounds
import Lax218471Proofs.PolynomialBounds
import Mathlib.Tactic

/-!
# Composition of finite TM2s with different input and output alphabets

The homogeneous Lax composition theorem
does not apply when a Boolean input machine emits the numeric-symbol tape
read by the FE answer parser.  Here the two original stack families are
kept disjoint.  The first output is copied twice, via a private stack of
middle-alphabet cells, so that the second input has its original order.
The existing statement embedding and copy-run lemmas supply the exact
simulation.  No semantic function is charged zero machine time.

  It has not been
elaborated or compiled.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.TM2HeterogeneousComposition

open Turing Polynomial
open Lax218471Proofs

variable {α β γ αΓ βΓ γΓ : Type}
variable {eα : α → List αΓ} {eβ : β → List βΓ}
variable {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
variable [Fintype βΓ] [Inhabited βΓ]

private abbrev LeftPort
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :=
  h₁.tm.K ⊕ (h₂.tm.K ⊕ Unit)

private abbrev LeftLabel
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :=
  h₁.tm.Λ ⊕ (Unit ⊕ (Unit ⊕ h₂.tm.Λ))

private abbrev CompositeState
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :=
  h₁.tm.σ × (h₂.tm.σ × Option βΓ)

def glyph
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :
    LeftPort h₁ h₂ → Type :=
  Sum.elim h₁.tm.Γ (Sum.elim h₂.tm.Γ (fun _ => βΓ))

private def firstLabel
    {h₁ : TM2ComputableAux αΓ βΓ}
    {h₂ : TM2ComputableAux βΓ γΓ}
    (l : h₁.tm.Λ) : LeftLabel h₁ h₂ := .inl l

private def copyFirstLabel
    {h₁ : TM2ComputableAux αΓ βΓ}
    {h₂ : TM2ComputableAux βΓ γΓ} :
    LeftLabel h₁ h₂ := .inr (.inl ())

private def copySecondLabel
    {h₁ : TM2ComputableAux αΓ βΓ}
    {h₂ : TM2ComputableAux βΓ γΓ} :
    LeftLabel h₁ h₂ := .inr (.inr (.inl ()))

private def secondLabel
    {h₁ : TM2ComputableAux αΓ βΓ}
    {h₂ : TM2ComputableAux βΓ γΓ}
    (l : h₂.tm.Λ) : LeftLabel h₁ h₂ :=
  .inr (.inr (.inr l))

private def firstOutputPort
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :
    LeftPort h₁ h₂ := .inl h₁.tm.k₁

private def secondInputPort
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :
    LeftPort h₁ h₂ := .inr (.inl h₂.tm.k₀)

private def workPort
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :
    LeftPort h₁ h₂ := .inr (.inr ())

private def firstEmbedding
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :
    Embedding h₁.tm.Γ (glyph h₁ h₂)
      h₁.tm.σ (CompositeState h₁ h₂)
      (h₂.tm.σ × Option βΓ) where
  stack := ⟨Sum.inl, by intro a b h; exact Sum.inl.inj h⟩
  symbol := fun _ => Equiv.refl _
  state := Equiv.refl _

private def secondEmbedding
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :
    Embedding h₂.tm.Γ (glyph h₁ h₂)
      h₂.tm.σ (CompositeState h₁ h₂)
      (h₁.tm.σ × Option βΓ) where
  stack := ⟨fun k => Sum.inr (Sum.inl k), by
    intro a b h
    exact Sum.inl.inj (Sum.inr.inj h)⟩
  symbol := fun _ => Equiv.refl _
  state :=
    { toFun := fun v => (v.2.1, (v.1, v.2.2))
      invFun := fun v => (v.2.1, (v.1, v.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def transferRegister
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :
    CompositeState h₁ h₂ ≃
      (h₁.tm.σ × h₂.tm.σ) × Option βΓ :=
  (Equiv.prodAssoc _ _ _).symm

/-- The one fixed finite machine: first machine, copy to work stack,
copy to the second input stack, then second machine. -/
def machine
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) : FinTM2 := by
  letI := h₁.tm.kDecidableEq
  letI := h₂.tm.kDecidableEq
  letI := h₁.tm.kFin
  letI := h₂.tm.kFin
  letI := h₁.tm.ΛFin
  letI := h₂.tm.ΛFin
  letI := h₁.tm.σFin
  letI := h₂.tm.σFin
  exact {
    K := LeftPort h₁ h₂
    k₀ := .inl h₁.tm.k₀
    k₁ := .inr (.inl h₂.tm.k₁)
    Γ := glyph h₁ h₂
    Γk₀Fin := h₁.tm.Γk₀Fin
    Λ := LeftLabel h₁ h₂
    main := (firstLabel (h₁ := h₁) (h₂ := h₂)) h₁.tm.main
    σ := CompositeState h₁ h₂
    initialState := (h₁.tm.initialState,
      (h₂.tm.initialState, none))
    m
      | .inl l =>
          (firstEmbedding h₁ h₂).stmt (firstLabel (h₁ := h₁) (h₂ := h₂))
            (some (copyFirstLabel (h₁ := h₁) (h₂ := h₂))) (h₁.tm.m l)
      | .inr (.inl ()) =>
          Lax218471Proofs.Transfer.stmt
            (transferRegister h₁ h₂)
            (firstOutputPort h₁ h₂)
            (workPort h₁ h₂)
            h₁.outputAlphabet id
            (copyFirstLabel (h₁ := h₁) (h₂ := h₂)) (some (copySecondLabel (h₁ := h₁) (h₂ := h₂)))
      | .inr (.inr (.inl ())) =>
          Lax218471Proofs.Transfer.stmt
            (transferRegister h₁ h₂)
            (workPort h₁ h₂)
            (secondInputPort h₁ h₂)
            id h₂.inputAlphabet.symm
            (copySecondLabel (h₁ := h₁) (h₂ := h₂))
            (some ((secondLabel (h₁ := h₁) (h₂ := h₂)) h₂.tm.main))
      | .inr (.inr (.inr l)) =>
          (secondEmbedding h₁ h₂).stmt (secondLabel (h₁ := h₁) (h₂ := h₂))
            none (h₂.tm.m l) }

private def emptyStacks
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ) :
    ∀ k : LeftPort h₁ h₂, List ((glyph h₁ h₂) k) :=
  fun _ => []

private theorem source_input_boundary
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ)
    (xs : List (h₁.tm.Γ h₁.tm.k₀)) :
    (firstEmbedding h₁ h₂).cfg (firstLabel (h₁ := h₁) (h₂ := h₂))
      (some (copyFirstLabel (h₁ := h₁) (h₂ := h₂)))
      (h₂.tm.initialState, none)
      (emptyStacks h₁ h₂)
      (Turing.initList h₁.tm xs) =
    Turing.initList (machine h₁ h₂) xs := by
  classical
  apply Lax218471Proofs.RoutineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl j =>
        change (firstEmbedding h₁ h₂).liftStacks (emptyStacks h₁ h₂)
          (Turing.initList h₁.tm xs).stk ((firstEmbedding h₁ h₂).stack j) =
            (Turing.initList (machine h₁ h₂) xs).stk (.inl j)
        rw [Embedding.liftStacks_apply]
        change ((Turing.initList h₁.tm xs).stk j).map id = _
        rw [List.map_id]
        by_cases hj : j = h₁.tm.k₀
        · subst j
          simp [Turing.initList, machine]
        · simp [Turing.initList, machine, hj]
    | inr j =>
        cases j with
        | inl j =>
            simp [Turing.initList, machine,
              Embedding.cfg, Embedding.liftStacks_outside,
              firstEmbedding, emptyStacks]
        | inr _ =>
            simp [Turing.initList, machine,
              Embedding.cfg, Embedding.liftStacks_outside,
              firstEmbedding, emptyStacks]

private theorem source_output_boundary
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ)
    (ys : List (h₁.tm.Γ h₁.tm.k₁)) :
    (firstEmbedding h₁ h₂).cfg (firstLabel (h₁ := h₁) (h₂ := h₂))
      (some (copyFirstLabel (h₁ := h₁) (h₂ := h₂)))
      (h₂.tm.initialState, none)
      (emptyStacks h₁ h₂)
      (Turing.haltList h₁.tm ys) =
    Lax218471Proofs.Transfer.cfg
      (transferRegister h₁ h₂)
      (firstOutputPort h₁ h₂)
      (workPort h₁ h₂)
      (emptyStacks h₁ h₂)
      (some (copyFirstLabel (h₁ := h₁) (h₂ := h₂)))
      (h₁.tm.initialState, h₂.tm.initialState)
      none ys [] := by
  classical
  apply Lax218471Proofs.RoutineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl j =>
        change (firstEmbedding h₁ h₂).liftStacks (emptyStacks h₁ h₂)
          (Turing.haltList h₁.tm ys).stk ((firstEmbedding h₁ h₂).stack j) =
            Lax218471Proofs.Transfer.data (emptyStacks h₁ h₂)
              (firstOutputPort h₁ h₂) (workPort h₁ h₂) ys [] (.inl j)
        rw [Embedding.liftStacks_apply]
        change ((Turing.haltList h₁.tm ys).stk j).map id = _
        rw [List.map_id]
        by_cases hj : j = h₁.tm.k₁
        · subst j
          simp [Turing.haltList, Lax218471Proofs.Transfer.data,
            firstOutputPort, workPort, emptyStacks]
        · simp [Turing.haltList, Lax218471Proofs.Transfer.data,
            firstOutputPort, workPort, emptyStacks, hj]
    | inr j =>
        cases j with
        | inl j =>
            simp [Turing.haltList,
              Embedding.cfg, Embedding.liftStacks_outside,
              Lax218471Proofs.Transfer.cfg,
              Lax218471Proofs.Transfer.data,
              firstEmbedding, firstOutputPort,
              workPort, emptyStacks]
        | inr _ =>
            simp [Turing.haltList,
              Embedding.cfg, Embedding.liftStacks_outside,
              Lax218471Proofs.Transfer.cfg,
              Lax218471Proofs.Transfer.data,
              firstEmbedding, firstOutputPort,
              workPort, emptyStacks]

private theorem copies_touch_same_boundary
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ)
    (zs : List βΓ) :
    Lax218471Proofs.Transfer.cfg
      (transferRegister h₁ h₂)
      (firstOutputPort h₁ h₂)
      (workPort h₁ h₂)
      (emptyStacks h₁ h₂)
      (some (copySecondLabel (h₁ := h₁) (h₂ := h₂)))
      (h₁.tm.initialState, h₂.tm.initialState)
      none [] zs =
    Lax218471Proofs.Transfer.cfg
      (transferRegister h₁ h₂)
      (workPort h₁ h₂)
      (secondInputPort h₁ h₂)
      (emptyStacks h₁ h₂)
      (some (copySecondLabel (h₁ := h₁) (h₂ := h₂)))
      (h₁.tm.initialState, h₂.tm.initialState)
      none zs [] := by
  classical
  apply Lax218471Proofs.RoutineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl j =>
        simp [Lax218471Proofs.Transfer.cfg,
          Lax218471Proofs.Transfer.data,
          firstOutputPort, workPort,
          secondInputPort, emptyStacks]
    | inr j =>
        cases j with
        | inl j =>
            simp [Lax218471Proofs.Transfer.cfg,
              Lax218471Proofs.Transfer.data,
              firstOutputPort, workPort,
              secondInputPort, emptyStacks]
        | inr _ =>
            simp [Lax218471Proofs.Transfer.cfg,
              Lax218471Proofs.Transfer.data,
              firstOutputPort, workPort,
              secondInputPort, emptyStacks]

private theorem middle_tape_exact
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ)
    (bs : List βΓ) :
    (((bs.map h₁.outputAlphabet.invFun).map
      h₁.outputAlphabet).reverse.map
      h₂.inputAlphabet.invFun).reverse =
    bs.map h₂.inputAlphabet.invFun := by
  simp [List.map_map, Function.comp_def]

private theorem second_input_boundary
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ)
    (bs : List βΓ) :
    Lax218471Proofs.Transfer.cfg
      (transferRegister h₁ h₂)
      (workPort h₁ h₂)
      (secondInputPort h₁ h₂)
      (emptyStacks h₁ h₂)
      (some ((secondLabel (h₁ := h₁) (h₂ := h₂)) h₂.tm.main))
      (h₁.tm.initialState, h₂.tm.initialState)
      none [] (bs.map h₂.inputAlphabet.invFun) =
    (secondEmbedding h₁ h₂).cfg (secondLabel (h₁ := h₁) (h₂ := h₂))
      none (h₁.tm.initialState, none)
      (emptyStacks h₁ h₂)
      (Turing.initList h₂.tm
        (bs.map h₂.inputAlphabet.invFun)) := by
  classical
  apply Lax218471Proofs.RoutineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl j =>
        simp [Turing.initList,
          Lax218471Proofs.Transfer.cfg,
          Lax218471Proofs.Transfer.data,
          Embedding.cfg, Embedding.liftStacks_outside,
          secondEmbedding, emptyStacks,
          workPort, secondInputPort]
    | inr j =>
        cases j with
        | inl j =>
            change Lax218471Proofs.Transfer.data (emptyStacks h₁ h₂)
              (workPort h₁ h₂) (secondInputPort h₁ h₂) []
                (bs.map h₂.inputAlphabet.invFun) (.inr (.inl j)) =
              (secondEmbedding h₁ h₂).liftStacks (emptyStacks h₁ h₂)
                (Turing.initList h₂.tm (bs.map h₂.inputAlphabet.invFun)).stk
                ((secondEmbedding h₁ h₂).stack j)
            rw [Embedding.liftStacks_apply]
            change _ = ((Turing.initList h₂.tm
              (bs.map h₂.inputAlphabet.invFun)).stk j).map id
            rw [List.map_id]
            by_cases hj : j = h₂.tm.k₀
            · subst j
              simp [Turing.initList, Lax218471Proofs.Transfer.data,
                emptyStacks, workPort, secondInputPort]
            · simp [Turing.initList, Lax218471Proofs.Transfer.data,
                emptyStacks, workPort, secondInputPort, hj]
        | inr _ =>
            simp [Turing.initList,
              Lax218471Proofs.Transfer.cfg,
              Lax218471Proofs.Transfer.data,
              Embedding.cfg, Embedding.liftStacks_outside,
              secondEmbedding, emptyStacks,
              workPort, secondInputPort]

private theorem second_output_boundary
    (h₁ : TM2ComputableAux αΓ βΓ)
    (h₂ : TM2ComputableAux βΓ γΓ)
    (zs : List (h₂.tm.Γ h₂.tm.k₁)) :
    (secondEmbedding h₁ h₂).cfg (secondLabel (h₁ := h₁) (h₂ := h₂))
      none (h₁.tm.initialState, none)
      (emptyStacks h₁ h₂)
      (Turing.haltList h₂.tm zs) =
    Turing.haltList (machine h₁ h₂) zs := by
  classical
  apply Lax218471Proofs.RoutineComposition.cfg_ext
  · rfl
  · rfl
  · funext k
    cases k with
    | inl j =>
        simp [Turing.haltList,
          Embedding.cfg, Embedding.liftStacks_outside,
          secondEmbedding, emptyStacks, machine]
    | inr j =>
        cases j with
        | inl j =>
            change (secondEmbedding h₁ h₂).liftStacks (emptyStacks h₁ h₂)
              (Turing.haltList h₂.tm zs).stk ((secondEmbedding h₁ h₂).stack j) =
                (Turing.haltList (machine h₁ h₂) zs).stk (.inr (.inl j))
            rw [Embedding.liftStacks_apply]
            change ((Turing.haltList h₂.tm zs).stk j).map id = _
            rw [List.map_id]
            by_cases hj : j = h₂.tm.k₁
            · subst j
              simp [Turing.haltList, machine]
            · simp [Turing.haltList, machine, hj]
        | inr _ =>
            simp [Turing.haltList,
              Embedding.cfg, Embedding.liftStacks_outside,
              secondEmbedding, emptyStacks, machine]


/-- Four exact runs with their actual per-input time bounds. This is the
shared physical proof for ordinary polynomial and pointwise composition. -/
theorem composed_run_exact
    (h₁ : TM2ComputableAux αΓ βΓ) (h₂ : TM2ComputableAux βΓ γΓ)
    (a : α) (t₁ t₂ : ℕ)
    (hOne : TM2OutputsInTime h₁.tm ((eα a).map h₁.inputAlphabet.invFun)
      (some ((eβ (f a)).map h₁.outputAlphabet.invFun)) t₁)
    (hTwo : TM2OutputsInTime h₂.tm ((eβ (f a)).map h₂.inputAlphabet.invFun)
      (some ((eγ (g (f a))).map h₂.outputAlphabet.invFun)) t₂) :
    ∃ n ≤ t₁+t₂+2*(eβ (f a)).length+2,
      Lax218471Proofs.Runs (machine h₁ h₂).step
        (Turing.initList (machine h₁ h₂) ((eα a).map h₁.inputAlphabet.invFun))
        (Turing.haltList (machine h₁ h₂) ((eγ (g (f a))).map h₂.outputAlphabet.invFun)) n := by
  classical
  let xs := (eα a).map h₁.inputAlphabet.invFun
  let bs := eβ (f a)
  let ys := bs.map h₁.outputAlphabet.invFun
  let zs := (eγ (g (f a))).map h₂.outputAlphabet.invFun
  let transfer := transferRegister h₁ h₂
  let base := emptyStacks h₁ h₂
  let midway := (ys.map h₁.outputAlphabet).reverse
  let c₁ := copyFirstLabel (h₁ := h₁) (h₂ := h₂)
  let c₂ := copySecondLabel (h₁ := h₁) (h₂ := h₂)
  have hone := hOne
  have htwo := hTwo
  have hfirst :
      Lax218471Proofs.Runs (machine h₁ h₂).step
        (Turing.initList (machine h₁ h₂) xs)
        (Lax218471Proofs.Transfer.cfg transfer
          (firstOutputPort h₁ h₂) (workPort h₁ h₂) base
          (some c₁)
          (h₁.tm.initialState, h₂.tm.initialState)
          none ys []) hone.steps := by
    rw [← source_input_boundary h₁ h₂ xs, ← source_output_boundary h₁ h₂ ys]
    have hr := (firstEmbedding h₁ h₂).runs
      (firstLabel (h₁ := h₁) (h₂ := h₂)) (some c₁)
      (h₂.tm.initialState, none) base
      h₁.tm.m (machine h₁ h₂).m
      (by intro l; rfl)
      (Lax218471Proofs.Runs.of_iterate hone.evals_in_steps)
    simpa [FinTM2.step, xs, ys, bs, c₁, base] using hr
  have hcopy₁ :
      Lax218471Proofs.Runs (machine h₁ h₂).step
        (Lax218471Proofs.Transfer.cfg transfer
          (firstOutputPort h₁ h₂) (workPort h₁ h₂) base
          (some c₁)
          (h₁.tm.initialState, h₂.tm.initialState)
          none ys [])
        (Lax218471Proofs.Transfer.cfg transfer
          (firstOutputPort h₁ h₂) (workPort h₁ h₂) base
          (some c₂)
          (h₁.tm.initialState, h₂.tm.initialState)
          none [] midway) (ys.length + 1) := by
    simpa [FinTM2.step, midway, c₁, c₂,
      transfer, base, Function.comp_def] using
      (Lax218471Proofs.Transfer.runs
        transfer (firstOutputPort h₁ h₂)
        (workPort h₁ h₂)
        (by simp [firstOutputPort, workPort])
        h₁.outputAlphabet id c₁ (some c₂)
        (machine h₁ h₂).m (by rfl) base
        (h₁.tm.initialState, h₂.tm.initialState)
        none ys [])
  have hmid :
      (midway.map h₂.inputAlphabet.invFun).reverse =
        bs.map h₂.inputAlphabet.invFun := by
    simpa [midway, ys] using middle_tape_exact h₁ h₂ bs
  have hcopy₂ :
      Lax218471Proofs.Runs (machine h₁ h₂).step
        (Lax218471Proofs.Transfer.cfg transfer
          (firstOutputPort h₁ h₂) (workPort h₁ h₂) base
          (some c₂)
          (h₁.tm.initialState, h₂.tm.initialState)
          none [] midway)
        ((secondEmbedding h₁ h₂).cfg (secondLabel (h₁ := h₁) (h₂ := h₂)) none
          (h₁.tm.initialState, none) base
          (Turing.initList h₂.tm
            (bs.map h₂.inputAlphabet.invFun)))
        (midway.length + 1) := by
    rw [copies_touch_same_boundary h₁ h₂ midway, ← second_input_boundary h₁ h₂ bs]
    have hr := Lax218471Proofs.Transfer.runs
      transfer (workPort h₁ h₂)
      (secondInputPort h₁ h₂)
      (by simp [workPort, secondInputPort])
      id h₂.inputAlphabet.invFun
      c₂ (some ((secondLabel (h₁ := h₁) (h₂ := h₂)) h₂.tm.main))
      (machine h₁ h₂).m (by rfl)
      base (h₁.tm.initialState, h₂.tm.initialState)
      none midway []
    simp only [Function.comp_def, id_eq, List.append_nil] at hr
    rw [hmid] at hr
    simpa only [FinTM2.step, transfer, base, c₂] using hr
  have hsecond :
      Lax218471Proofs.Runs (machine h₁ h₂).step
        ((secondEmbedding h₁ h₂).cfg (secondLabel (h₁ := h₁) (h₂ := h₂)) none
          (h₁.tm.initialState, none) base
          (Turing.initList h₂.tm
            (bs.map h₂.inputAlphabet.invFun)))
        (Turing.haltList (machine h₁ h₂) zs)
        htwo.steps := by
    rw [← second_output_boundary h₁ h₂ zs]
    have hr := (secondEmbedding h₁ h₂).runs
      (secondLabel (h₁ := h₁) (h₂ := h₂)) none
      (h₁.tm.initialState, none) base
      h₂.tm.m (machine h₁ h₂).m
      (by intro l; rfl)
      (Lax218471Proofs.Runs.of_iterate htwo.evals_in_steps)
    simpa [FinTM2.step, bs, zs, base] using hr
  have hsame : midway.length = bs.length := by simp [midway,ys]
  refine ⟨hone.steps+(ys.length+1)+(midway.length+1)+htwo.steps, ?_, ?_⟩
  · have hFirst:=hone.steps_le_m
    have hSecond:=htwo.steps_le_m
    have hys : ys.length = bs.length := by simp [ys]
    dsimp [bs] at hsame hys
    omega
  · simpa [xs,zs,List.length_map] using
      ((hfirst.trans hcopy₁).trans hcopy₂).trans hsecond

/-- A polynomial upper bound on the first machine's physical output tape. -/
private noncomputable def middleLengthPolynomial
    (h₁ : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  X + h₁.time * C
    (Lax218471Proofs.OutputBounds.machinePushBudget
      h₁.tm h₁.tm.k₁)

private noncomputable def compositionTimePolynomial
    (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : Polynomial ℕ :=
  h₁.time + C 2 * middleLengthPolynomial h₁ +
    h₂.time.comp (middleLengthPolynomial h₁) + C 2

private theorem middle_length_le_polynomial
    (h₁ : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤
      (middleLengthPolynomial h₁).eval (eα a).length := by
  let xs := (eα a).map h₁.inputAlphabet.invFun
  let ys := (eβ (f a)).map h₁.outputAlphabet.invFun
  have h := Lax218471Proofs.OutputBounds.output_length
    h₁.tm xs ys (h₁.time.eval (eα a).length)
    (h₁.outputsFun a)
  simpa [middleLengthPolynomial, xs, ys] using h

/-- The usual univariate polynomial conclusion reuses the same exact
four-phase run and only coarsens its two input-dependent time rulers. -/
private theorem composed_run
    (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g)
    (a : α) :
    ∃ n ≤ (compositionTimePolynomial h₁ h₂).eval (eα a).length,
      Lax218471Proofs.Runs (machine h₁.toTM2ComputableAux h₂.toTM2ComputableAux).step
        (Turing.initList (machine h₁.toTM2ComputableAux h₂.toTM2ComputableAux)
          ((eα a).map h₁.inputAlphabet.invFun))
        (Turing.haltList (machine h₁.toTM2ComputableAux h₂.toTM2ComputableAux)
          ((eγ (g (f a))).map h₂.outputAlphabet.invFun)) n := by
  obtain ⟨n,hn,hRun⟩:=composed_run_exact h₁.toTM2ComputableAux h₂.toTM2ComputableAux a
    (h₁.time.eval (eα a).length) (h₂.time.eval (eβ (f a)).length)
    (h₁.outputsFun a) (h₂.outputsFun (f a))
  have hLength:=middle_length_le_polynomial h₁ a
  have hSecond:=Lax218471Proofs.PolynomialBounds.eval_mono h₂.time hLength
  refine ⟨n,hn.trans ?_,hRun⟩
  simp only [compositionTimePolynomial,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_comp]
  omega

/-- The heterogeneous version of the pinned homogeneous composition
lemma, for a finite inhabited middle alphabet. -/
noncomputable def compose
    (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    TM2ComputableInPolyTime eα eγ (g ∘ f) where
  tm := machine h₁.toTM2ComputableAux h₂.toTM2ComputableAux
  inputAlphabet := h₁.inputAlphabet
  outputAlphabet := h₂.outputAlphabet
  time := compositionTimePolynomial h₁ h₂
  outputsFun := by
    intro a
    apply Classical.choice
    obtain ⟨n, hn, hr⟩ := composed_run h₁ h₂ a
    refine ⟨⟨⟨n, ?_⟩, hn⟩⟩
    change (fun c => c.bind
      (machine h₁.toTM2ComputableAux h₂.toTM2ComputableAux).step)^[n]
        (some (Turing.initList
          (machine h₁.toTM2ComputableAux h₂.toTM2ComputableAux)
          ((eα a).map h₁.inputAlphabet.invFun))) =
        some (Turing.haltList
          (machine h₁.toTM2ComputableAux h₂.toTM2ComputableAux)
          ((eγ (g (f a))).map h₂.outputAlphabet.invFun))
    exact Lax218471Proofs.Runs.iterate hr

theorem comp
    (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime
      eα eγ (g ∘ f)) :=
  ⟨compose h₁ h₂⟩


/-- The same concrete heterogeneous composition, preserving the finiteness
of every original and private transfer stack alphabet. -/
noncomputable def composeFinite
    (h₁ : FairDivision.Optimization.FiniteTM2.FiniteComputer eα eβ f)
    (h₂ : FairDivision.Optimization.FiniteTM2.FiniteComputer eβ eγ g) :
    FairDivision.Optimization.FiniteTM2.FiniteComputer eα eγ (g ∘ f) where
  toTM2ComputableInPolyTime := compose h₁.toTM2ComputableInPolyTime
    h₂.toTM2ComputableInPolyTime
  workingAlphabetFinite := by
    intro k
    change Fintype (glyph h₁.toTM2ComputableInPolyTime.toTM2ComputableAux
      h₂.toTM2ComputableInPolyTime.toTM2ComputableAux k)
    cases k with
    | inl k => exact h₁.workingAlphabetFinite k
    | inr k =>
        cases k with
        | inl k => exact h₂.workingAlphabetFinite k
        | inr _ =>
            change Fintype βΓ
            exact inferInstance

/-- Existential form of finite heterogeneous composition. -/
theorem finite_comp
    (h₁ : FairDivision.Optimization.FiniteTM2.FinitePolytime eα eβ f)
    (h₂ : FairDivision.Optimization.FiniteTM2.FinitePolytime eβ eγ g) :
    FairDivision.Optimization.FiniteTM2.FinitePolytime eα eγ (g ∘ f) := by
  obtain ⟨first⟩ := h₁
  obtain ⟨second⟩ := h₂
  exact ⟨composeFinite first second⟩

end FairDivision.Optimization.TM2HeterogeneousComposition
