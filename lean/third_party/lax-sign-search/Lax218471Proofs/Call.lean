import Lax218471Proofs.Transfer
import Mathlib.Tactic.DeriveFintype

set_option backward.isDefEq.respectTransparency false

namespace Lax218471Proofs.Call

open Turing Lax218471.Subroutine RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype A] [Inhabited A]

inductive Phase | inputReverse | inputRestore | outputReverse | outputRestore
  deriving DecidableEq, Fintype

abbrev Work (m : TM2ComputableAux A A) := Unit ⊕ m.tm.K
abbrev Alphabet (m : TM2ComputableAux A A) : K ⊕ Work m → Type :=
  Sum.elim (fun _ => A) (Sum.elim (fun _ => A) m.tm.Γ)
abbrev Control (m : TM2ComputableAux A A) := σ × (m.tm.σ × Option A)
abbrev Label (m : TM2ComputableAux A A) := Phase ⊕ m.tm.Λ

def register (m : TM2ComputableAux A A) : Control (σ := σ) m ≃ (σ × m.tm.σ) × Option A :=
  (Equiv.prodAssoc σ m.tm.σ (Option A)).symm

def embedding (m : TM2ComputableAux A A) :
    Embedding m.tm.Γ (Alphabet (K := K) m) m.tm.σ (Control (σ := σ) m) (σ × Option A) where
  stack := ⟨fun k => .inr (.inr k), by intro a b h; simpa using h⟩
  symbol _ := Equiv.refl _
  state :=
    { toFun := fun v => (v.2.1, (v.1, v.2.2))
      invFun := fun v => (v.2.1, (v.1, v.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def code (m : TM2ComputableAux A A) (port : K) :
    Label m → TM2.Stmt (Alphabet (K := K) m) (Label m) (Control (σ := σ) m)
  | .inl .inputReverse => Transfer.stmt (register m) (.inl port) (.inr (.inl ()))
      id id (.inl .inputReverse) (some (.inl .inputRestore))
  | .inl .inputRestore => Transfer.stmt (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀))
      id m.inputAlphabet.symm (.inl .inputRestore) (some (.inr m.tm.main))
  | .inl .outputReverse => Transfer.stmt (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ()))
      m.outputAlphabet id (.inl .outputReverse) (some (.inl .outputRestore))
  | .inl .outputRestore => Transfer.stmt (register m) (.inr (.inl ())) (.inl port)
      id id (.inl .outputRestore) none
  | .inr l => (embedding m).stmt Sum.inr (some (.inl .outputReverse)) (m.tm.m l)

def routine (m : TM2ComputableAux A A) (port : K) : Routine (fun _ : K => A) σ := by
  letI := m.tm.kFin
  letI := m.tm.σFin
  letI := m.tm.ΛFin
  exact
    { W := Work m
      Δ := Sum.elim (fun _ => A) m.tm.Γ
      τ := m.tm.σ × Option A
      initial := (m.tm.initialState, none)
      Label := Label m
      entry := .inl .inputReverse
      code := code m port }

def base (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ) :
    ∀ j, List (Alphabet (K := K) m j)
  | .inl k => s.stk k
  | .inr _ => []

def clear (port : K) (s : Store (fun _ : K => A) σ) : Store (fun _ : K => A) σ :=
  ⟨s.state, Function.update s.stk port []⟩

def inputCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs ys : List A) : TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inl port) (.inr (.inl ())) (base m s)
    l (s.state, m.tm.initialState) none xs ys

def loadCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs : List A) (ys : List (m.tm.Γ m.tm.k₀)) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

def unloadCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs : List (m.tm.Γ m.tm.k₁)) (ys : List A) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

def outputCfg (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (xs ys : List A) : TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) :=
  Transfer.cfg (register m) (.inr (.inl ())) (.inl port) (base m (clear port s))
    l (s.state, m.tm.initialState) none xs ys

theorem entry_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ) :
    (routine m port).boundary (some (routine m port).entry) s =
      inputCfg m port s (some (.inl .inputReverse)) (s.stk port) [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = port
        · subst k; simp [Routine.boundary, inputCfg, Transfer.cfg, Transfer.data, base, routine]
        · simp [Routine.boundary, inputCfg, Transfer.cfg, Transfer.data, base, routine, h]
    | inr w => cases w <;> simp [Routine.boundary, inputCfg, Transfer.cfg, Transfer.data, base, routine]

theorem input_join (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List A) :
    inputCfg m port s (some (.inl .inputRestore)) [] xs =
      loadCfg m port s (some (.inl .inputRestore)) xs [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = port
        · subst k; simp [inputCfg, loadCfg, Transfer.cfg, Transfer.data, base, clear]
        · simp [inputCfg, loadCfg, Transfer.cfg, Transfer.data, base, clear, h]
    | inr w =>
        cases w with
        | inl u => cases u; simp [inputCfg, loadCfg, Transfer.cfg, Transfer.data, base]
        | inr k =>
            by_cases h : k = m.tm.k₀
            · subst k; simp [inputCfg, loadCfg, Transfer.cfg, Transfer.data, base]
            · simp [inputCfg, loadCfg, Transfer.cfg, Transfer.data, base, h]

theorem output_join (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List A) :
    unloadCfg m port s (some (.inl .outputRestore)) [] xs =
      outputCfg m port s (some (.inl .outputRestore)) xs [] := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = port
        · subst k; simp [unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base, clear]
        · simp [unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base, clear, h]
    | inr w =>
        cases w with
        | inl u => cases u; simp [unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base]
        | inr k =>
            by_cases h : k = m.tm.k₁
            · subst k; simp [unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base]
            · simp [unloadCfg, outputCfg, Transfer.cfg, Transfer.data, base, h]

theorem return_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (ys : List A) :
    outputCfg m port s none [] ys =
      (routine m port).boundary none ⟨s.state, Function.update s.stk port ys⟩ := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k =>
        by_cases h : k = port
        · subst k; simp [outputCfg, Transfer.cfg, Transfer.data, base, clear, Routine.boundary, routine]
        · simp [outputCfg, Transfer.cfg, Transfer.data, base, clear, Routine.boundary, routine, h]
    | inr w => cases w <;> simp [outputCfg, Transfer.cfg, Transfer.data, base, Routine.boundary, routine]

end Lax218471Proofs.Call
