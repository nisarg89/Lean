import Lax218471Proofs.Call

set_option backward.isDefEq.respectTransparency false

namespace Lax218471Proofs.Call

open Turing Lax218471.Subroutine RoutineComposition

variable {K A σ : Type} [DecidableEq K] [Fintype A] [Inhabited A]

def combined (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ)
    (l : Option (Label m)) (c : m.tm.Cfg) :
    TM2.Cfg (Alphabet (K := K) m) (Label m) (Control (σ := σ) m) where
  l := l
  var := (s.state, (c.var, none))
  stk := fun
    | .inl k => s.stk k
    | .inr (.inl _) => []
    | .inr (.inr k) => c.stk k

theorem embedding_cfg (m : TM2ComputableAux A A) (s : Store (fun _ : K => A) σ)
    (c : m.tm.Cfg) :
    (embedding m).cfg Sum.inr (some (.inl .outputReverse)) (s.state, none) (base m s) c =
      combined m s (c.l.elim (some (.inl .outputReverse)) (fun l => some (.inr l))) c := by
  apply cfg_ext
  · rfl
  · rfl
  · apply Embedding.liftStacks_eq
    · intro k
      change c.stk k = (c.stk k).map id
      simp
    · intro j hj
      cases j with
      | inl k => rfl
      | inr w =>
          cases w with
          | inl u => rfl
          | inr k => exact False.elim (hj k rfl)

theorem load_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (xs : List (m.tm.Γ m.tm.k₀)) :
    loadCfg m port s (some (.inr m.tm.main)) [] xs =
      combined m (clear port s) (some (.inr m.tm.main)) (initList m.tm xs) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k => simp [loadCfg, Transfer.cfg, Transfer.data, base, combined]
    | inr w =>
        cases w with
        | inl u => cases u; simp [loadCfg, Transfer.cfg, Transfer.data, base, combined]
        | inr k =>
            by_cases h : k = m.tm.k₀
            · subst k; simp [loadCfg, Transfer.cfg, Transfer.data, base, combined, initList]
            · simp [loadCfg, Transfer.cfg, Transfer.data, base, combined, initList, h]

theorem unload_eq (m : TM2ComputableAux A A) (port : K) (s : Store (fun _ : K => A) σ)
    (ys : List (m.tm.Γ m.tm.k₁)) :
    unloadCfg m port s (some (.inl .outputReverse)) ys [] =
      combined m (clear port s) (some (.inl .outputReverse)) (haltList m.tm ys) := by
  apply cfg_ext
  · rfl
  · rfl
  · funext j
    cases j with
    | inl k => simp [unloadCfg, Transfer.cfg, Transfer.data, base, combined]
    | inr w =>
        cases w with
        | inl u => cases u; simp [unloadCfg, Transfer.cfg, Transfer.data, base, combined]
        | inr k =>
            by_cases h : k = m.tm.k₁
            · subst k; simp [unloadCfg, Transfer.cfg, Transfer.data, base, combined, haltList]
            · simp [unloadCfg, Transfer.cfg, Transfer.data, base, combined, haltList, h]

theorem callee_runs (m : TM2ComputableAux A A) (port : K)
    (s : Store (fun _ : K => A) σ) (xs : List (m.tm.Γ m.tm.k₀))
    (ys : List (m.tm.Γ m.tm.k₁)) (n : ℕ)
    (h : Runs m.tm.step (initList m.tm xs) (haltList m.tm ys) n) :
    Runs (TM2.step (code m port))
      (loadCfg m port s (some (.inr m.tm.main)) [] xs)
      (unloadCfg m port s (some (.inl .outputReverse)) ys []) n := by
  have hh := (embedding m).runs Sum.inr (some (.inl .outputReverse))
    (s.state, none) (base m (clear port s)) m.tm.m (code m port) (fun _ => rfl) h
  have he : s.state = (clear port s).state := rfl
  rw [he, embedding_cfg, embedding_cfg] at hh
  rw [load_eq, unload_eq]
  exact hh

/-- A call uses the callee's exact run plus four linear transfers. Every
other caller stack and the caller's finite state are preserved. -/
theorem executes (m : TM2ComputableAux A A) (port : K)
    (s : Store (fun _ : K => A) σ) (ys : List A) (n : ℕ)
    (h : Runs m.tm.step (initList m.tm ((s.stk port).map m.inputAlphabet.symm))
      (haltList m.tm (ys.map m.outputAlphabet.symm)) n) :
    (routine m port).Executes s ⟨s.state, Function.update s.stk port ys⟩
      (n + 2 * (s.stk port).length + 2 * ys.length + 4) := by
  have h₁ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inl port) (.inr (.inl ())) (by simp)
    id id (.inl .inputReverse) (some (.inl .inputRestore)) (code m port) rfl
    (base m s) (s.state, m.tm.initialState) none (s.stk port) []
  change Runs (TM2.step (code m port))
    (inputCfg m port s (some (.inl .inputReverse)) (s.stk port) [])
    (inputCfg m port s (some (.inl .inputRestore)) []
      (((s.stk port).map (id ∘ id)).reverse ++ ([] : List A))) ((s.stk port).length + 1) at h₁
  simp only [Function.comp_id, List.map_id, List.append_nil, input_join] at h₁
  have h₂ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inl ())) (.inr (.inr m.tm.k₀)) (by simp)
    id m.inputAlphabet.symm (.inl .inputRestore) (some (.inr m.tm.main)) (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none (s.stk port).reverse []
  change Runs (TM2.step (code m port))
    (loadCfg m port s (some (.inl .inputRestore)) (s.stk port).reverse [])
    (loadCfg m port s (some (.inr m.tm.main)) []
      ((((s.stk port).reverse).map (m.inputAlphabet.symm ∘ id)).reverse ++ ([] : List (m.tm.Γ m.tm.k₀))))
    ((s.stk port).reverse.length + 1) at h₂
  simp only [Function.comp_id, List.map_reverse, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h₂
  have h₃ := callee_runs m port s _ _ n h
  have h₄ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inr m.tm.k₁)) (.inr (.inl ())) (by simp)
    m.outputAlphabet id (.inl .outputReverse) (some (.inl .outputRestore)) (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none (ys.map m.outputAlphabet.symm) []
  change Runs (TM2.step (code m port))
    (unloadCfg m port s (some (.inl .outputReverse)) (ys.map m.outputAlphabet.symm) [])
    (unloadCfg m port s (some (.inl .outputRestore)) []
      (((ys.map m.outputAlphabet.symm).map (id ∘ m.outputAlphabet)).reverse ++ ([] : List A)))
    ((ys.map m.outputAlphabet.symm).length + 1) at h₄
  simp only [Function.id_comp, List.map_map, Equiv.apply_symm_apply, Function.comp_def,
    List.map_id_fun, List.append_nil, List.length_map, output_join] at h₄
  have h₅ := Transfer.runs (Δ := Alphabet (K := K) m) (register m) (.inr (.inl ())) (.inl port) (by simp)
    id id (.inl .outputRestore) none (code m port) rfl
    (base m (clear port s)) (s.state, m.tm.initialState) none ys.reverse []
  change Runs (TM2.step (code m port))
    (outputCfg m port s (some (.inl .outputRestore)) ys.reverse [])
    (outputCfg m port s none [] ((ys.reverse.map (id ∘ id)).reverse ++ ([] : List A)))
    (ys.reverse.length + 1) at h₅
  simp only [Function.comp_id, List.map_id, List.reverse_reverse, List.append_nil,
    List.length_reverse, return_eq] at h₅
  have hh := h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  rw [← entry_eq] at hh
  have htime : (s.stk port).length + 1 + ((s.stk port).length + 1 +
      (n + (ys.length + 1 + (ys.length + 1)))) =
      n + 2 * (s.stk port).length + 2 * ys.length + 4 := by omega
  rw [htime] at hh
  exact hh.iterate

end Lax218471Proofs.Call
