import Algorithms.SC.FiniteProgram

/-! Calling a stream machine while retaining its argument. The output consists
of one complete frame of the argument and then the original unmodified output,
including when either word is empty. This adds exactly three linear passes. -/
noncomputable section
namespace SantaClaus

private abbrev RTape (M : Machine) := Fin (M.extra + 1)
private abbrev RStore (M : Machine) := Option (Option (RTape M))
private abbrev RPhase (M : Machine) := Fin 3 ⊕ Fin M.states

private def retainedStacks {M : Machine} (tmp copy : Word) (s : RTape M → Word) :
    RStore M → Word
  | none => tmp
  | some none => copy
  | some (some i) => s i

private def retainedInput {M : Machine} (x : Word) : RTape M → Word :=
  fun i => if i = 0 then x else []

private def retainedAction {M : Machine} (tmp copy : StackAction) (s : RTape M → StackAction) :
    RStore M → StackAction
  | none => tmp
  | some none => copy
  | some (some i) => s i

private def retainProgram (M : Machine) : FiniteProgram (RPhase M) (RStore M) where
  input := some (some 0)
  start := .inl 0
  step q top := match q with
    | .inl 0 => match top (some (some 0)) with
      | none => (some (.inl 1), fun _ => .keep, some false)
      | some b => (some (.inl 0), retainedAction (.push b) .keep
          (fun i => if i = 0 then .pop else .keep), some true)
    | .inl 1 => match top none with
      | none => (some (.inl 2), fun _ => .keep, none)
      | some b => (some (.inl 1), retainedAction .pop (.push b)
          (fun i => if i = 0 then .push b else .keep), none)
    | .inl 2 => match top (some none) with
      | none => (some (.inr M.start), fun _ => .keep, none)
      | some b => (some (.inl 2), retainedAction .keep .pop (fun _ => .keep), some b)
    | .inr q =>
      let a := M.step q (fun i => top (some (some i))) ()
      (a.1.map Sum.inr, retainedAction .keep .keep a.2.1, a.2.2)

def retain (M : Machine) : Machine := (retainProgram M).compile

variable {M : Machine}

private theorem retainSimulate (r : Word) {c : Config M} {y : Word} {t : ℕ}
    (h : let d := (List.replicate t ()).foldl advance c
         d.state = none ∧ d.revOut.reverse = y) :
    (retainProgram M).Done (c.state.map Sum.inr) (retainedStacks [] [] c.workStacks)
      (c.revOut ++ r) (r.reverse ++ y) t := by
  induction t generalizing c with
  | zero =>
    rcases c with ⟨_|q, s, w⟩
    · apply FiniteProgram.Done.halt
      have he : w.reverse = y := h.2
      change (w ++ r).reverse = r.reverse ++ y
      rw [List.reverse_append, he]
    · exact False.elim (Option.some_ne_none q h.1)
  | succ t ih =>
    rw [List.replicate_succ, List.foldl_cons] at h
    have hh := ih (c := advance c ()) h
    rcases c with ⟨_|q, s, w⟩
    · cases hh with
      | halt hz => exact .halt hz
    · apply FiniteProgram.Done.step
      simp only [advance, FiniteProgram.transition, retainProgram, retainedStacks,
        List.append_assoc] at hh ⊢
      convert hh using 1
      funext i
      rcases i with _|(_|i) <;> rfl

private theorem retainEmit {s : RTape M → Word} {x r y : Word} {t : ℕ}
    (h : (retainProgram M).Done (some (.inr M.start))
      (retainedStacks [] [] s) (x.reverse ++ r) y t) :
    (retainProgram M).Done (some (.inl 2)) (retainedStacks [] x s) r y (t+1+x.length) := by
  induction x generalizing r with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at h
    exact .step h
  | cons b x ih =>
    apply FiniteProgram.Done.step
    have hh := ih (r := b :: r) (by simpa using h)
    convert hh using 1
    all_goals try rfl
    funext i
    rcases i with _|(_|i) <;> rfl

private theorem retainRestore {x v r y : Word} {t : ℕ}
    (h : (retainProgram M).Done (some (.inl 2))
      (retainedStacks [] (v.reverse ++ x) (retainedInput (v.reverse ++ x))) r y t) :
    (retainProgram M).Done (some (.inl 1))
      (retainedStacks v x (retainedInput x)) r y (t+1+v.length) := by
  induction v generalizing x with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at h
    exact .step h
  | cons b v ih =>
    apply FiniteProgram.Done.step
    have hh := ih (x := b :: x) (by simpa using h)
    simp only [FiniteProgram.transition, retainProgram, retainedStacks, List.head?_cons] at hh ⊢
    convert hh using 1
    all_goals try rfl
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    · by_cases hi : i = 0 <;> simp [retainedStacks, retainedInput, retainedAction, hi, StackAction.apply]

private theorem retainCopy {x v r y : Word} {t : ℕ}
    (h : (retainProgram M).Done (some (.inl 1))
      (retainedStacks (x.reverse ++ v) [] (retainedInput []))
      (false :: (List.replicate x.length true ++ r)) y t) :
    (retainProgram M).Done (some (.inl 0))
      (retainedStacks v [] (retainedInput x)) r y (t+1+x.length) := by
  induction x generalizing v r with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil, List.replicate_zero] at h
    apply FiniteProgram.Done.step
    exact h
  | cons b x ih =>
    apply FiniteProgram.Done.step
    have hh := ih (v := b :: v) (r := true :: r) (by simpa [List.replicate_succ'] using h)
    simp only [FiniteProgram.transition, retainProgram, retainedStacks, retainedInput,
      List.head?_cons, ↓reduceIte] at hh ⊢
    convert hh using 1
    all_goals try rfl
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    · by_cases hi : i = 0 <;> simp [retainedStacks, retainedInput, retainedAction, hi, StackAction.apply]

-- uses: FiniteProgram.runs Runs.mono
theorem Runs.retain {x y : Word} {T : ℝ} (h : Runs M x y T) :
    Runs (SantaClaus.retain M) x (frame x ++ y) (3*(x.length : ℝ)+3+T) := by
  obtain ⟨t, ht, hr⟩ := h
  have hi : retainedInput (M := M) x = fun i => if i.val = 0 then x else [] := by
    funext i
    simp only [retainedInput, Fin.ext_iff, Fin.val_zero]
  let c : Config M := ⟨some M.start, retainedInput x, []⟩
  have hs := retainSimulate (c := c) (t := t) (y := y) (frame x).reverse
    (by simpa only [c, hi, execute] using hr)
  have he := retainEmit (M := M) (s := retainedInput x) (x := x)
    (r := false :: List.replicate x.length true) (y := frame x ++ y) (t := t)
    (by simpa [c, frame] using hs)
  have hd := retainRestore (M := M) (x := []) (v := x.reverse)
    (r := false :: List.replicate x.length true) (y := frame x ++ y) (t := t+1+x.length)
    (by simpa using he)
  have hc := retainCopy (M := M) (x := x) (v := []) (r := []) (y := frame x ++ y)
    (t := t+1+x.length+1+x.length) (by simpa using hd)
  apply Runs.mono (t := ((t+1+x.length+1+x.length+1+x.length : ℕ) : ℝ))
  · apply (retainProgram M).runs
    have hinit : (fun i => if i = (retainProgram M).input then x else []) =
        retainedStacks (M := M) [] [] (retainedInput x) := by
      funext i
      rcases i with _|(_|i) <;> simp [retainProgram, retainedStacks, retainedInput]
    rw [hinit]
    exact hc
  · push_cast
    linarith

end SantaClaus
