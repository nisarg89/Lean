import Algorithms.SC.FiniteProgram

/-! Deterministic composition with one buffer transfer per intermediate bit.
In the first phase the left summand runs while its stream is redirected to
the buffer. In the middle phase the buffer is reversed into the second
machine's input stack. Only the last phase writes to the output. -/
noncomputable section
namespace SantaClaus

private abbrev TapeId (M : Machine) := Fin (M.extra + 1)
private abbrev StackPair (M N : Machine) := TapeId M ⊕ Option (TapeId N)
private abbrev Phase (M N : Machine) := Fin M.states ⊕ Option (Fin N.states)

private def leftPhase {M N : Machine} : Option (Fin M.states) → Phase M N
  | some q => .inl q
  | none => .inr none

private def redirect : Option Bool → StackAction
  | some b => .push b
  | none => .keep

private def pipeline (M N : Machine) : FiniteProgram (Phase M N) (StackPair M N) where
  start := .inl M.start
  input := .inl 0
  step
    | .inl q, top =>
      let a := M.step q (fun i => top (.inl i)) ()
      (some (leftPhase a.1), fun
        | .inl i => a.2.1 i
        | .inr none => redirect a.2.2
        | .inr (some _) => .keep, none)
    | .inr none, top =>
      match top (.inr none) with
      | none => (some (.inr (some N.start)), fun _ => .keep, none)
      | some b =>
        (some (.inr none), fun
          | .inr none => .pop
          | .inr (some i) => if i = 0 then .push b else .keep
          | .inl _ => .keep, none)
    | .inr (some q), top =>
      let a := N.step q (fun i => top (.inr (some i))) ()
      (a.1.map (fun q' => .inr (some q')), fun
        | .inr (some i) => a.2.1 i
        | _ => .keep, a.2.2)

def compose (M N : Machine) : Machine := (pipeline M N).compile

private def joined {M N : Machine} (l : TapeId M → Word) (b : Word)
    (r : TapeId N → Word) : StackPair M N → Word
  | .inl i => l i
  | .inr none => b
  | .inr (some i) => r i

private def loaded {N : Machine} (x : Word) : TapeId N → Word :=
  fun i => if i = 0 then x else []

private def terminal {N : Machine} (d : Config N) (w : Word) (t : ℕ) : Prop :=
  let c := (List.replicate t ()).foldl advance d
  c.state = none ∧ c.revOut.reverse = w

variable {M N : Machine}

private theorem terminal_halt {r w : Word} {s : TapeId N → Word} {t : ℕ}
    (h : terminal (N := N) ⟨none, s, r⟩ w t) : r.reverse = w := by
  induction t with
  | zero => exact h.2
  | succ t ih =>
    unfold terminal at h
    rw [List.replicate_succ, List.foldl_cons] at h
    exact ih h

private theorem terminal_step {d : Config N} {w : Word} {t : ℕ}
    (h : terminal d w (t+1)) : terminal (advance d ()) w t := by
  unfold terminal at *
  rw [List.replicate_succ, List.foldl_cons] at h
  exact h

private theorem last_phase (l : TapeId M → Word) {d : Config N} {w : Word} {t : ℕ}
    (h : terminal d w t) :
    (pipeline M N).Done (d.state.map fun q => .inr (some q))
      (joined l [] d.workStacks) d.revOut w t := by
  induction t generalizing d with
  | zero =>
    rcases d with ⟨_|q, s, r⟩
    · exact .halt h.2
    · exact False.elim (Option.some_ne_none q h.1)
  | succ t ih =>
    rcases d with ⟨_|q, s, r⟩
    · exact .halt (terminal_halt h)
    · apply FiniteProgram.Done.step
      have hx := ih (terminal_step h)
      simp only [advance, FiniteProgram.transition, pipeline, joined, leftPhase] at hx ⊢
      convert hx using 1 <;> try rfl
      funext i
      rcases i with _|(_|_) <;> rfl

private theorem transfer (l : TapeId M → Word) (b y : Word) {w : Word} {t : ℕ}
    (h : terminal (N := N) ⟨some N.start, loaded (b.reverse ++ y), []⟩ w t) :
    (pipeline M N).Done (some (.inr none))
      (joined l b (loaded y)) [] w (t + 1 + b.length) := by
  induction b generalizing y with
  | nil =>
    apply FiniteProgram.Done.step
    exact last_phase l h
  | cons x b ih =>
    apply FiniteProgram.Done.step
    have hx := ih (x :: y) (by simpa using h)
    simp only [FiniteProgram.transition, pipeline, joined, List.head?_cons] at hx ⊢
    convert hx using 1 <;> try rfl
    funext i
    rcases i with _|(_|j)
    · rfl
    · rfl
    · by_cases hj : j = 0 <;> simp [joined, loaded, hj, StackAction.apply]

private theorem first_phase {d : Config M} {b w : Word} {m n : ℕ}
    (h : terminal d b m)
    (k : terminal (N := N) ⟨some N.start, loaded b, []⟩ w n) :
    (pipeline M N).Done (some (leftPhase d.state))
      (joined d.workStacks d.revOut (fun _ => [])) [] w (n + 1 + b.length + m) := by
  induction m generalizing d with
  | zero =>
    rcases d with ⟨_|q, s, r⟩
    · have he := terminal_halt h
      subst b
      have hz : (loaded (N := N) []) = (fun _ => []) := by funext i; simp [loaded]
      simpa [hz, leftPhase] using
        (transfer (M := M) (N := N) s r [] (w := w) (t := n) (by simpa using k))
    · exact False.elim (Option.some_ne_none q h.1)
  | succ m ih =>
    rcases d with ⟨_|q, s, r⟩
    · have hx := ih (terminal_step h)
      have more {Q K : Type} {P : FiniteProgram Q K} {q s v w t} (p : P.Done q s v w t) :
          P.Done q s v w (t+1) := by
        induction p with
        | halt e => exact .halt e
        | step _ hi => exact .step hi
      exact more hx
    · apply FiniteProgram.Done.step
      have hx := ih (terminal_step h)
      simp only [advance, FiniteProgram.transition, pipeline, joined, leftPhase] at hx ⊢
      convert hx using 1 <;> try rfl
      funext i
      rcases i with _|(_|_)
      · rfl
      · cases (M.step q (fun i => (s i).head?) ()).2.2 <;> rfl
      · rfl

theorem Runs.comp {a b c : Word} {t u : ℝ}
    (h : Runs M a b t) (k : Runs N b c u) :
    Runs (compose M N) a c (t + b.length + 1 + u) := by
  obtain ⟨m, hm, hx⟩ := h
  obtain ⟨n, hn, hy⟩ := k
  have p : terminal (N := M) ⟨some M.start, loaded a, []⟩ b m := by
    unfold loaded
    simpa only [terminal, execute, Fin.ext_iff, Fin.val_zero] using hx
  have q : terminal (N := N) ⟨some N.start, loaded b, []⟩ c n := by
    unfold loaded
    simpa only [terminal, execute, Fin.ext_iff, Fin.val_zero] using hy
  have e : (fun i => if i = (pipeline M N).input then a else []) =
      joined (M := M) (N := N) (loaded a) [] (fun _ => []) := by
    funext i
    rcases i with _|(_|_) <;> simp [pipeline, joined, loaded]
  apply Runs.mono (t := ((n + 1 + b.length + m : ℕ) : ℝ))
  · apply (pipeline M N).runs
    rw [e]
    exact first_phase p q
  · push_cast
    linarith

end SantaClaus
