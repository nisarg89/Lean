import Algorithms.SC.FiniteProgram

/-! Binary leading-bit transducer with constant state space for each fixed window.
Each omitted block of B low bits contributes A zero bits to the output. -/
noncomputable section
namespace SantaClaus
private abbrev Window (n : ℕ) := {w : Word // w.length ≤ n}

private abbrev WindowState (A L D : ℕ) := (Window L × Fin (A+1)) ⊕ Window D

private def windowProgram (A B N D : ℕ) (hB : 0 < B)
    (T : Window (N+B) → Window D) : FiniteProgram (WindowState A (N+B) D) Unit where
  start := .inl (⟨[], Nat.zero_le _⟩, 0)
  input := ()
  step q top := match q with
    | .inr ⟨[], _⟩ => (none, fun _ => .keep, none)
    | .inr ⟨b :: w, h⟩ =>
      (some (.inr ⟨w, Nat.le_of_succ_le h⟩), fun _ => .keep, some b)
    | .inl (w, j) =>
      if hj : 0 < j.val then
        (some (.inl (w, ⟨j.val - 1, by omega⟩)), fun _ => .keep, some false)
      else match top () with
        | none => (some (.inr (T w)), fun _ => .keep, none)
        | some b =>
          if hw : w.val.length < N+B then
            (some (.inl (⟨w.val ++ [b], by simp; omega⟩, 0)), fun _ => .pop, none)
          else
            (some (.inl (⟨w.val.drop B ++ [b], by
              have := w.property
              simp
              omega⟩, ⟨A, Nat.lt_succ_self A⟩)), fun _ => .pop, none)

private theorem windowOutput (A B N D : ℕ) (hB : 0 < B) (T : Window (N+B) → Window D)
    (o : Window D) (r : Word) {t : ℕ} (ht : o.val.length < t) :
    (windowProgram A B N D hB T).Done (some (.inr o)) (fun _ => []) r (r.reverse ++ o.val) t := by
  obtain ⟨o, ho⟩ := o
  induction o generalizing r t with
  | nil =>
    cases t with
    | zero => simp at ht
    | succ t =>
      apply FiniteProgram.Done.step
      apply FiniteProgram.Done.halt
      simp [FiniteProgram.transition, windowProgram]
  | cons b o ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      apply FiniteProgram.Done.step
      have h := ih (b :: r) (Nat.le_of_succ_le ho) (t := t) (Nat.lt_of_succ_lt_succ ht)
      simpa [FiniteProgram.transition, windowProgram, StackAction.apply] using h

private theorem windowPadding (A B N D : ℕ) (hB : 0 < B) (T : Window (N+B) → Window D)
    (w : Window (N+B)) (s r y : Word) (j : Fin (A+1)) (t : ℕ)
    (h : (windowProgram A B N D hB T).Done (some (.inl (w, 0))) (fun _ => s)
      (List.replicate j.val false ++ r) y t) :
    (windowProgram A B N D hB T).Done (some (.inl (w, j))) (fun _ => s) r y (t+j.val) := by
  obtain ⟨j, hj⟩ := j
  induction j generalizing r with
  | zero => exact h
  | succ j ih =>
    apply FiniteProgram.Done.step
    have h' := ih (false :: r) (Nat.lt_of_succ_lt hj) (by
      simpa [List.replicate_succ'] using h)
    exact h'

private theorem windowScan (A B N D : ℕ) (hB : 0 < B) (T : Window (N+B) → Window D)
    (w : Window (N+B)) (s r : Word) (t : ℕ) (ht : (A+1)*s.length + D + 2 ≤ t) :
    ∃ (i : ℕ) (v : Window (N+B)),
      (0 < i → N < v.val.length) ∧
      v.val = (w.val ++ s).drop (B*i) ∧
      (windowProgram A B N D hB T).Done (some (.inl (w, 0))) (fun _ => s) r
        (r.reverse ++ List.replicate (A*i) false ++ (T v).val) t := by
  induction s generalizing w r t with
  | nil =>
    cases t with
    | zero => omega
    | succ t =>
      refine ⟨0, w, by simp, by simp, ?_⟩
      apply FiniteProgram.Done.step
      have h := windowOutput A B N D hB T (T w) r (t := t) (by
        have := (T w).property
        omega)
      simpa [FiniteProgram.transition, windowProgram, StackAction.apply] using h
  | cons b s ih =>
    rw [List.length_cons, Nat.mul_succ] at ht
    cases t with
    | zero => omega
    | succ t =>
      by_cases hw : w.val.length < N+B
      · let u : Window (N+B) := ⟨w.val ++ [b], by simp; omega⟩
        obtain ⟨i, v, hi, hv, hr⟩ := ih u r t (by omega)
        refine ⟨i, v, hi, by simpa [u] using hv, ?_⟩
        apply FiniteProgram.Done.step
        simpa [FiniteProgram.transition, windowProgram, StackAction.apply, hw, u] using hr
      · have hlen : w.val.length = N+B := le_antisymm w.property (le_of_not_gt hw)
        let u : Window (N+B) := ⟨w.val.drop B ++ [b], by simp [hlen]; omega⟩
        obtain ⟨i, v, hi, hv, hr⟩ :=
          ih u (List.replicate A false ++ r) (t-A) (by omega)
        refine ⟨i+1, v, ?_, ?_, ?_⟩
        · intro _
          rcases Nat.eq_zero_or_pos i with h | h
          · subst i
            simp [hv, u, hlen]
          · exact hi h
        · rw [show B*(i+1) = B+B*i by ring, ← List.drop_drop,
            List.drop_append_of_le_length (show B ≤ w.val.length by omega)]
          simpa [u] using hv
        · apply FiniteProgram.Done.step
          have h := windowPadding A B N D hB T u s r _ ⟨A, Nat.lt_succ_self A⟩ (t-A) hr
          have ht' : t-A+A = t := by omega
          rw [show A*(i+1) = A+A*i by ring, List.replicate_add]
          simpa [FiniteProgram.transition, windowProgram, StackAction.apply, hw, u, ht',
            List.append_assoc] using h


-- uses: FiniteProgram.runs Runs.mono
theorem leadingBits (A B N : ℕ) (hB : 0 < B) (T : Word → Word) :
    Poly id (fun (w : Word) y => ∃ i : ℕ,
      (0 < i → N < (w.drop (B*i)).length) ∧
      (w.drop (B*i)).length ≤ N + B ∧
      y = List.replicate (A*i) false ++ T (w.drop (B*i))) := by
  classical
  letI : Fintype (Window (N+B)) := (List.finite_length_le Bool (N+B)).fintype
  let D := Finset.univ.sup (fun v : Window (N+B) => (T v.val).length)
  letI : Fintype (Window D) := (List.finite_length_le Bool D).fintype
  let table : Window (N+B) → Window D := fun v =>
    ⟨T v.val, Finset.le_sup (f := fun u : Window (N+B) => (T u.val).length) (Finset.mem_univ v)⟩
  let P := windowProgram A B N D hB table
  refine ⟨P.compile, A+D+3, 1, ?_⟩
  intro w
  let t := (A+1)*w.length + D + 2
  obtain ⟨i, v, hi, hv, h⟩ := windowScan A B N D hB table ⟨[], Nat.zero_le _⟩ w [] t le_rfl
  change v.val = w.drop (B*i) at hv
  refine ⟨List.replicate (A*i) false ++ T v.val, ?_, i, ?_⟩
  · apply Runs.mono (t := (t : ℝ))
    · apply P.runs
      simpa [P, table, windowProgram] using h
    · simp only [t, id_eq, pow_one]
      push_cast
      nlinarith [show (0 : ℝ) ≤ D * (w.length : ℝ) by positivity]
  · rw [← hv]
    exact ⟨hi, v.property, rfl⟩

end SantaClaus
