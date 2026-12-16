import Algorithms.SC.FiniteProgram

/-! Copy a frame and at most one frame-length of the following input.
One counter token is pushed per header bit. After the delimiter, copy
three bits per token and one extra bit, halting early at end of input. -/
noncomputable section
namespace SantaClaus

private def clipStore {α : Type} (input count : α) : Bool → α
  | false => input
  | true => count

private def clipProgram : FiniteProgram (Fin 4) Bool where
  start := 0
  input := false
  step q top := match top false with
    | none => (none, clipStore .keep .keep, none)
    | some b => match q with
      | 0 => if b then (some 0, clipStore .pop (.push true), some b)
             else (some 1, clipStore .pop .keep, some b)
      | 1 => match top true with
        | none => (none, clipStore .pop .keep, some b)
        | some _ => (some 2, clipStore .pop .keep, some b)
      | 2 => (some 3, clipStore .pop .keep, some b)
      | _ => (some 1, clipStore .pop .pop, some b)

def clipFrame : Machine := clipProgram.compile

private theorem clipRead (n : ℕ) (u r : Word) :
    clipProgram.Done (some 1) (clipStore u (List.replicate n true)) r
      (r.reverse ++ u.take (3*n+1)) (3*n+1) := by
  induction n generalizing u r with
  | zero =>
    cases u with
    | nil => exact .step (.halt (by simp [FiniteProgram.transition, clipProgram, clipStore]))
    | cons b u => exact .step (.halt (by simp [FiniteProgram.transition, clipProgram, clipStore]))
  | succ n ih =>
    rw [show 3 * (n + 1) + 1 = 3*n + 1 + 1 + 1 + 1 by omega, List.replicate_succ]
    match u with
    | [] => exact .step (.halt (by simp [FiniteProgram.transition, clipProgram, clipStore]))
    | [b] => exact .step (.step (.halt (by simp [FiniteProgram.transition, clipProgram,
        clipStore, StackAction.apply])))
    | [b,c] => exact .step (.step (.step (.halt (by simp [FiniteProgram.transition,
        clipProgram, clipStore, StackAction.apply]))))
    | b :: c :: d :: u =>
      apply FiniteProgram.Done.step
      apply FiniteProgram.Done.step
      apply FiniteProgram.Done.step
      have hi := ih u (d :: c :: b :: r)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append] at hi
      convert hi using 1
      all_goals try rfl
      funext i
      cases i <;> rfl

private theorem clipHeader {u r y : Word} {t k : ℕ} (n : ℕ)
    (h : clipProgram.Done (some 1) (clipStore u (List.replicate (k+n) true))
      (false :: (List.replicate n true ++ r)) y t) :
    clipProgram.Done (some 0)
      (clipStore (List.replicate n true ++ false :: u) (List.replicate k true)) r y
      (t+1+n) := by
  induction n generalizing k r with
  | zero =>
    apply FiniteProgram.Done.step
    convert h using 1
    all_goals try rfl
    funext i
    cases i <;> rfl
  | succ n ih =>
    rw [List.replicate_succ]
    apply FiniteProgram.Done.step
    have hi := ih (k := k+1) (r := true :: r) (by
      rw [show k+1+n = k+(n+1) by omega]
      simpa only [List.replicate_succ' (n := n), List.append_assoc,
        List.singleton_append] using h)
    convert hi using 1
    all_goals try rfl
    funext i
    cases i <;> rfl

theorem clipFrame_runs (x y : Word) :
    Runs clipFrame (frame x ++ y) (frame x ++ y.take (frame x).length)
      (4 * (x.length : ℝ) + 2) := by
  have h := clipRead x.length (x ++ y) (false :: List.replicate x.length true)
  have hlen : (frame x).length = 2*x.length+1 := by simp [frame]; omega
  rw [List.take_append, List.take_of_length_le (by omega),
    show 3*x.length+1 - x.length = (frame x).length by omega] at h
  have ha := clipHeader (u := x ++ y) (r := []) (k := 0) (t := 3*x.length+1)
    (y := frame x ++ y.take (frame x).length) x.length (by simpa [frame] using h)
  apply Runs.mono (t := ((3*x.length+1+1+x.length : ℕ) : ℝ))
  · apply clipProgram.runs
    convert ha using 1
    all_goals try rfl
    funext i
    cases i <;> simp [clipProgram, clipStore, frame]
  · push_cast
    linarith

end SantaClaus
