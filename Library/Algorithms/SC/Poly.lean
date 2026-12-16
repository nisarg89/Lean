import Algorithms.SC.Classes
import Algorithms.SC.Retain

/-! Polynomial machine calls with relational postconditions. -/
noncomputable section
namespace SantaClaus

variable {X Y : Type} {enc : X → Word} {post : X → Word → Prop}

-- uses:
theorem Poly.map (h : Poly enc post) {q : X → Word → Prop}
    (step : ∀ x y, post x y → q x y) : Poly enc q := by
  obtain ⟨M, C, d, hM⟩ := h
  refine ⟨M, C, d, ?_⟩
  intro x
  obtain ⟨w, hw, hp⟩ := hM x
  exact ⟨w, hw, step _ _ hp⟩

-- uses:
theorem Poly.pull (h : Poly enc post) (f : Y → X) :
    Poly (fun y => enc (f y)) (fun y => post (f y)) := by
  obtain ⟨M, C, d, hM⟩ := h
  exact ⟨M, C, d, fun y => hM (f y)⟩

/-- The second machine receives exactly the unframed first output. -/
-- uses: Runs.comp Runs.length_le Runs.mono composedTimeBound
theorem Poly.bind (h : Poly enc post) {q : X → Word → Prop}
    (k : Poly (fun p : {p : X × Word // post p.1 p.2} => p.val.2)
      (fun p => q p.val.1)) : Poly enc q := by
  obtain ⟨M, C, d, hM⟩ := h
  obtain ⟨N, D, e, hN⟩ := k
  refine ⟨compose M N, 2*C+1+D*(C+1)^e, d+d*e, ?_⟩
  intro x
  obtain ⟨w, hw, hp⟩ := hM x
  obtain ⟨z, hz, hq⟩ := hN ⟨(x,w), hp⟩
  exact ⟨z, (hw.comp hz).mono (composedTimeBound C D _ _ d e hw.length_le), hq⟩

/-- Frame the input before the response, preserving its entire suffix. -/
-- uses: Runs.retain Runs.mono
theorem Poly.retain (h : Poly enc post) :
    Poly enc (fun x w => ∃ y, w = frame (enc x) ++ y ∧ post x y) := by
  obtain ⟨M, C, d, hM⟩ := h
  refine ⟨SantaClaus.retain M, 3+C, d+1, ?_⟩
  intro x
  obtain ⟨w, hw, hp⟩ := hM x
  refine ⟨_, hw.retain.mono ?_, w, rfl, hp⟩
  have hL : (1 : ℝ) ≤ (enc x).length + 1 := by simp
  have h₁ := pow_le_pow_right₀ hL (show 1 ≤ d+1 by omega)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show d ≤ d+1 by omega))
    (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
  rw [pow_one] at h₁
  push_cast
  linarith

private def skipProgram (M : Machine) : FiniteProgram (Option (Fin M.states)) (Fin (M.extra+1)) where
  input := 0
  start := none
  step q top := match q with
    | none => (if top 0 = none then none else some (some M.start), fun _ => .keep, none)
    | some s =>
      let a := M.step s top ()
      (a.1.map some, a.2)

def skipEmpty (M : Machine) := (skipProgram M).compile

-- uses: FiniteProgram.runs
theorem skipEmpty_nil (M : Machine) : Runs (skipEmpty M) [] [] 1 := by
  have h : Runs (skipEmpty M) [] [] (↑(1 : ℕ) : ℝ) :=
    (skipProgram M).runs (n := 1) (.step (.halt rfl))
  simpa using h

-- uses: FiniteProgram.runs Runs.mono
theorem Runs.skipEmpty {M : Machine} {x y : Word} {t : ℝ}
    (h : Runs M x y t) (hx : x ≠ []) : Runs (SantaClaus.skipEmpty M) x y (t+1) := by
  obtain ⟨n, hn, halt⟩ := h
  have sim {c : Config M} {j : ℕ}
      (endState : let d := (List.replicate j ()).foldl advance c
                  d.state = none ∧ d.revOut.reverse = y) :
      (skipProgram M).Done (c.state.map some) c.workStacks c.revOut y j := by
    induction j generalizing c with
    | zero =>
      rcases c with ⟨_|q, s, w⟩
      · exact .halt endState.2
      · exact False.elim (Option.some_ne_none q endState.1)
    | succ j ih =>
      rw [List.replicate_succ, List.foldl_cons] at endState
      have step := ih (c := advance c ()) endState
      rcases c with ⟨_|q, s, w⟩
      · cases step with
        | halt e => exact .halt e
      · exact .step step
  apply Runs.mono (t := (↑(n+1 : ℕ) : ℝ)) _ (by push_cast; linarith)
  apply (skipProgram M).runs
  apply FiniteProgram.Done.step
  cases x with
  | nil => contradiction
  | cons b x =>
    have s := sim (j := n) (c := ⟨some M.start, fun i => if i.val = 0 then b :: x else [], []⟩)
      halt
    have eq : (fun i : Fin (M.extra+1) => if i.val = 0 then b :: x else []) =
        (fun i : Fin (M.extra+1) => if i = 0 then b :: x else []) := by
      funext i
      simp only [Fin.ext_iff, Fin.val_zero]
    rw [eq] at s
    exact s

-- uses: Runs.skipEmpty skipEmpty_nil Runs.mono
theorem Poly.skipEmpty
    (h : Poly (fun x : {x : X // enc x ≠ []} => enc x.val) (fun x => post x.val)) :
    Poly enc (fun x w => if enc x = [] then w = [] else post x w) := by
  obtain ⟨M, A, d, hm⟩ := h
  refine ⟨SantaClaus.skipEmpty M, A+1, d, ?_⟩
  intro x
  have hp : (1 : ℝ) ≤ ((enc x).length + 1 : ℝ)^d := one_le_pow₀ (by simp)
  by_cases hx : enc x = []
  · refine ⟨[], ?_, by simp [hx]⟩
    apply Runs.mono (t := 1)
    · rw [hx]
      exact skipEmpty_nil _
    · push_cast
      exact one_le_mul_of_one_le_of_one_le (by simp) hp
  obtain ⟨w, hw, hq⟩ := hm ⟨x, hx⟩
  refine ⟨w, (hw.skipEmpty hx).mono ?_, by simpa [hx] using hq⟩
  push_cast
  rw [add_mul, one_mul]
  exact add_le_add le_rfl hp

end SantaClaus
