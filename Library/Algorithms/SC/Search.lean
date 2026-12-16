import Algorithms.SC.FiniteProgram

/-! Search successive integers with one deterministic transducer. The test receives a unary
index, a zero separator and the original word. Empty output requests the next trial.
Every nonempty output is passed through unchanged, including the singleton false bit. -/
noncomputable section
namespace SantaClaus

def searchInput (x : Word) (j : ℕ) : Word := List.replicate j true ++ false :: x

/-- A deadline is conditional on halting at all earlier trials and success at n. -/
def searchTime (L n : ℕ) (T : ℝ) : ℝ :=
  3 + (n : ℝ) * (3 * ((L : ℝ) + n + 1) + 2*T + 4)

private abbrev SearchTape (M : Machine) := Fin (M.extra + 1)
private abbrev SearchStacks (M : Machine) := Option (Option (SearchTape M))
private abbrev SearchState (M : Machine) := Fin 6 ⊕ Bool × Option (Fin M.states)

private def searchStore {M : Machine} (src tmp : Word) (work : SearchTape M → Word) :
    SearchStacks M → Word
  | none => src
  | some none => tmp
  | some (some i) => work i

private def searchLoad {M : Machine} (w : Word) : SearchTape M → Word :=
  fun i => if i = 0 then w else []

private def searchAct {M : Machine} (src tmp : StackAction)
    (work : SearchTape M → StackAction) : SearchStacks M → StackAction
  | none => src
  | some none => tmp
  | some (some i) => work i

private def searchProgram (M : Machine) : FiniteProgram (SearchState M) (SearchStacks M) where
  start := .inl 0
  input := none
  step q top := match q with
    | .inl 0 => (some (.inl 1), searchAct (.push false) .keep (fun _ => .keep), none)
    | .inl 1 => (some (.inl 2), searchAct (.push true) .keep (fun _ => .keep), none)
    | .inl 2 => (some (.inl 3), searchAct (.push true) .keep (fun _ => .keep), none)
    | .inl 3 => match top none with
      | none => (some (.inl 4), fun _ => .keep, none)
      | some b => (some (.inl 3), searchAct .pop (.push b) (fun _ => .keep), none)
    | .inl 4 => match top (some none) with
      | none => (some (.inr (false, some M.start)), fun _ => .keep, none)
      | some b => (some (.inl 4), searchAct (.push b) .pop
          (fun i => if i = 0 then .push b else .keep), none)
    | .inl 5 =>
      if ∀ i, top (some (some i)) = none then
        (some (.inl 3), searchAct (.push true) .keep (fun _ => .keep), none)
      else (some (.inl 5), searchAct .keep .keep (fun _ => .pop), none)
    | .inr (emitted, some s) =>
      let a := M.step s (fun i => top (some (some i))) ()
      (some (.inr (emitted || a.2.2.isSome, a.1)), searchAct .keep .keep a.2.1, a.2.2)
    | .inr (true, none) => (none, fun _ => .keep, none)
    | .inr (false, none) => (some (.inl 5), fun _ => .keep, none)

def sequentialSearch (M : Machine) : Machine := (searchProgram M).compile

variable {M : Machine}

private def restarting (M : Machine) (u y : Word) (t : ℕ) : Prop :=
  (searchProgram M).Done (some (.inl 3)) (searchStore u [] (fun _ => [])) [] y t

private def searchTerminal (c : Config M) (z : Word) (t : ℕ) : Prop :=
  let d := (List.replicate t ()).foldl advance c
  d.state = none ∧ d.revOut.reverse = z

-- uses:
theorem FiniteProgram.Done.weaken {Q K : Type} {P : FiniteProgram Q K}
    {q s r w t u} (h : P.Done q s r w t) (hle : t ≤ u) : P.Done q s r w u := by
  induction h generalizing u with
  | halt eq => exact .halt eq
  | step _ ih =>
    cases u with
    | zero => omega
    | succ u => exact .step (ih (Nat.le_of_succ_le_succ hle))

private theorem searchRestore {x v y : Word} {t : ℕ}
    (h : (searchProgram M).Done (some (.inr (false, some M.start)))
      (searchStore (v.reverse ++ x) [] (searchLoad (v.reverse ++ x))) [] y t) :
    (searchProgram M).Done (some (.inl 4)) (searchStore x v (searchLoad x)) [] y
      (t + 1 + v.length) := by
  induction v generalizing x with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at h
    exact .step h
  | cons b v ih =>
    apply FiniteProgram.Done.step
    have hh := ih (x := b :: x) (by simpa using h)
    simp only [FiniteProgram.transition, searchProgram, searchStore, List.head?_cons]
    convert hh using 1
    all_goals try rfl
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    · by_cases hi : i = 0 <;> simp [searchStore, searchLoad, searchAct, hi, StackAction.apply]

private theorem searchReverse {x v y : Word} {t : ℕ}
    (h : (searchProgram M).Done (some (.inl 4))
      (searchStore [] (x.reverse ++ v) (fun _ => [])) [] y t) :
    (searchProgram M).Done (some (.inl 3)) (searchStore x v (fun _ => [])) [] y
      (t + 1 + x.length) := by
  induction x generalizing v with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at h
    exact .step h
  | cons b x ih =>
    apply FiniteProgram.Done.step
    have hh := ih (v := b :: v) (by simpa using h)
    convert hh using 1
    all_goals try rfl
    funext i
    rcases i with _|(_|i) <;> rfl

private theorem searchHalted {r z : Word} {s : SearchTape M → Word} {t : ℕ}
    (h : searchTerminal (M := M) ⟨none, s, r⟩ z t) : r.reverse = z := by
  induction t with
  | zero => exact h.2
  | succ t ih =>
    unfold searchTerminal at h
    rw [List.replicate_succ, List.foldl_cons] at h
    exact ih h

private theorem searchClear {u y : Word} {R d : ℕ} {s : SearchTape M → Word}
    (hs : ∀ i, (s i).length ≤ d) (h : restarting M (true :: u) y R) :
    (searchProgram M).Done (some (.inl 5)) (searchStore u [] s) [] y (R+d+1) := by
  induction d generalizing s with
  | zero =>
    have hs' : s = fun _ => [] := by
      funext i
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hs i))
    subst s
    apply FiniteProgram.Done.step
    unfold restarting at h
    simp only [FiniteProgram.transition, searchProgram, searchStore, List.head?_nil,
      implies_true, ite_true] at h ⊢
    convert h using 1
    all_goals try rfl
    funext i
    rcases i with _|(_|i) <;> rfl
  | succ d ih =>
    by_cases hempty : ∀ i, (s i).head? = none
    · have hs' : s = fun _ => [] := by
        funext i
        exact List.head?_eq_none_iff.mp (hempty i)
      exact (ih (s := s) (by simp [hs'])).weaken (by omega)
    apply FiniteProgram.Done.step
    have hh := ih (s := fun i => (s i).tail) (by
      intro i
      have := hs i
      simp only [List.length_tail]
      omega)
    simp only [FiniteProgram.transition, searchProgram, searchStore, hempty, ite_false] at hh ⊢
    convert hh using 1
    all_goals try rfl
    funext i
    rcases i with _|(_|i) <;> rfl

private theorem searchSimulate {u y z : Word} {t d R : ℕ} {c : Config M}
    (h : searchTerminal c z t) (hs : ∀ i, (c.workStacks i).length ≤ d)
    (skip : z = [] → restarting M (true :: u) y R) (keep : z ≠ [] → z = y) :
    (searchProgram M).Done (some (.inr (!c.revOut.isEmpty, c.state)))
      (searchStore u [] c.workStacks) c.revOut y (R + d + 2*t + 2) := by
  have done (s : SearchTape M → Word) (r : Word) (l d' : ℕ)
      (hr : r.reverse = z) (hbound : ∀ i, (s i).length ≤ d') :
      (searchProgram M).Done (some (.inr (!r.isEmpty, none)))
        (searchStore u [] s) r y (R + d' + 2*l + 2) := by
    cases r with
    | nil =>
      have he : z = [] := hr.symm
      apply FiniteProgram.Done.step
      exact (searchClear hbound (skip he)).weaken (by omega)
    | cons b r =>
      have hne : z ≠ [] := by rw [← hr]; simp
      apply FiniteProgram.Done.step
      exact .halt (hr.trans (keep hne))
  induction t generalizing c d with
  | zero =>
    rcases c with ⟨_|q, s, r⟩
    · exact done s r 0 d h.2 hs
    · exact False.elim (Option.some_ne_none q h.1)
  | succ t ih =>
    rcases c with ⟨_|q, s, r⟩
    · exact done s r (t+1) d (searchHalted h) hs
    · let a := M.step q (fun i => (s i).head?) ()
      let c' := advance (M := M) ⟨some q, s, r⟩ ()
      have hnext : searchTerminal c' z t := by
        unfold searchTerminal at h
        rw [List.replicate_succ, List.foldl_cons] at h
        exact h
      have hbound : ∀ i, (c'.workStacks i).length ≤ d+1 := by
        intro i
        change ((a.2.1 i).apply (s i)).length ≤ d+1
        have hi : (s i).length ≤ d := hs i
        cases a.2.1 i <;> simp [StackAction.apply] <;> omega
      have hh := ih hnext hbound
      rw [show R + d + 2*(t+1) + 2 = R + (d+1) + 2*t + 2 + 1 by omega]
      apply FiniteProgram.Done.step
      simp only [FiniteProgram.transition, searchProgram, searchStore, c', advance] at hh ⊢
      convert hh using 1
      · cases (M.step q (fun i => (s i).head?) ()).2.2 <;> simp
      · funext i
        rcases i with _|(_|i) <;> rfl

private theorem searchTrial {u y z : Word} {T : ℝ} {R : ℕ}
    (h : Runs M u z T)
    (skip : z = [] → restarting M (true :: u) y R) (keep : z ≠ [] → z = y) :
    restarting M u y (R + (3*u.length + 2*⌊T⌋₊ + 4)) := by
  obtain ⟨t, ht, hout⟩ := h
  let c : Config M := ⟨some M.start, searchLoad u, []⟩
  have hh : searchTerminal c z t := by
    have hi : searchLoad (M := M) u = fun i => if i.val = 0 then u else [] := by
      funext i
      simp only [searchLoad, Fin.ext_iff, Fin.val_zero]
    simpa only [c, searchTerminal, execute, hi] using hout
  have hlen : ∀ i, (c.workStacks i).length ≤ u.length := by
    intro i
    simp [c, searchLoad]
    split <;> simp
  have hs := searchSimulate hh hlen skip keep
  have hr := searchRestore (M := M) (v := u.reverse) (x := []) (y := y)
    (t := R + u.length + 2*t + 2) (by simpa [c] using hs)
  have hempty : searchLoad (M := M) [] = fun _ => [] := by
    funext i
    simp [searchLoad]
  have hrev := searchReverse (M := M) (x := u) (v := []) (y := y)
    (t := R + u.length + 2*t + 2 + 1 + u.length) (by simpa [hempty] using hr)
  apply hrev.weaken
  have ht' := Nat.le_floor ht
  omega

private theorem searchBlock {x y : Word} {T : ℝ} {k : ℕ} (l : ℕ) (hy : y ≠ [])
    (before : ∀ j, k ≤ j → j < k+l → Runs M (searchInput x j) [] T)
    (last : Runs M (searchInput x (k+l)) y T) :
    restarting M (searchInput x k) y
      ((l+1) * (3*(x.length+(k+l)+1) + 2*⌊T⌋₊ + 4)) := by
  have len (j : ℕ) : (searchInput x j).length = x.length+j+1 := by
    simp [searchInput]
    omega
  induction l generalizing k with
  | zero =>
    have h := searchTrial (R := 0) (y := y) last
      (fun he => (hy he).elim) (fun _ => rfl)
    simpa [len] using h
  | succ l ih =>
    have he : k+1+l = k+(l+1) := by omega
    have hnext := ih (k := k+1)
      (fun j hj hlt => before j (by omega) (by omega)) (by rwa [he])
    rw [he] at hnext
    have hu : searchInput x (k+1) = true :: searchInput x k := by
      simp [searchInput, List.replicate_succ]
    rw [hu] at hnext
    have h := searchTrial (before k le_rfl (by omega))
      (fun _ => hnext) (fun hne => (hne rfl).elim)
    apply FiniteProgram.Done.weaken h
    rw [Nat.succ_mul (l+1), len]
    omega

-- uses: FiniteProgram.runs Runs.mono Runs.pos FiniteProgram.Done.weaken
theorem sequentialSearch_runs {x y : Word} {T : ℝ} {n : ℕ} (hn : 2 ≤ n) (hy : y ≠ [])
    (before : ∀ j : ℕ, 2 ≤ j → j < n → Runs M (searchInput x j) [] T)
    (last : Runs M (searchInput x n) y T) :
    Runs (sequentialSearch M) x y (searchTime x.length n T) := by
  have he : 2+(n-2) = n := by omega
  have h := searchBlock (M := M) (x := x) (T := T) (k := 2) (n-2) hy
    (fun j hj hj' => before j hj (by omega)) (by rwa [he])
  rw [he] at h
  let cost := 3*(x.length+n+1) + 2*⌊T⌋₊ + 4
  apply Runs.mono (t := (((n-2+1)*cost+3 : ℕ) : ℝ))
  · apply (searchProgram M).runs
    apply FiniteProgram.Done.step
    apply FiniteProgram.Done.step
    apply FiniteProgram.Done.step
    unfold restarting at h
    convert h using 1
    all_goals try rfl
    funext i
    rcases i with _|(_|i) <;> rfl
  · have hT := last.pos.le
    have hc : (cost : ℝ) ≤ 3*((x.length : ℝ)+n+1)+2*T+4 := by
      unfold cost
      push_cast
      linarith [Nat.floor_le hT]
    have hn' : ((n-2+1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast show n-2+1 ≤ n by omega
    unfold searchTime
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_comm]
    exact add_le_add (le_refl _) (mul_le_mul hn' hc (by positivity) (by positivity))

end SantaClaus
