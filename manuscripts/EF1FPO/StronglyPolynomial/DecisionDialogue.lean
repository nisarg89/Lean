import EF1FPO.StronglyPolynomial.StrictRecorder

/-! A proof-level deterministic flow with the strict tests as its only
observations of the positive probe. Fuel bounds every flow, including oracle
answers a positive rational probe cannot realize. -/

set_option autoImplicit false

namespace EF1FPO.V5StrictRecorder.Dialogue

inductive Step (State Result : Type) where
  | done (value : Result)
  | advance (state : State)
  | ask (root : ℚ) (next : Bool → State)

structure Report (Result : Type) where
  answers : List (ℚ × Bool)
  result : Option Result

def run {State Result : Type} (step : State → Step State Result) (test : ℚ → Bool) :
    ℕ → State → Report Result
  | 0, _ => ⟨[],none⟩
  | fuel+1, s =>
    match step s with
    | .done a => ⟨[],some a⟩
    | .advance t => run step test fuel t
    | .ask r next =>
      let answer := test r
      let rest := run step test fuel (next answer)
      ⟨(r,answer)::rest.answers,rest.result⟩

def probe (q : ℚ) (root : ℚ) : Bool := decide (root < q)

def answers {State Result : Type} (step : State → Step State Result) (fuel : ℕ) (start : State) (q : ℚ) :
    List (ℚ × Bool) := (run step (probe q) fuel start).answers

theorem next_root {State Result : Type} (step : State → Step State Result) (test other : ℚ → Bool)
    (fuel : ℕ) (s : State) (k : ℕ)
    (h : (run step test fuel s).answers.take k = (run step other fuel s).answers.take k) :
    ((run step test fuel s).answers[k]?).map Prod.fst =
      ((run step other fuel s).answers[k]?).map Prod.fst := by
  induction fuel generalizing s k with
  | zero => rfl
  | succ f ih =>
    cases hs : step s with
    | done a => simp [run,hs]
    | advance t => simpa only [run,hs] using ih t k (by simpa only [run,hs] using h)
    | ask r next =>
      cases k with
      | zero => simp [run,hs]
      | succ k =>
        have eq : test r = other r ∧
            (run step test f (next (test r))).answers.take k =
              (run step other f (next (other r))).answers.take k := by
          simpa [run,hs] using h
        have rest := ih (next (test r)) k (by simpa only [← eq.1] using eq.2)
        simpa [run,hs,← eq.1] using rest

theorem terminal {State Result : Type} (step : State → Step State Result) (test other : ℚ → Bool)
    (fuel : ℕ) (s : State) (h : (run step test fuel s).answers = (run step other fuel s).answers) :
    (run step test fuel s).result = (run step other fuel s).result := by
  induction fuel generalizing s with
  | zero => rfl
  | succ f ih =>
    cases hs : step s with
    | done _ => simp [run,hs]
    | advance t => simpa only [run,hs] using ih t (by simpa only [run,hs] using h)
    | ask r next =>
      have eq : test r = other r ∧
          (run step test f (next (test r))).answers =
            (run step other f (next (other r))).answers := by
        simpa [run,hs] using h
      have rest := ih (next (test r)) (by simpa only [← eq.1] using eq.2)
      simpa only [run,hs,← eq.1] using rest

theorem length {State Result : Type} (step : State → Step State Result) (test : ℚ → Bool)
    (fuel : ℕ) (s : State) : (run step test fuel s).answers.length ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ f ih =>
    cases hs : step s with
    | done a => simp [run,hs]
    | advance t => simpa [run,hs] using (ih t).trans (Nat.le_succ f)
    | ask r next => simpa [run,hs] using Nat.succ_le_succ (ih (next (test r)))

theorem compared {State Result : Type} (step : State → Step State Result) (test : ℚ → Bool)
    (fuel : ℕ) (s : State) (r : ℚ) (b : Bool)
    (h : (r,b) ∈ (run step test fuel s).answers) : b = test r := by
  induction fuel generalizing s with
  | zero => simp [run] at h
  | succ f ih =>
    cases hs : step s with
    | done a => simp [run,hs] at h
    | advance t => exact ih t (by simpa only [run,hs] using h)
    | ask rt next =>
      simp only [run,hs,List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨eq,hb⟩ | rest
      · exact hb.trans (congrArg test eq.symm)
      · exact ih _ rest

theorem chronology {State : Type} (step : State → Step State Bool) (fuel : ℕ) (s : State)
    (H : ℕ) (verdict : ℚ → Bool)
    (result : ∀ q, 0 < q → (run step (probe q) fuel s).result = some (verdict q))
    (sizes : ∀ q, 0 < q → ∀ r b, (r,b) ∈ answers step fuel s q → 0 < r ∧ V5RamSize.Height H r) :
    Chronology (answers step fuel s) verdict fuel H := by
  refine ⟨fun q _ => length step (probe q) fuel s,?_,?_,?_⟩
  · intro q hq r b h
    have hw := sizes q hq r b h
    exact ⟨hw.1,hw.2,compared step (probe q) fuel s r b h⟩
  · intro q q' _ _ k h
    exact next_root step (probe q) (probe q') fuel s k h
  · intro q q' hq hq' h
    have outcomes := terminal step (probe q) (probe q') fuel s h
    exact Option.some.inj ((result q hq).symm.trans (outcomes.trans (result q' hq')))

end EF1FPO.V5StrictRecorder.Dialogue
