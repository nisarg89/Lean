import SantaClaus.Algorithm.TracePaths

/-! The state after a prefix of an integral root trail keeps the current
agent and the goods already transferred. A terminal state is stationary. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {x : RootEdge s → ℚ}
  {i j : Agent s} {gs : List (Good s)}

def trailOwner (s : ExchangeInput) (i : Agent s) : List (Good s) → ℕ → Agent s
  | [], _ => i
  | _ :: _, 0 => i
  | g :: gs, k+1 => trailOwner s ((s.M g).getD i) gs k

def trailCode (s : ExchangeInput) (i : Agent s) (gs : List (Good s)) (k : ℕ) :=
  trailBits s (trailOwner s i gs k, gs.take k)

theorem trailOwner_zero (i : Agent s) (gs : List (Good s)) : trailOwner s i gs 0 = i := by
  cases gs <;> rfl

theorem trailOwner_next (i : Agent s) (gs : List (Good s)) (k : ℕ) :
    trailOwner s i gs (k+1) =
      match gs.drop k with
      | [] => trailOwner s i gs k
      | g :: _ => (s.M g).getD (trailOwner s i gs k) := by
  induction k generalizing i gs with
  | zero => cases gs <;> simp [trailOwner,trailOwner_zero]
  | succ k ih =>
    cases gs with
    | nil => rfl
    | cons g gs => exact ih _ _

theorem follows.again (h : follows x i gs j) (k : ℕ) :
    follows x (trailOwner s i gs k) (gs.drop k) j := by
  induction k generalizing i gs with
  | zero => simpa only [trailOwner_zero,List.drop_zero]
  | succ k ih =>
    cases gs with
    | nil => exact h
    | cons g gs =>
      obtain ⟨l,hm,ha⟩ := h.2
      rw [trailOwner,hm]
      exact ih ha

theorem trail_take_next (gs : List (Good s)) (k : ℕ) :
    gs.take (k+1) = gs.take k ++ (gs.drop k).take 1 := by
  induction k generalizing gs with
  | zero => simp
  | succ k ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      simpa only [List.take_succ_cons,List.drop_succ_cons,List.cons_append] using
        congrArg (List.cons g) (ih gs)

theorem follows.length (r : RoundedRoot T x) (h : Feasible T) (a : follows x i gs j) :
    gs.length ≤ s.I.m := by
  rw [←List.toFinset_card_of_nodup (a.nodup r h)]
  simpa [Good] using Finset.card_le_univ gs.toFinset

end SantaClaus
