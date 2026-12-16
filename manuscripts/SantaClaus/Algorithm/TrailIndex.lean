import SantaClaus.Algorithm.TrailShares

/-! The first recipient is the initial agent. The recipient of every
later good is the previous good's owner. Use positive labels for agents. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

variable {s : ExchangeInput} {i : Agent s} {gs : List (Good s)} {e : Option (Agent s)}

def previous {n : ℕ} (k : Fin n) : Fin n := ⟨k.val-1,by omega⟩

def preceding (s : ExchangeInput) (i : Agent s) (gs : List (Good s)) (k : Fin gs.length) :=
  if k.val = 0 then i.val+1 else (s.M (gs.get (previous k))).elim 0 fun j => j.val+1

def stepShare (s : ExchangeInput) (i : Agent s) (gs : List (Good s))
    (j : Agent s) (g : Good s) (k : Fin gs.length) : ℚ :=
  if preceding s i gs k = j.val+1 ∧ gs.get k = g then 1 else 0

theorem preceding_next {y : Good s} {l : Agent s} (h : s.M y = some l)
    (k : Fin gs.length) :
    preceding s i (y::gs) k.succ = preceding s l gs k := by
  rcases k with ⟨_|k,hk⟩
  · simp [preceding,previous,h]
  · simp [preceding,previous]

theorem routed.shares (h : routed s i gs e) (j : Agent s) (g : Good s) :
    trailShares s i gs j g = ∑ k, stepShare s i gs j g k := by
  induction gs generalizing i with
  | nil => simp [trailShares]
  | cons y gs ih =>
    rw [trailShares]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := gs.length) (stepShare s i (y::gs) j g)).symm
    have hh : stepShare s i (y::gs) j g 0 = if i = j ∧ y = g then 1 else 0 := by
      simp [stepShare,preceding,Fin.val_inj]
    rw [hh]
    rw [routed] at h
    cases hy : s.M y with
    | none =>
      rw [hy] at h
      have he : gs = [] := h.1
      simp [he,trailShares]
    | some l =>
      rw [hy] at h
      rw [Option.getD_some,ih (i := l) (bigTrail.routed (e := e) h)]
      have he (k : Fin gs.length) :
          stepShare s i (y :: gs) j g k.succ = stepShare s l gs j g k := by
        unfold stepShare
        rw [preceding_next hy]
        rfl
      simp only [he]

end SantaClaus
