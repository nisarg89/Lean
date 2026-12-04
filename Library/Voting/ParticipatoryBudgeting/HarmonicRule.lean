import Voting.ParticipatoryBudgeting.Clipping

/-! The ordinary harmonic entropy objective and its maximum-cost tie break. -/

namespace AdditamentPB

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {n m : ℕ}

noncomputable def entropyConstant : ℝ := 3 / (Real.pi ^ 2 - 6)

noncomputable def harmonicExtension (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + x))

noncomputable def residual (W : Finset ι) (u p : ι → ℝ) (s : ℝ) : ℝ :=
  clipRate W u p (1 + s)

noncomputable def harmonicUtility (W : Finset ι) (u p : ι → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / ((k : ℝ) + 1) - residual W u p k)

noncomputable def entropyGain (W : Finset ι) (u p : ι → ℝ) (v : ℝ) : ℝ :=
  ∑' k : ℕ, (residual W u p k - residual W u p (k + v))

abbrev OrdinaryPayments (E : Election n m) (W : Finset (Fin m)) :=
  PaymentSystem E (E.rate .hare) W (fun _ => 1)

namespace Election

noncomputable def totalHarmonic (E : Election n m) (W : Finset (Fin m))
    (p : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i, harmonicUtility W (E.utility i) (p i)

noncomputable def harmonicEntropy (E : Election n m) (W : Finset (Fin m)) : ℝ :=
  sSup (Set.range (fun P : OrdinaryPayments E W => E.totalHarmonic W P.payment))

noncomputable def harmonicScore (E : Election n m) (W : Finset (Fin m)) : ℝ :=
  E.harmonicEntropy W - E.rate .hare * E.costOf W

/-- The objective over all committees, including infeasible ones, has a maximum-cost tie break. -/
def HarmonicWinner (E : Election n m) (W : Finset (Fin m)) : Prop :=
  ∀ Z, E.harmonicScore Z ≤ E.harmonicScore W ∧
    (E.harmonicScore Z = E.harmonicScore W → E.costOf Z ≤ E.costOf W)

noncomputable def harmonicLevel (E : Election n m) (W : Finset (Fin m)) (i : Fin n) : ℝ :=
  max 1 (1 / (entropyConstant * E.value i W + E.favorite i W))

end Election

end AdditamentPB
