import SantaClaus.Algorithm.OutsideCoin

/-! A single variable enters linearly into the scalar and pair recurrences. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (p : CoinPlan s) (v : History s) (i : Agent s)

theorem valueTree_average (u : History s) (k : ℕ) :
    CoinAverage (p v i) (fun t => valueTree T A (vary p v i t) u k) := by
  induction k generalizing u with
  | zero => exact localValue_average T A p v i u
  | succ k ih =>
    simp only [valueTree]
    refine (localValue_average T A p v i u).add
      (CoinAverage.total Finset.univ (fun j t => vary p v i t u j *
        valueTree T A (vary p v i t) (j :: u) k) ?_)
    intro j _
    apply (vary_average p v i u j).mul (ih (j :: u))
    by_cases hu : u = v
    · exact Or.inr (valueTree_constant T A p v i _ k (by rw [hu]; exact before_branch))
    · exact Or.inl fun t => by simp [vary,hu]

theorem loadTree_average (g : Good s) (u : History s) (k : ℕ) :
    PairAverage (p v i) (fun t => loadTree T A (vary p v i t) g u k) := by
  induction k generalizing u with
  | zero => exact FixedCoin.pairAverage fun _ => rfl
  | succ k ih =>
    let q (j : Agent s) (t : ℝ) :=
      keepMoment (vary p v i t u j) (loadTree T A (vary p v i t) g (j :: u) k)
    have hq (j : Agent s) : PairAverage (p v i) (q j) := by
      apply (ih (j :: u)).keep (vary_average p v i u j)
      by_cases hu : u = v
      · exact Or.inl (loadTree_constant T A p v i g _ k (by rw [hu]; exact before_branch))
      · exact Or.inr fun t => by simp [vary,hu]
    have hp := product_one_coin (PairAverage (p v i)) (fun _ h => h.pairAverage)
      (fun _ _ h g hh => h.mul g hh) Finset.univ q (fun j _ => hq j)
      (fun j _ l _ hjl => by
        by_cases hj : j :: u <:+ i :: v
        · exact Or.inr (keepTree_constant T A p v i g u l k
            fun hl => hjl (suffix_branch hj hl))
        · exact Or.inl (keepTree_constant T A p v i g u j k hj))
    simp only [loadTree]
    exact (FixedCoin.pairAverage fun _ => rfl).mul hp (.inl (fun _ => rfl))

theorem forest_average (x : Agent s → ℝ) (g : Good s) :
    PairAverage (p v i) (fun t => ∏ j, keepMoment (x j)
      (loadTree T A (vary p v i t) g [j] (s.h-1))) := by
  let q (j : Agent s) (t : ℝ) :=
    keepMoment (x j) (loadTree T A (vary p v i t) g [j] (s.h-1))
  have hq (j : Agent s) : PairAverage (p v i) (q j) :=
    (loadTree_average T A p v i g [j] (s.h-1)).keep
      (FixedCoin.average (f := fun _ => x j) (fun _ => rfl)) (.inr fun _ => rfl)
  have hc (j : Agent s) (hj : ¬ [j] <:+ v) : FixedCoin (q j) :=
    fun t => congrArg (keepMoment (x j))
      (loadTree_constant T A p v i g [j] (s.h-1) hj t)
  exact product_one_coin (PairAverage (p v i)) (fun _ h => h.pairAverage)
    (fun _ _ h g hh => h.mul g hh) Finset.univ q (fun j _ => hq j)
    (fun j _ l _ hjl => by
      by_cases hj : [j] <:+ v
      · exact Or.inr (hc l fun hl => hjl (suffix_branch hj hl))
      · exact Or.inl (hc j hj))

end SantaClaus
