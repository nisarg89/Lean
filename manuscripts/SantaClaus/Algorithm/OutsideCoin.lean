import SantaClaus.Algorithm.CoinSchedule

/-! Subtree totals unaffected by changing a coin outside the subtree. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (p : CoinPlan s) (v : History s) (i : Agent s)

theorem valueTree_constant (u : History s) (k : ℕ) (h : ¬u <:+ v) :
    FixedCoin (fun t => valueTree T A (vary p v i t) u k) := by
  intro t
  induction k generalizing u with
  | zero =>
    exact localValue_constant T A p v i u (fun he => h (by rw [he])) t
  | succ k ih =>
    have hn : u ≠ v := fun he => h (by rw [he])
    simp only [valueTree]
    refine congrArg₂ (· + ·) (localValue_constant T A p v i u hn t)
      (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg₂ (· * ·) (by simp [vary,hn])
      (ih _ fun hs => h ((List.suffix_cons j u).trans hs))

theorem loadTree_constant (g : Good s) (u : History s) (k : ℕ) (h : ¬u <:+ v) :
    FixedCoin (fun t => loadTree T A (vary p v i t) g u k) := by
  intro t
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have hn : u ≠ v := fun he => h (by rw [he])
    simp only [loadTree]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_)
    exact congrArg₂ keepMoment (by simp [vary,hn])
      (ih _ fun hs => h ((List.suffix_cons j u).trans hs))

theorem keepTree_constant (g : Good s) (u : History s) (j : Agent s) (k : ℕ)
    (h : ¬j :: u <:+ i :: v) :
    FixedCoin (fun t => keepMoment (vary p v i t u j)
      (loadTree T A (vary p v i t) g (j :: u) k)) := by
  intro t
  have hn : ¬ (u = v ∧ j = i) := by
    rintro ⟨rfl,rfl⟩
    exact h (by simp)
  have he : ¬ (j :: u <:+ v) := fun hs => h (hs.trans (List.suffix_cons i v))
  exact congrArg₂ keepMoment (by simp [vary,hn]) (loadTree_constant T A p v i g _ k he t)

end SantaClaus
