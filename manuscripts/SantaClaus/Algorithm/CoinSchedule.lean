import SantaClaus.Algorithm.CoinAverage
import SantaClaus.Algorithm.ExpectedTree

/-! A single variable cannot lie in two different child subtrees. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput}

def vary (p : CoinPlan s) (v : History s) (i : Agent s) (t : ℝ) : CoinPlan s :=
  fun u j => if u = v ∧ j = i then t else p u j

theorem vary_restore (p : CoinPlan s) (v : History s) (i : Agent s) :
    vary p v i (p v i) = p := by
  funext u j
  unfold vary
  split
  · next h => rw [h.1,h.2]
  · rfl

theorem vary_average (p : CoinPlan s) (v : History s) (i : Agent s)
    (u : History s) (j : Agent s) :
    CoinAverage (p v i) (fun t => vary p v i t u j) := by
  by_cases h : u = v ∧ j = i <;> simp [CoinAverage,vary,h]; ring

theorem suffix_branch {u w : History s} {i j : Agent s} (hi : i :: u <:+ w)
    (hj : j :: u <:+ w) : i = j := by
  rw [List.suffix_iff_eq_drop] at hi hj
  simp only [List.length_cons] at hi hj
  exact (List.cons.inj (hi.trans hj.symm)).1

theorem before_branch {u : History s} {i : Agent s} :
    ¬ (i :: u <:+ u) := by
  intro h
  have hl := h.length_le
  simp only [List.length_cons] at hl
  omega

variable (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (p : CoinPlan s) (v : History s) (i : Agent s)

theorem coinValue_average (u : History s) (e : Agent s ⊕ Good s) :
    CoinAverage (p v i) (fun t => coinValue T A (vary p v i t) u e) := by
  cases e with
  | inl j =>
    exact (vary_average p v i u j).mul
      (FixedCoin.average (f := fun _ => (childValue T A u j : ℝ)) (fun _ => rfl))
      (.inr (fun _ => rfl))
  | inr g => exact FixedCoin.average fun _ => rfl

theorem coinValue_constant (u : History s) (e : Agent s ⊕ Good s)
    (h : u ≠ v ∨ e ≠ .inl i) :
    FixedCoin (fun t => coinValue T A (vary p v i t) u e) := by
  intro t
  cases e with
  | inl j =>
    have hn : ¬(u = v ∧ j = i) := by
      rintro ⟨rfl,rfl⟩
      simp at h
    simp [coinValue,vary,hn]
  | inr g => rfl

theorem localValue_average (u : History s) :
    CoinAverage (p v i) (fun t => localValue T A (vary p v i t) u) := by
  let q (e : Agent s ⊕ Good s) (t : ℝ) :=
    1 - lossSC s.I.n s.h * coinValue T A (vary p v i t) u e / 2
  have hq (e : Agent s ⊕ Good s) : CoinAverage (p v i) (q e) := by
    have he := coinValue_average T A p v i u e
    simp only [CoinAverage,q] at he ⊢
    rw [he]
    ring
  have hf (e : Agent s ⊕ Good s) (he : e ≠ .inl i) : FixedCoin (q e) := by
    intro t
    unfold q
    exact congrArg (fun w : ℝ => 1 - lossSC s.I.n s.h * w / 2)
      (coinValue_constant T A p v i u e (.inr he) t)
  have hp := product_one_coin (CoinAverage (p v i)) (fun _ h => h.average)
    (fun _ _ h g hh => h.mul g hh) Finset.univ q (fun e _ => hq e)
    (fun e _ f _ h => by
      by_cases he : e = .inl i
      · exact Or.inr (hf f fun h' => h (he.trans h'.symm))
      · exact Or.inl (hf e he))
  exact (hp.scale _).scale _

theorem localValue_constant (u : History s) (h : u ≠ v) :
    FixedCoin (fun t => localValue T A (vary p v i t) u) := by
  intro t
  have he : coinValue T A (vary p v i t) u = coinValue T A (vary p v i 0) u :=
    funext fun e => coinValue_constant T A p v i u e (.inl h) t
  simp only [localValue,he]

end SantaClaus
