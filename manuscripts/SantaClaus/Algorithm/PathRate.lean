import SantaClaus.Algorithm.PathSplit
import SantaClaus.Algorithm.NodeLiveness

/-! Keep normalized child units and one quarter of the local free-ending flow.
Each removed free good is excluded at its terminal. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s)
    (p : CoinPlan s) (K : Finset (Good s)) (u : History s)

def childRate (i : Agent s) : ℚ :=
  if p u i = 1 then ((T u).stop i)⁻¹ else 0

def freeRate (g : Good s) : ℚ :=
  if g ∈ K then 0 else (T u).mass⁻¹ / 4

def pathRate (σ : PathSplit.Cycle s) : ℚ :=
  match terminal σ with
  | some i => childRate T p u i
  | none => (σ.symm none).elim 0 (freeRate T K u)

theorem pathRate_split (σ : PathSplit.Cycle s) :
    pathRate T p K u σ =
      (∑ i, childRate T p u i * mark (terminal σ = some i)) +
      ∑ g, freeRate T K u g * mark (terminal σ = none ∧ σ.symm none = some g) := by
  unfold pathRate
  cases he : terminal σ with
  | some i => simp [mark, mul_ite]
  | none =>
    cases hv : σ.symm none <;> simp [mark,mul_ite]

theorem pathRate_active (σ : PathSplit.Cycle s) (h : pathRate T p K u σ ≠ 0) :
    σ none ≠ none ∧ ∀ i, terminal σ = some i → p u i = 1 := by
  constructor
  · intro he
    have hv : σ.symm none = none := by rw [σ.symm_apply_eq,he]
    exact h (by simp [pathRate,terminal,hv])
  · intro i hi
    by_contra hn
    exact h (by simp [pathRate,hi,childRate,hn])

variable {T u}

theorem pathRate_nonneg (h : Local u (T u)) (σ : PathSplit.Cycle s) :
    0 ≤ pathRate T p K u σ := by
  unfold pathRate
  have hm := h.mass
  cases he : terminal σ with
  | some i =>
    have hi := h.endAt i
    simp only [childRate]
    split <;> positivity
  | none =>
    cases hv : σ.symm none with
    | none => exact le_rfl
    | some g =>
      change 0 ≤ freeRate T K u g
      unfold freeRate
      split <;> positivity

theorem pathRate_deleted {l : Tape s} (ht : GreedyTrace (matrix (T u)) l)
    (σ : PathSplit.Cycle s) (hσ : Supported l σ) {g : Good s}
    (hg : g ∈ K) (hm : s.M g = none) (hp : g ∈ path σ) :
    pathRate T p K u σ = 0 := by
  have he := free_endpoint ht σ hσ hp hm
  simp [pathRate,terminal,he,hm,freeRate,hg]

end SantaClaus
