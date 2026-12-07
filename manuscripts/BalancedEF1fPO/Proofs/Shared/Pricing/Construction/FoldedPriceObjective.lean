import FairDivision.Computation.Optimization.Convexity.FoldedSquare
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQP

/-! The first price LP uses the original feasible dual variables, with a linear
folded approximation in each regularized coordinate. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.FoldedPriceObjective
open FairDivision.Optimization.FoldedSquare

structure Point (n m k : ℕ) where
  original : SpernerRationalQPPoint n m
  rowTrace : Fin n → Trace k
  priceTrace : Fin m → Trace k

def Feasible {n m k : ℕ} (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M : ℚ) (x : Point n m k) : Prop :=
  SpernerRationalQPFeasible v weight M x.original ∧
  (∀ i, Rows (x.rowTrace i) ∧ x.original.xi i = M * (2 * x.rowTrace i 0 - 1)) ∧
  (∀ g, Rows (x.priceTrace g) ∧ x.original.price g = M * (2 * x.priceTrace g 0 - 1))

def objective {n m k : ℕ} (M lam : ℚ) (x : Point n m k) : ℚ :=
  (∑ g, x.original.price g) +
  (∑ i, (((m / n : ℕ) : ℚ) * x.original.xi i + x.original.positiveXi i)) +
  lam * ((∑ i, scaled M (x.rowTrace i)) + ∑ g, scaled M (x.priceTrace g))

theorem objective_gap {n m k : ℕ} {v : Fin n → Fin m → ℚ} {weight : Fin n → ℚ}
    {M lam : ℚ} (hM : 0 < M) (hlam : 0 ≤ lam) {x : Point n m k}
    (hx : Feasible v weight M x) (hmin : ∀ z : Point n m k, Feasible v weight M z →
      objective M lam x ≤ objective M lam z) {y : SpernerRationalQPPoint n m}
    (hy : SpernerRationalQPFeasible v weight M y) :
    spernerRationalQPObjective lam x.original - spernerRationalQPObjective lam y ≤
      4 * lam * M ^ 2 * (n + m : ℚ) * (1 / 4 : ℚ)^k := by
  classical
  let e : ℚ := 4 * M ^ 2 * (1 / 4 : ℚ)^k
  choose tr htr hrow hrowCost using fun i => exists_scaled (k := k) hM (hy.2.1 i)
  choose tp htp hprice hpriceCost using fun g => exists_scaled (k := k) hM (hy.2.2.1 g)
  let z : Point n m k := ⟨y, tr, tp⟩
  have hz : Feasible v weight M z :=
    ⟨hy, fun i => ⟨htr i, hrow i⟩, fun g => ⟨htp g, hprice g⟩⟩
  have hlu : (∑ i, x.original.xi i ^ 2) ≤ ∑ i, scaled M (x.rowTrace i) :=
    Finset.sum_le_sum (fun i _ => scaled_lower (hx.2.1 i).1 (hx.2.1 i).2)
  have hlp : (∑ g, x.original.price g ^ 2) ≤ ∑ g, scaled M (x.priceTrace g) :=
    Finset.sum_le_sum (fun g _ => scaled_lower (hx.2.2 g).1 (hx.2.2 g).2)
  have huu : (∑ i, scaled M (tr i)) ≤ (∑ i, y.xi i ^ 2) + (n : ℚ) * e := by
    calc
      _ ≤ ∑ i, (y.xi i ^ 2 + e) := Finset.sum_le_sum (fun i _ => hrowCost i)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hup : (∑ g, scaled M (tp g)) ≤ (∑ g, y.price g ^ 2) + (m : ℚ) * e := by
    calc
      _ ≤ ∑ g, (y.price g ^ 2 + e) := Finset.sum_le_sum (fun g _ => hpriceCost g)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hlo := mul_le_mul_of_nonneg_left (add_le_add hlu hlp) hlam
  have hhi := mul_le_mul_of_nonneg_left (add_le_add huu hup) hlam
  have hm := hmin z hz
  dsimp only [objective, z] at hm
  dsimp only [e] at hhi
  unfold spernerRationalQPObjective
  linarith only [hlo, hhi, hm]

end FairDivision.FE.MixedManna.FoldedPriceObjective
