import SantaClaus.Hardness.PowerControl

/-! A rounded grouping count that buys the required gap within the stated SAT exponent. -/
noncomputable section
namespace SantaClaus.SATLogRates
open Filter Topology

def Fits (α : ℕ → ℝ) (f : ℕ → ℝ) (base : ℕ → ℕ) (p : ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ (∀ᶠ n : ℕ in atTop, 1 ≤ f n ∧ (n : ℝ) ≤ f n ^ 2) ∧
  ∀ B C : ℕ, 0 < C → ∃ D J K : ℕ, 1 ≤ D ∧ B ≤ D ∧ 1 ≤ J ∧
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ base n ∧ ∀ m : ℕ,
      (base n : ℝ)^p ≤ m → (m : ℝ) ≤ 2 * (base n : ℝ)^p →
      let t := m/J + 1
      let H := PowerControl.height D 3 n 1 t
      t ≤ n ∧ (H : ℝ) ≤ K * f n ∧ PowerControl.Enough α C t 3 H

end SantaClaus.SATLogRates
