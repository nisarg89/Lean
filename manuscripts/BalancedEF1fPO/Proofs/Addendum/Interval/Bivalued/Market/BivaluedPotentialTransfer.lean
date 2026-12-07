import OAI.Optimization.LinearProgramming.PriceGame.MarketPotentials
import Mathlib.Tactic

/-! Transfer of feasible row potentials across bounded integer-shift comparisons. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedPotentialTransfer

open Quiver
open OAI.Optimization.LinearProgramming.PriceGame.Market

variable {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, Fintype (i ⟶ j)]

/-- Row potentials with sign anchors at the donors and recipients, respectively. -/
def Supports (w : ∀ {i j : Fin n}, (i ⟶ j) → ℤ) (d r : Fin n → Prop)
    (s : Fin n → ℚ) (p : Fin n → ℝ) : Prop :=
  (∀ {i j : Fin n} (e : i ⟶ j), (w e : ℝ) ≤ p i - p j) ∧
  (∀ i, d i → p i ≤ s i) ∧ ∀ i, r i → (s i : ℝ) ≤ p i

/-- Integer arc lengths have magnitude at most one. The optimal-face terminal inequalities
use only comparisons of two intercepts shifted by at most the number of agents. -/
theorem transfer (w : ∀ {i j : Fin n}, (i ⟶ j) → ℤ)
    (hw : ∀ {i j : Fin n} (e : i ⟶ j), |w e| ≤ 1)
    (d r : Fin n → Prop) (s t : Fin n → ℚ)
    (translate : ∀ i j (k : ℤ), |k| ≤ n → s i + (k : ℚ) ≤ s j → t i + (k : ℚ) ≤ t j)
    (p : Fin n → ℝ) (hp : Supports w d r s p) :
    ∃ q : Fin n → ℝ, Supports w d r t q := by
  classical
  let v : ∀ {i j : Fin n}, (i ⟶ j) → ℚ := fun {_ _} e => (w e : ℚ)
  have walk {i j : Fin n} (q : Quiver.Path i j) : ((q.addWeight v : ℚ) : ℝ) ≤ p i - p j := by
    induction q with
    | nil => simp
    | @cons a b q e ih =>
      rw [Path.addWeight_cons, Rat.cast_add]
      have he : (v e : ℝ) ≤ p a - p b := by exact_mod_cast hp.1 e
      linarith
  have hc : Potentials.NonpositiveSimpleCircuits v := by
    intro i j path e _
    have h := walk (path.cons e)
    rw [sub_self] at h
    exact_mod_cast h
  let total := ∑ i, |t i|
  let terminal (j : Fin n) := if r j then t j else -total - (n : ℚ) - 1
  let q := Potentials.potential v terminal
  refine ⟨fun i => (q i : ℝ), ?_, ?_, ?_⟩
  · intro i j e
    have h := Potentials.arc_le_potential_sub v terminal hc e
    change ((w e : ℚ) : ℝ) ≤ ((q i : ℚ) : ℝ) - ((q j : ℚ) : ℝ)
    exact_mod_cast h
  · intro i di
    change (q i : ℝ) ≤ (t i : ℝ)
    suffices h : q i ≤ t i by exact_mod_cast h
    obtain ⟨j,path,hn,eq⟩ := Potentials.potential_attained v terminal hc i
    have length := hn.length_le_card
    rw [Path.vertices_length, Fintype.card_fin] at length
    have hwq : ∀ {a b : Fin n} (e : a ⟶ b), |v e| ≤ 1 := by
      intro a b e
      change |(w e : ℚ)| ≤ 1
      exact_mod_cast hw e
    have small := Potentials.abs_weight_le v 1 hwq path
    rw [mul_one] at small
    have bound : |path.addWeight v| ≤ (n : ℚ) := small.trans (by exact_mod_cast (show path.length ≤ n by omega))
    change Potentials.potential v terminal i ≤ _
    rw [eq]
    by_cases rj : r j
    · obtain ⟨k,hk⟩ := Potentials.weight_denominator v 1 (fun {a b} e => ⟨w e, one_mul _⟩) path
      rw [Nat.cast_one, one_mul] at hk
      have kbound : |k| ≤ (n : ℤ) := by rw [hk] at bound; exact_mod_cast bound
      have source : s j + (k : ℚ) ≤ s i := by
        have h := walk path
        rw [hk] at h
        have h₁ := hp.2.1 i di
        have h₂ := hp.2.2 j rj
        exact_mod_cast (show (s j : ℝ) + (k : ℝ) ≤ s i by push_cast at h; linarith)
      simpa only [terminal, if_pos rj, hk, add_comm] using translate j i k kbound source
    · have term : |t i| ≤ total := Finset.single_le_sum (s := Finset.univ)
        (fun j _ => abs_nonneg (t j)) (Finset.mem_univ i)
      have bot := neg_le_of_abs_le term
      have up := le_of_abs_le bound
      simp only [terminal, if_neg rj]
      linarith
  · intro i ri
    have h := Potentials.walk_score_le_potential v terminal hc (Quiver.Path.nil : Quiver.Path i i)
    simp only [Path.addWeight_nil, zero_add, terminal, if_pos ri] at h
    change (t i : ℝ) ≤ (q i : ℝ)
    exact_mod_cast h

end FairDivision.FE.MixedManna.Interval.BivaluedPotentialTransfer
