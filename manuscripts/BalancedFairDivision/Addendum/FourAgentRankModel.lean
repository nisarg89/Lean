import BalancedFairDivision.Addendum.FourAgentStockTransport
import BalancedFairDivision.Addendum.Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! The two-band projection model and equal halves of the augmented item stocks. -/

set_option autoImplicit false
open scoped BigOperators

noncomputable section

namespace FairDivision.BF.Addendum.FourAgentRankModel

open FourAgentStockTransport

abbrev Plane := ℝ × ℝ
abbrev Circle := AddCircle (1 : ℝ)
abbrev Binary (m : ℕ) := Fin 2 → Finset (Fin m)
abbrev Keys (m : ℕ) := Option (Fin m)
abbrev ParentCylinder := Circle × Circle × unitInterval

noncomputable def direction (u : Circle) : Plane :=
  let angle : Real.Angle :=
    AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity) u
  (angle.cos, angle.sin)

def halfTurn (u : Circle) : Circle := u + ((1 / 2 : ℝ) : Circle)

def projection (dir point : Plane) : ℝ := dir.1 * point.1 + dir.2 * point.2

def lowerCurve (x : ℝ) : Plane := (x, -x ^ 2)
def upperCurve (x : ℝ) : Plane := (x, 4 + x ^ 2)

def abscissa {m : ℕ} (j : Fin m) : ℝ := ((j.val : ℝ) + 1) / ((m : ℝ) + 3)

def realPoint {m : ℕ} (j : Fin m) : Plane :=
  if j.val < m / 2 then lowerCurve (abscissa j) else upperCurve (abscissa j)

def RankProfile (m : ℕ) := Finset (Fin m) × Plane

def scoreKey {m : ℕ} (profile : RankProfile m) (dir : Plane) (key : Keys m) : ℝ :=
  projection dir (key.elim profile.2 realPoint)

def realEmbedding (m : ℕ) : Fin m ↪ Keys m := ⟨some, Option.some_injective _⟩

def keys {m : ℕ} (stock : Finset (Fin m)) : Finset (Keys m) :=
  if stock.card % 2 = 0 then stock.map (realEmbedding m)
  else insert none (stock.map (realEmbedding m))

abbrev Half {m : ℕ} (stock : Finset (Fin m)) :=
  { A : Finset (Keys m) // A ⊆ keys stock ∧ 2 * A.card = (keys stock).card }

def RankOptimal {m : ℕ} {stock : Finset (Fin m)} (score : Keys m → ℝ)
    (A : Half stock) : Prop :=
  ∀ i ∈ A.val, ∀ j ∈ keys stock \ A.val, score j ≤ score i

def rankDefect {m : ℕ} {stock : Finset (Fin m)} (score : Keys m → ℝ)
    (A : Half stock) : ℝ :=
  ∑ i ∈ A.val, ∑ j ∈ keys stock \ A.val, max 0 (score j - score i)

def projectedHalf {m : ℕ} {stock : Finset (Fin m)} (A : Half stock) : Binary m :=
  fun s => stock.filter fun j => if s = 0 then some j ∈ A.val else some j ∉ A.val

def StockPartition {m : ℕ} (stock : Finset (Fin m)) (P : Binary m) : Prop :=
  Disjoint (P 0) (P 1) ∧ P 0 ∪ P 1 = stock ∧
    ∀ s, ((P s).card = stock.card / 2 ∨ (P s).card = upperSize 2 stock.card) ∧
      HasAtMostIntervals 2 (P s)

def BandIntervals {m : ℕ} (stock : Finset (Fin m)) : Prop :=
  ∃ a b c d : ℕ, b ≤ m / 2 ∧ m / 2 ≤ c ∧
    stock = itemInterval m a b ∪ itemInterval m c d

def movingStock (m i : ℕ) : Finset (Fin m) :=
  itemInterval m i (i + (m - m / 2))

def otherStock (m i : ℕ) : Finset (Fin m) := Finset.univ \ movingStock m i

def intervalProfile (m i : ℕ) : RankProfile m :=
  (movingStock m i, lowerCurve ((((m / 2 : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 3)))

def complementProfile (m i : ℕ) : RankProfile m := (otherStock m i, lowerCurve 0)

def CloseFrames {m : ℕ} (S T : RankProfile m) (dir : Plane) : Prop :=
  ∀ (A : Half S.1) (B : Half T.1),
    RankOptimal (scoreKey S dir) A → RankOptimal (scoreKey T dir) B →
    OneClose (projectedHalf A) (projectedHalf B)

def RankCut {I : Type*} [DecidableEq I] (S : Finset I) (score : I → ℝ)
    (A : Finset I) : Prop := A ⊆ S ∧ ∀ a ∈ A, ∀ b ∈ S \ A, score b ≤ score a

end FairDivision.BF.Addendum.FourAgentRankModel
