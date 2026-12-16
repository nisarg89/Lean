import SantaClaus.Algorithm.RootOrder
import SantaClaus.Algorithm.RootRounding
import Algorithms.SC.Room

/-! One deterministic signed perturbation on the root flow. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
open scoped Classical

structure PivotState (s : ExchangeInput) (D : ℤ) where
  x : RootEdge s → ℤ
  valid : (rootNetwork s).feasible D (rootDemand s) x

variable {s : ExchangeInput} {D : ℤ} {w : PivotState s D}

def PivotState.active (w : PivotState s D) := ∃ e, UnitNetwork.fractional D w.x e

structure Pivot (w : PivotState s D) where
  C : RootCycle s D w.x
  left : ℤ
  right : ℤ
  lpos : 0 < left ∧ left ≤ D
  rpos : 0 < right ∧ right ≤ D
  L : (rootNetwork s).progress D (rootDemand s) w.x (slide w.x C.direction (-left))
  R : (rootNetwork s).progress D (rootDemand s) w.x (slide w.x C.direction right)

theorem PivotState.exists_pivot (w : PivotState s D) (h : w.active) :
    Nonempty (Pivot w) := by
  obtain ⟨C⟩ := ordered_cycle_exists w.valid h (arcRank s)
  obtain ⟨l,r,hl,hL,hr,hR,h₁,h₂⟩ := slide_extremes w.valid C.is_movable C.conserved
  exact ⟨C,l,r,⟨hl,hL⟩,⟨hr,hR⟩,h₁,h₂⟩

def Pivot.pick (p : Pivot w) (F : (RootEdge s → ℤ) → ℝ) : PivotState s D :=
  if F (slide w.x p.C.direction (-p.left)) ≤ F (slide w.x p.C.direction p.right)
  then ⟨_,p.L.1⟩ else ⟨_,p.R.1⟩

def PivotState.advance (F : (RootEdge s → ℤ) → ℝ) (w : PivotState s D) : PivotState s D :=
  if h : w.active then (Classical.choice (w.exists_pivot h)).pick F else w

theorem PivotState.progress (w : PivotState s D) (F : (RootEdge s → ℤ) → ℝ)
    (ha : w.active) : (rootNetwork s).progress D (rootDemand s) w.x (w.advance F).x := by
  let p := Classical.choice (w.exists_pivot ha)
  rw [advance,dite_eq_left ha]
  change (rootNetwork s).progress D (rootDemand s) w.x (p.pick F).x
  unfold Pivot.pick
  split
  · exact p.L
  · exact p.R

theorem PivotState.stable (w : PivotState s D) (F : (RootEdge s → ℤ) → ℝ)
    (ha : ¬w.active) : w.advance F = w := by
  rw [advance,dite_eq_right ha]

theorem PivotState.nondecreasing_quality (w : PivotState s D)
    {F : (RootEdge s → ℤ) → ℝ} (hc : (rootNetwork s).exchangeConcave D (rootDemand s) F) :
    F (w.advance F).x ≤ F w.x := by
  by_cases ha : w.active
  · let p := Classical.choice (w.exists_pivot ha)
    have hm := hc w.x p.C.direction w.valid p.C.sink_swap p.left p.right
      p.lpos.1 p.rpos.1 p.L.1 p.R.1
    rw [advance,dite_eq_left ha]
    change F (p.pick F).x ≤ _
    unfold Pivot.pick
    split
    · rename_i h
      rw [min_eq_left h] at hm
      exact hm
    · rename_i h
      rw [min_eq_right (le_of_not_ge h)] at hm
      exact hm
  · rw [w.stable F ha]

end SantaClaus
