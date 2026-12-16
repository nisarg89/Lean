import SantaClaus.Algorithm.PathRate
import SantaClaus.Algorithm.ReachLabels

/-! Materialize all positive-weight paths of one occurrence. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical
variable {s : ExchangeInput}

abbrev Weighted (s : ExchangeInput) := ℚ × TrailSC s

def pathStart (s : ExchangeInput) (u : History s) :=
  u.head?.getD (⟨0,lt_of_lt_of_le (by decide) s.hn⟩ : Agent s)

variable (T : History s → ExchangeTree.Flow s) (L : History s → Tape s)
    (p : CoinPlan s) (K : Finset (Good s)) (u : History s)

def issuedEntry (t : ℚ × PathSplit.Cycle s) : List (Weighted s) :=
  if pathRate T p K u t.2 = 0 then []
  else [((scale s * t.1) * pathRate T p K u t.2,(pathStart s u,path t.2))]

def issued : List (Weighted s) := ((L u).map (issuedEntry T p K u)).flatten

theorem issued_sum (q : TrailSC s → ℚ) :
    ((issued T L p K u).map fun t => t.1 * q t.2).sum =
      integrate (L u) (fun σ => pathRate T p K u σ * q (pathStart s u,path σ)) := by
  rw [issued,List.map_flatten,List.sum_flatten,List.map_map,List.map_map]
  unfold integrate
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases hz : pathRate T p K u t.2 = 0
  · simp [issuedEntry,hz]
  · simp [issuedEntry,hz,mul_assoc]

theorem issued_value (i : Agent s) (v : History s) :
    ((issued T L p K (i::v)).map fun t =>
      if t.2.1 = i then t.1 * (t.2.2.head?.elim 0 (s.I.v i)) else 0).sum =
      integrate (L (i :: v)) (fun σ => pathRate T p K (i :: v) σ * reward (i :: v) σ) := by
  have hh := issued_sum T L p K (i :: v) (fun t =>
    if t.1 = i then t.2.head?.elim 0 (s.I.v i) else 0)
  simpa [mul_ite,pathStart,first_path,reward] using hh

theorem issued_load (g : Good s) :
    ((issued T L p K u).map fun t => if g ∈ t.2.2 then t.1 else 0).sum =
      integrate (L u) (fun σ => pathRate T p K u σ * mark (g ∈ path σ)) := by
  have hh := issued_sum T L p K u (fun t => mark (g ∈ t.2))
  simpa [mul_ite,mark] using hh

theorem issued_valid (i : Agent s) (v : History s) (hl : Local (i::v) (T (i::v)))
    (ht : GreedyTrace (matrix (T (i::v))) (L (i::v))) (X : Finset (Agent s))
    (hi : i ∈ X) (hc : ∀ j, p (i::v) j = 1 → j ∈ X)
    (t : Weighted s) (hm : t ∈ issued T L p K (i::v)) :
    0 < t.1 ∧ smallTrail s X t.2 := by
  obtain ⟨w,hw,hm'⟩ := List.mem_flatten.mp hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  by_cases hz : pathRate T p K (i::v) b.2 = 0
  · simp [issuedEntry,hz] at hm'
  have hn := pathRate_active T p K (i::v) b.2 hz
  have hp := path_valid hl ht b.2 ⟨b.1,hb⟩ hn.1 X hi (fun j hj => hc _ (hn.2 j hj))
  simp only [issuedEntry,ite_eq_right hz,List.mem_singleton] at hm'
  subst t
  refine ⟨?_,hp.1⟩
  exact mul_pos (mul_pos (scale_pos s) (ht.coefficients_pos b hb))
    (lt_of_le_of_ne (pathRate_nonneg p K hl b.2) (Ne.symm hz))

end SantaClaus
