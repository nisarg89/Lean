import FairDivision.Cake.Geometry.FiniteSorting
import RandomizedProportionalCake.Upper.ProbeSchedule
import RandomizedProportionalCake.Upper.ProbePool
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Measured selection in a burnt probe batch

The threshold test uses observed costs, sorting by cost and then agent index.
The count only needs the sorted order to be a permutation of draw positions
with monotone costs, so an independently verified sorter can also use it.
-/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.ProbeSelection

open FairDivision.Cake

open Set FairDivision.Cake.FiniteSorting

def threshold (a γ : ℝ) (h : ℕ) : ℝ := a * h / (2*γ)

def selectedCost {h : ℕ} (observed : Fin (4*h) → ℝ)
    (order : Equiv.Perm (Fin (4*h))) (hh : 0 < h) : ℝ :=
  observed (order ⟨h-1, by omega⟩)

def badEvents {Ω : Type*} {k : ℕ} (cost : Fin k → ℝ)
    (picked : (h : ℕ) → Ω → Fin (4*h) → Fin k) (h j : ℕ) : Set Ω :=
  {ω | ∃ hj : j < 4*h, picked h ω ⟨j, hj⟩ ∈ ProbePool.badAgents cost}

theorem threshold_ge_mean {a γ m : ℝ} (ha : 0 < a) (hγ : 0 < γ) {h : ℕ}
    (hb : ProbeMoments.baseSize γ a m ≤ h) : 8*m ≤ threshold a γ h := by
  have hceil : ⌈16*γ*m/a⌉₊ ≤ h := (le_max_right _ _).trans hb
  have hc : (⌈16*γ*m/a⌉₊ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hceil
  have hs : 16*γ*m/a ≤ (h : ℝ) := (Nat.le_ceil _).trans hc
  unfold threshold
  apply (le_div_iff₀ (by positivity : 0 < 2*γ)).2
  calc
    8*m*(2*γ) = 16*γ*m := by ring
    _ ≤ (h : ℝ)*a := (div_le_iff₀ ha).1 hs
    _ = _ := mul_comm _ _

theorem failure_count {h : ℕ} (observed : Fin (4*h) → ℝ) (order : Equiv.Perm (Fin (4*h)))
    (hmono : Monotone (fun i => observed (order i))) (hh : 0 < h)
    {a γ m : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hb : ProbeMoments.baseSize γ a m ≤ h)
    (hreject : threshold a γ h < selectedCost observed order hh)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ i : Fin (4*h), 8*m < observed i → p i.val) :
    3*h+1 ≤ ((Finset.range (4*h)).filter p).card := by
  let r : Fin (4*h) := ⟨h-1, by omega⟩
  have hr : 8*m < observed (order r) := (threshold_ge_mean ha hγ hb).trans_lt hreject
  have hc := sorted_suffix_count observed order hmono r (8*m) hr p hp
  change 4*h - (h-1) ≤ _ at hc
  omega

/-- Reading the observations of a failed batch supplies the schedule's bad
count in the original draw order. No observation is required when blocked. -/
theorem failed_trace_bad_count {Ω : Type*} {k cap : ℕ} (trace : Ω → ProbeSchedule.Trace cap)
    (cost : Fin k → ℝ) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ)
    (picked : (h : ℕ) → Ω → Fin (4*h) → Fin k)
    (hrecord : ∀ h ω, (trace ω).status h = .failed →
      ∃ (obs : Fin (4*h) → ℝ) (order : Equiv.Perm (Fin (4*h))),
        Monotone (fun i => obs (order i)) ∧ (∀ i, obs i = cost (picked h ω i)) ∧
        ∀ hh : 0 < h, threshold a γ h < selectedCost obs order hh)
    (h : ℕ) (hb : ProbeMoments.baseSize γ a (ProbePool.meanCost cost) ≤ h)
    (ω : Ω) (hf : (trace ω).status h = .failed) :
    3*h+1 ≤ ProbeSchedule.badCount (badEvents cost picked h) h ω := by
  classical
  obtain ⟨obs, order, hmono, hobs, hreject⟩ := hrecord h ω hf
  have hbase : 1 ≤ ProbeMoments.baseSize γ a (ProbePool.meanCost cost) := le_max_left _ _
  have hh : 0 < h := hbase.trans hb
  unfold ProbeSchedule.badCount
  apply failure_count obs order hmono hh ha hγ hb (hreject hh)
  intro i hi
  refine ⟨i.isLt, ?_⟩
  rw [hobs i] at hi
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩

end RandomizedProportionalCake.Upper.ProbeSelection
