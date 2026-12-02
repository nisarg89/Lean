import BalancedFairDivision.Addendum.ItemsThreeModel
import FairDivision.Topology.FiniteOrderComplex.Realization
import FairDivision.Topology.FiniteSimplexSkeleton

/-! Retain the same pool witnesses under enlargement and attained coordinatewise maxima. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePoolSupport

open ItemsThreeModel FairDivision.Topology.FiniteOrderComplex FairDivision.Topology

theorem poolChoice_mono {n m q : ℕ} {v : Fin n → Finset (Fin m) → ℝ}
    {owner : Fin n} {score : Fin n → ℝ} {small large : Pool m (q - 1)}
    (hle : small ≤ large) (choice : PoolChoice v owner score small) :
    PoolChoice v owner score large := by
  have order : small.val.1 ⊆ large.val.1 ∧ small.val.2 ≤ large.val.2 := hle
  obtain ⟨B, used, inside, credit, shape, comparisons⟩ := choice
  exact ⟨B, used, inside.trans order.1, credit.trans order.2, shape, comparisons⟩

theorem poolChoice_raise {n m q : ℕ} {v : Fin n → Finset (Fin m) → ℝ}
    {owner : Fin n} {old new : Fin n → ℝ} {pool : Pool m (q - 1)}
    (choice : PoolChoice v owner old pool) (owner_eq : new owner = old owner)
    (raised : ∀ observer, old observer ≤ new observer) :
    PoolChoice v owner new pool := by
  have keepComparisons (B : Finset (Fin m)) (h : PoolComparisons (q := q) v owner old B) :
      PoolComparisons (q := q) v owner new B := by
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨D, valid, low⟩ := h.1 i
      exact ⟨D, valid, low.trans (raised i)⟩
    · obtain ⟨D, valid, upper⟩ := h.2
      exact ⟨D, valid, owner_eq.le.trans upper⟩
  obtain ⟨B, used, inside, credit, shape, short | full⟩ := choice
  · obtain ⟨size, value, lower⟩ := short
    exact ⟨B, used, inside, credit, shape, Or.inl
      ⟨size, value.trans owner_eq.symm, fun i => (lower i).trans (raised i)⟩⟩
  · obtain ⟨size, comparisons, shorten⟩ := full
    refine ⟨B, used, inside, credit, shape, Or.inr ⟨size, keepComparisons B comparisons, ?_⟩⟩
    intro zero
    obtain ⟨g, present, gShape, newComparisons⟩ := shorten zero
    exact ⟨g, present, gShape, keepComparisons _ newComparisons⟩

/-- At the maximal pool of a supporting chain, each specified owner can use
one bundle for every lower comparison and its own upper comparison. -/
def SupportsPoolChoices {n m q : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (S : Finset (Pool m (q - 1))) (score : Fin n → ℝ) : Prop :=
  S.Nonempty ∧ (S ∈ orderComplex (Pool m (q - 1)) →
    ∀ top ∈ S, (∀ p ∈ S, p ≤ top) → ∀ owner, PoolChoice v owner score top)

theorem supportLocalMaxClosed_poolChoices {n m q : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) :
    SupportLocalMaxClosed (SupportsPoolChoices (q := q) v) := by
  constructor
  · intro S T score subset valid
    refine ⟨valid.1.mono subset, ?_⟩
    intro hT top _ above owner
    have chainT := ((mem_orderComplex_iff T).mp hT).2
    have chainS : S ∈ orderComplex (Pool m (q - 1)) :=
      ⟨valid.1, fun a ha b hb => chainT a (subset ha) b (subset hb)⟩
    obtain ⟨largest, maxS⟩ := Finset.exists_maximal valid.1
    have below (p : Pool m (q - 1)) (hp : p ∈ S) : p ≤ largest :=
      (chainT p (subset hp) largest (subset maxS.1)).elim id (maxS.2 hp)
    exact poolChoice_mono (above largest (subset maxS.1))
      (valid.2 chainS largest maxS.1 below owner)
  · intro S u z valid equal dominating
    refine ⟨(valid ⟨0, hn⟩).1, ?_⟩
    intro chain top hTop above owner
    exact poolChoice_raise ((valid owner).2 chain top hTop above owner)
      (equal owner) (fun i => dominating i owner)


end FairDivision.BF.Addendum.ItemsThreePoolSupport
