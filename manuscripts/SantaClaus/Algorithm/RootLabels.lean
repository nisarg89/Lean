import SantaClaus.Algorithm.RootVisits

/-! Count distinct unmatched starts and prescribed terminal labels. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {x : RootEdge s → ℚ}

def starting (x : RootEdge s → ℚ) : Finset (Agent s) :=
  Finset.univ.filter (fun i => x (.inl i) = 1)

def ending (x : RootEdge s → ℚ) : Finset (Agent s) :=
  Finset.univ.filter (fun i => x (rootExit s i) = 1)

theorem RoundedRoot.origin_sum (r : RoundedRoot T x) (h : Feasible T) :
    ∑ i, x (.inl i) = ∑ i, x (rootExit s i) := by
  have hg : (∑ i, ownerIn x i) = ∑ g, viaGood x g := by
    unfold ownerIn
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    cases hm : s.M g with
    | none =>
      have he : viaGood x g = 0 := r.keep _ (unused_free h g hm)
      simp [he]
    | some j => simp [viaGood]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => r.agent_eq i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, hg] at he
  simp_rw [r.good_eq] at he
  linarith

theorem RoundedRoot.count (r : RoundedRoot T x) (h : Feasible T) :
    (starting x).card = (s.R.card + 1)/2 ∧ (ending x).card = (s.R.card + 1)/2 := by
  have hk (f : Agent s → RootEdge s) :
      ∑ i, x (f i) = ((Finset.univ.filter (fun i => x (f i) = 1)).card : ℚ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases r.binary (f i) with he|he <;> simp [he]
  have ht := r.balance (some none)
  rw [root_balance_sink, rootDemand, Int.cast_natCast] at ht
  have hs := (r.origin_sum h).trans ht
  rw [hk (fun i => .inl i)] at hs
  rw [hk (rootExit s)] at ht
  unfold starting ending
  exact ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩

end SantaClaus
