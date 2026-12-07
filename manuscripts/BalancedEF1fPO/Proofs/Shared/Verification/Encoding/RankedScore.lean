import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Interlacing
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRealization
import FairDivision.Computation.Optimization.Convexity.SignedPrefixSplit

/-! Rank an arbitrary interval-feasible allocation within each agent and price-sign class. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.RankedScore
open FairDivision.Optimization
variable {n m r : ℕ}
def group (p : Fin m → ℚ) (A : Allocation n m) (i : Fin n) (b : Bool) := spernerSignedBundle p A i b
def Fits (p : Fin m → ℚ) (A : Allocation n m) (rank : Fin m → Fin (r+1)) : Prop :=
  ∀ i b, Set.InjOn rank (group p A i b : Set (Fin m))
def arc (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (η : ℚ)
    (g : Fin m) (i : Fin n) (j : Fin (r+1)) : ℚ := w i*v i g + η*((r+1-j.val : ℕ):ℚ)*|p g|
def pay (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (η : ℚ)
    (A : Allocation n m) (rank : Fin m → Fin (r+1)) := ∑ g, arc v w p η g (A g) (rank g)

private theorem mem_group (p : Fin m → ℚ) (A : Allocation n m) (i : Fin n) (b : Bool) (g : Fin m) :
    g∈group p A i b ↔ A g=i ∧ spernerPriceSign p g=b := by
  simp [group,spernerSignedBundle,bundle]

private theorem grouped (p : Fin m → ℚ) (A : Allocation n m) (f : Fin m → ℝ) :
    (∑ g,f g)=∑ i,∑ b,∑ g∈group p A i b,f g := by
  classical
  have h := (Finset.sum_fiberwise Finset.univ (fun g => (A g,spernerPriceSign p g)) f).symm
  rw [Fintype.sum_prod_type] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ext g
  simp [mem_group]

private theorem prefixes (p : Fin m → ℚ) (A : Allocation n m) (r : ℕ) :
    prefixPotential (r+1) (fun g => (p g:ℝ)) A =
      ∑ i,∑ b,∑ t∈Finset.range (r+1),finitePrefixBest (fun g=>|(p g:ℝ)|) (group p A i b) (t+1) := by
  apply Finset.sum_congr rfl
  intro i _
  change signedPrefixPotential _ _ r=_
  rw [signedPrefixPotential_eq_sign_groups,Fintype.sum_bool,←Finset.sum_add_distrib]
  have hp : group p A i true = (bundle A i).filter (fun g => 0≤(p g:ℝ)) := by
    ext g
    simp [group,spernerSignedBundle,spernerPriceSign]
  have hn : group p A i false = (bundle A i).filter (fun g => (p g:ℝ)<0) := by
    ext g
    simp [group,spernerSignedBundle,spernerPriceSign,not_le]
  rw [hp,hn]

private theorem pricePart (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (η : ℚ)
    (A : Allocation n m) (rank : Fin m → Fin (r+1)) :
    (pay v w p η A rank:ℝ) =
      weightedWelfare (toReal v) (fun i => (w i:ℝ)) (integralFractional A) +
      (η:ℝ)*(∑ g,((r+1-(rank g).val : ℕ):ℝ)*|(p g:ℝ)|) := by
  rw [weightedWelfare_integral_sum_items,Finset.mul_sum,←Finset.sum_add_distrib]
  unfold pay
  push_cast
  apply Finset.sum_congr rfl
  intro g _
  simp [arc,toReal,mul_assoc]

theorem upper (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (η : ℚ) (he : 0≤η)
    (A : Allocation n m) (rank : Fin m → Fin (r+1)) (h : Fits p A rank) :
    (pay v w p η A rank : ℝ) ≤ score (r+1) (toReal v) (fun i => (w i:ℝ)) (fun g => (p g:ℝ)) η A := by
  unfold score
  rw [pricePart,prefixes,grouped p A]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast he)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro b _
  exact slotRank_weighted_sum_le_prefixes _ _ _ (h i b)

theorem attain (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (η : ℚ)
    (A : Allocation n m) (h : ∀ i, (bundle A i).card ≤ r+1) :
    ∃ rank : Fin m → Fin (r+1), Fits p A rank ∧ (pay v w p η A rank : ℝ) =
      score (r+1) (toReal v) (fun i => (w i:ℝ)) (fun g => (p g:ℝ)) η A := by
  classical
  let u (g : Fin m) := |(p g:ℝ)|
  have cap (i b) : (group p A i b).card ≤ r+1 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (h i)
  let localRank (i b) := descendingSlotRank u (group p A i b) (cap i b)
  let rank (g : Fin m) := localRank (A g) (spernerPriceSign p g) g
  have atGroup (i b g) (hg : g∈group p A i b) : rank g=localRank i b g := by
    obtain ⟨ha,hs⟩ := (mem_group p A i b g).mp hg
    simp only [rank,ha,hs]
  have fits : Fits p A rank := by
    intro i b g hg g' hg' eq
    rw [atGroup i b g hg,atGroup i b g' hg'] at eq
    exact descendingSlotRank_injOn u _ (cap i b) hg hg' eq
  refine ⟨rank,fits,?_⟩
  unfold score
  rw [pricePart,prefixes,grouped p A]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ g∈group p A i b, ((r+1-(localRank i b g).val : ℕ):ℝ)*u g := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [atGroup i b g hg]
    _ = _ := descendingSlotRank_weighted_sum_eq_prefixes u _ (cap i b) (fun g _ => abs_nonneg _)
end FairDivision.FE.MixedManna.Interval.RankedScore
