import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPhysicalCopiedPredicatesCore
import FairDivision.Basic
import FairDivision.Finite.Fractional

/-!
# Mathematical bridge from exact FE allocations to physical copied quotas

Owner reindexing, exact quotas, integral Pareto comparisons, and the goods
EF1 consequence use the same definitions and proofs as the hardness adapter.
They are shared here without importing its canonical owner conversion machine.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerExactToIntegralHardness

open FairDivision FairDivision.FE.Hardness

variable {n Q : ℕ}

def copied(A:Allocation n (n*Q)):ReplicatedAssignment n Q:=fun item=>A (finProdFinEquiv item)

def flat(B:ReplicatedAssignment n Q):Allocation n (n*Q):=fun item=>B (finProdFinEquiv.symm item)

@[simp] theorem flat_copied(A:Allocation n (n*Q)):flat (copied A)=A:=by
  funext g
  change A (finProdFinEquiv (finProdFinEquiv.symm g)) = A g
  exact congrArg A (finProdFinEquiv.apply_symm_apply g)

@[simp] theorem copied_flat(B:ReplicatedAssignment n Q):copied (flat B)=B:=by funext g; simp [flat,copied]

theorem physical_value(v:Fin n→Fin (n*Q)→ℝ)(A:Allocation n (n*Q))(i j:Fin n):
    physicalCopiedValue v (copied A) i j=additiveValue v i (bundle A j):=by
  classical
  simp only [physicalCopiedValue,copiedBundle,bundle,additiveValue,Finset.sum_filter]
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)

theorem copied_bundle_card(A:Allocation n (n*Q))(i:Fin n):
    (copiedBundle (copied A) i).card=(bundle A i).card:=by
  classical
  calc
    (copiedBundle (copied A) i).card=
        ∑ gc:Fin n×Fin Q,if copied A gc=i then (1:ℕ) else 0:=by
      simp [copiedBundle]
    _=∑ g:Fin (n*Q),if A g=i then (1:ℕ) else 0:=
      Fintype.sum_equiv finProdFinEquiv _ _ (fun _=>rfl)
    _=(bundle A i).card:=by simp [bundle]

theorem quota_iff_card(B:ReplicatedAssignment n Q):
    IsExactCopyQuota B↔∀i,(copiedBundle B i).card=Q:=by
  classical
  constructor
  · exact fun h i=>copiedBundle_card B h i
  · intro h i
    calc
      (∑ g:Fin n,copyCount B i g)=
          ∑ gc:Fin n×Fin Q,if B gc=i then (1:ℕ) else 0:=by
        simp only [copyCount,Fintype.sum_prod_type]
      _=(copiedBundle B i).card:=by simp [copiedBundle]
      _=Q:=h i

theorem quota_of_balanced(hn:0<n)(A:Allocation n (n*Q))(hA:IsBalanced A):IsExactCopyQuota (copied A):=by
  apply (quota_iff_card (copied A)).mpr
  intro i
  rw [copied_bundle_card]
  have hDiv:n*Q/n=Q:=by
    simpa only [Nat.mul_comm] using Nat.mul_div_left Q hn
  have hMod:n*Q%n=0:=Nat.mod_eq_zero_of_dvd (dvd_mul_right n Q)
  rcases hA i with h|h
  · simpa only [hDiv] using h
  · have hUpper : upperSize n (n * Q) = Q := by
      unfold upperSize
      rw [hDiv, if_pos hMod, Nat.add_zero]
    exact h.trans hUpper

theorem balanced_of_quota(hn:0<n)(B:ReplicatedAssignment n Q)(hB:IsExactCopyQuota B):IsBalanced (flat B):=by
  intro i
  left
  have hc:=copiedBundle_card B hB i
  have hCard:(bundle (flat B) i).card=Q:=by
    rw [←copied_bundle_card (flat B) i,copied_flat]
    exact hc
  have hDiv:n*Q/n=Q:=by
    simpa only [Nat.mul_comm] using Nat.mul_div_left Q hn
  simpa only [hDiv] using hCard

theorem physical_PO_of_fPO(hn:0<n)(v:Fin n→Fin (n*Q)→ℝ)(A:Allocation n (n*Q))
    (hBalance:IsBalanced A)(hFPO:IsConstrainedFPO v A):IsPhysicalCopiedPO v (copied A):=by
  refine ⟨quota_of_balanced hn A hBalance,?_⟩
  intro B hB ⟨hweak,i,hstrict⟩
  apply hFPO (integralFractional (flat B)) (balanced_integral_fractional _ (balanced_of_quota hn B hB))
  refine ⟨fun j=>?_,i,?_⟩
  · simpa [← physical_value v A j j,← physical_value v (flat B) j j,fractionalValue_integral] using hweak j
  · simpa [← physical_value v A i i,← physical_value v (flat B) i i,fractionalValue_integral] using hstrict

/-- Exact EF11 in a nonnegative table implies exact goods EF1; a positive
multiplicative relaxation follows from nonnegative own utility. -/
theorem goods_EF1_of_EF11(v:Fin n→Fin (n*Q)→ℝ)(hv:∀i g,0≤v i g)
    (A:Allocation n (n*Q))(hEF:IsEF11 (additiveAsBundleValue v) A)
    (ε:ℝ)(hε:0≤ε):IsPhysicalCopiedGoodsEF1 ε v (copied A):=by
  intro i j
  obtain ⟨C,G,hC,hG,hFair⟩:=hEF i j
  have hOwn:additiveValue v i (bundle A i\C)≤additiveValue v i (bundle A i):=by
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    intro g hg hnot
    exact hv i g
  have hOwn0:0≤additiveValue v i (bundle A i):=Finset.sum_nonneg (fun g hg=>hv i g)
  have hScale:additiveValue v i (bundle A i)≤(1+ε)*additiveValue v i (bundle A i):=by
    nlinarith [mul_nonneg hε hOwn0]
  have hCompare:additiveValue v i (bundle A j\G)≤(1+ε)*additiveValue v i (bundle A i):=
    (hFair.trans hOwn).trans hScale
  by_cases hz:G=∅
  · left
    simpa [hz,physical_value] using hCompare
  · have hCard:G.card=1:=by
      have hp:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
      have hAtMost:=hG.2
      omega
    obtain ⟨g,rfl⟩:=Finset.card_eq_one.mp hCard
    have hg:g∈bundle A j:=hG.1 (by simp)
    have hOwner:A g=j:=by simpa [bundle] using hg
    refine Or.inr ⟨finProdFinEquiv.symm g, ?_, ?_⟩
    · change A (finProdFinEquiv (finProdFinEquiv.symm g)) = j
      rw [Equiv.apply_symm_apply]
      exact hOwner
    rw [physical_value,physical_value]
    change additiveValue v i (bundle A j) -
      v i (finProdFinEquiv (finProdFinEquiv.symm g)) ≤
        (1 + ε) * additiveValue v i (bundle A i)
    rw [Equiv.apply_symm_apply]
    have hErase: (∑ x∈(bundle A j).erase g,v i x)+v i g=
        ∑ x∈bundle A j,v i x := Finset.sum_erase_add _ _ hg
    have hRemaining: (∑ x∈(bundle A j).erase g,v i x)≤
        (1+ε)*additiveValue v i (bundle A i):=by
      simpa only [Finset.sdiff_singleton_eq_erase,additiveValue] using hCompare
    calc
      additiveValue v i (bundle A j) - v i g =
          ∑ x ∈ (bundle A j).erase g, v i x := by
            dsimp only [additiveValue]
            linarith only [hErase]
      _ ≤ (1 + ε) * additiveValue v i (bundle A i) := hRemaining

end FairDivision.FE.SpernerExactToIntegralHardness
