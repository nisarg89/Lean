import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model
import FairDivision.Computation.Optimization.Prices.PriceInterlacing
import FairDivision.Computation.Optimization.Convexity.SignedInterlaceEndpoint

/-! Price interlacing with two approximately score-maximizing allocations.
Every prefix contributes its own gain to one shared error budget. -/

set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval

open FairDivision.Optimization

noncomputable def prefixPotential {n m : ℕ} (H : ℕ) (p : Fin m → ℝ) (A : Allocation n m) : ℝ :=
  ∑ i, ∑ r ∈ Finset.range H,
    (prefixBest p (bundle A i) (r+1) + prefixBest (fun g => -p g) (bundle A i) (r+1))

noncomputable def score {n m : ℕ} (H : ℕ) (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (p : Fin m → ℝ) (eta : ℝ) (A : Allocation n m) : ℝ :=
  weightedWelfare v w (integralFractional A) + eta * prefixPotential H p A

noncomputable def prefixGain {n m : ℕ} (p : Fin m → ℝ) (A B : Allocation n m)
    (i : Fin n) (r : ℕ) : ℝ :=
  finitePrefixBest (itemCopyPrice p) (positiveItemCopies A B p i) (2*r) -
    (prefixBest p (bundle A i) r + prefixBest p (bundle B i) r)

theorem firstRecoloring_feasible {n m : ℕ} (lo hi : ℤ)
    (A B : Allocation n m) (p : Fin m → ℝ) (hA : IntegralFeasible lo hi A)
    (hB : IntegralFeasible lo hi B) (C : Finset (CopyVertex m))
    (hItem : ∀ g : Fin m, (Finset.univ.filter
      (fun x : CopyVertex m => x.1 = g ∧ x ∈ C)).card = 1)
    (hPair : ∀ j : Fin m, (Finset.univ.filter
      (fun x : CopyVertex m => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1) :
    IntegralFeasible lo hi (firstRecoloring A B C) := by
  intro i
  have hsum : 2 * (agentPricePairs A B p i).length + (agentPriceRemainder A B p i).toList.length =
      (bundle A i).card + (bundle B i).card := by
    simpa [bundle, assignmentFiber] using agentPricePairs_card A B p i
  have hrem : (agentPriceRemainder A B p i).toList.length ≤ 1 := Option.length_toList_le
  have hsel : (agentPriceRemainder A B p i).toList.countP (· ∈ C) ≤
      (agentPriceRemainder A B p i).toList.length := List.countP_le_length
  have hfirst : (bundle (firstRecoloring A B C) i).card =
      (agentPricePairs A B p i).length + (agentPriceRemainder A B p i).toList.countP (· ∈ C) := by
    simpa [bundle, assignmentFiber] using firstRecoloring_bundle_card A B p C hItem hPair i
  obtain ⟨hla,hha⟩ := hA i
  obtain ⟨hlb,hhb⟩ := hB i
  omega

theorem prefixGain_nonnegative {n m : ℕ} (p : Fin m → ℝ) (A B : Allocation n m)
    (i : Fin n) (r : ℕ) : 0 ≤ prefixGain p A B i r := by
  unfold prefixGain
  apply sub_nonneg.mpr
  rw [prefixBest_eq_positiveSideCopies A p i false, prefixBest_eq_positiveSideCopies B p i true,
    positiveItemCopies_eq_sides]
  simpa only [two_mul] using disjoint_prefixBest_add_le_union_counts (itemCopyPrice p)
    _ _ (positiveSideCopies_disjoint A B p i) r r

theorem prefix_increment_le_gain {n m : ℕ} (p : Fin m → ℝ) (A B : Allocation n m)
    (i : Fin n) (r : ℕ) :
    (prefixBest p (bundle A i) (r+2) - prefixBest p (bundle A i) (r+1)) -
    (prefixBest p (bundle B i) (r+1) - prefixBest p (bundle B i) r) ≤
      prefixGain p A B i (r+1) := by
  have h := disjoint_prefixBest_add_le_union_counts (itemCopyPrice p)
    _ _ (positiveSideCopies_disjoint A B p i) (r+2) r
  rw [← positiveItemCopies_eq_sides, ← prefixBest_eq_positiveSideCopies,
    ← prefixBest_eq_positiveSideCopies] at h
  rw [show (r+2)+r = 2*(r+1) by omega] at h
  unfold prefixGain
  linarith

theorem nearScore_prefix_gains {n m : ℕ} (lo hi : ℤ) (H : ℕ)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (p : Fin m → ℝ) (eta kappa : ℝ)
    (heta : 0 ≤ eta) (A B : Allocation n m)
    (hA : IntegralFeasible lo hi A) (hB : IntegralFeasible lo hi B)
    (ha : ∀ C, IntegralFeasible lo hi C → score H v w p eta C ≤ score H v w p eta A + kappa)
    (hb : ∀ C, IntegralFeasible lo hi C → score H v w p eta C ≤ score H v w p eta B + kappa) :
    eta * (∑ i, ∑ r ∈ Finset.range H,
      (prefixGain p A B i (r+1) + prefixGain (fun g => -p g) A B i (r+1))) ≤ 2*kappa := by
  classical
  obtain ⟨C, hItem, hPair⟩ := exists_pricePair_coloring A B p
  let U := firstRecoloring A B C
  let Z := secondRecoloring A B C
  have item (g : Fin m) : _ := (hItem g).1
  have pair (j : Fin m) : _ := (hPair j).1
  have hU : IntegralFeasible lo hi U := firstRecoloring_feasible lo hi A B p hA hB C item pair
  have hZ : IntegralFeasible lo hi Z := by
    dsimp [Z]
    rw [← firstRecoloring_complement_eq_second A B C]
    apply firstRecoloring_feasible lo hi A B p hA hB
    · intro g
      simpa using (hItem g).2
    · intro j
      simpa using (hPair j).2
  have opp (q : CopyPair m) (hq : q ∈ allPricePairs A B p) : (q.1 ∈ C) ↔ (q.2 ∉ C) :=
    allPricePairs_colors_opposite A B p C pair q hq
  let atRank (D : Allocation n m) (i : Fin n) (t : ℕ) :=
    prefixBest p (bundle D i) t + prefixBest (fun g => -p g) (bundle D i) t
  have localGain (i : Fin n) (t : ℕ) :
      prefixGain p A B i t + prefixGain (fun g => -p g) A B i t ≤
      atRank U i t + atRank Z i t - atRank A i t - atRank B i t := by
    have hpos := (positivePrefix_envelope A B p C item i
      (fun q hq => opp q (positivePricePair_mem_allPricePairs A B p i q hq)) t).2
    have hnegPairs (q : CopyPair m)
        (hq : q ∈ (consecutivePairing (positiveCopyList A B (fun g => -p g) i)).1) :
        (q.1 ∈ C) ↔ (q.2 ∉ C) := by
      rw [← negativeCopyList_eq_positive_neg] at hq
      exact opp q (negativePricePair_mem_allPricePairs A B p i q hq)
    have hneg := (positivePrefix_envelope A B (fun g => -p g) C item i hnegPairs t).2
    dsimp [prefixGain, atRank, U, Z]
    linarith
  have hsum : (∑ i, ∑ r ∈ Finset.range H,
      (prefixGain p A B i (r+1) + prefixGain (fun g => -p g) A B i (r+1))) ≤
      ∑ i, ∑ r ∈ Finset.range H, (atRank U i (r+1) + atRank Z i (r+1) -
        atRank A i (r+1) - atRank B i (r+1)) := by
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun r _ => localGain i (r+1)))
  have hsum' : (∑ i, ∑ r ∈ Finset.range H,
      (prefixGain p A B i (r+1) + prefixGain (fun g => -p g) A B i (r+1))) ≤
      prefixPotential H p U + prefixPotential H p Z - prefixPotential H p A - prefixPotential H p B := by
    simpa only [prefixPotential, atRank, Finset.sum_add_distrib, Finset.sum_sub_distrib] using hsum
  have hW := recoloring_preserves_weightedWelfare v w A B C
  change weightedWelfare v w (integralFractional A) + weightedWelfare v w (integralFractional B) =
    weightedWelfare v w (integralFractional U) + weightedWelfare v w (integralFractional Z) at hW
  have h₁ := ha U hU
  have h₂ := hb Z hZ
  unfold score at h₁ h₂
  apply (mul_le_mul_of_nonneg_left hsum' heta).trans
  linarith only [h₁, h₂, hW]

/-- Removing the highest or lowest price from a signed list of length
r+1, expressed through its two sign profiles. -/
noncomputable def lowerPrefix {m : ℕ} (p : Fin m → ℝ) (X : Finset (Fin m)) (r : ℕ) : ℝ :=
  prefixBest p X (r+1) - prefixBest p X 1 - prefixBest (fun g => -p g) X r

noncomputable def upperPrefix {m : ℕ} (p : Fin m → ℝ) (X : Finset (Fin m)) (r : ℕ) : ℝ :=
  prefixBest p X r - prefixBest (fun g => -p g) X (r+1) + prefixBest (fun g => -p g) X 1

/-- Both directions use the very same pooled copies and prefix gain. -/
theorem reverse_prefix_increment_le_gain {n m : ℕ} (p : Fin m → ℝ) (A B : Allocation n m)
    (i : Fin n) (r : ℕ) :
    (prefixBest p (bundle B i) (r+2) - prefixBest p (bundle B i) (r+1)) -
    (prefixBest p (bundle A i) (r+1) - prefixBest p (bundle A i) r) ≤
      prefixGain p A B i (r+1) := by
  have h := disjoint_prefixBest_add_le_union_counts (itemCopyPrice p)
    _ _ (positiveSideCopies_disjoint A B p i) r (r+2)
  rw [← positiveItemCopies_eq_sides, ← prefixBest_eq_positiveSideCopies,
    ← prefixBest_eq_positiveSideCopies] at h
  rw [show r+(r+2) = 2*(r+1) by omega] at h
  unfold prefixGain
  linarith


/-- Telescoping uses each signed gain once, independently of the padding
length. This keeps the full error bound independent of the bundle size. -/
theorem lower_sub_upper_le_prefix_gains {n m : ℕ} (p : Fin m → ℝ) (A B : Allocation n m)
    (i : Fin n) (r : ℕ) : lowerPrefix p (bundle A i) r - upperPrefix p (bundle B i) r ≤
      ∑ j ∈ Finset.range r, (prefixGain p A B i (j+1) + prefixGain (fun g => -p g) A B i (j+1)) := by
  induction r with
  | zero =>
    simp only [lowerPrefix, upperPrefix, zero_add, Finset.sum_range_zero, ← finitePrefixBest_fin,
      finitePrefixBest_zero]
    linarith
  | succ r ih =>
    unfold lowerPrefix upperPrefix at ih ⊢
    rw [Finset.sum_range_succ]
    have h₁ := prefix_increment_le_gain p A B i r
    have h₂ := reverse_prefix_increment_le_gain (fun g => -p g) A B i r
    linarith only [h₁,h₂,ih]


theorem nearScore_endpoint_comparison {n m : ℕ} (lo hi : ℤ) (H : ℕ)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (p : Fin m → ℝ) (eta kappa : ℝ)
    (heta : 0 < eta) (A B : Allocation n m)
    (hA : IntegralFeasible lo hi A) (hB : IntegralFeasible lo hi B)
    (ha : ∀ C, IntegralFeasible lo hi C → score H v w p eta C ≤ score H v w p eta A + kappa)
    (hb : ∀ C, IntegralFeasible lo hi C → score H v w p eta C ≤ score H v w p eta B + kappa)
    (i : Fin n) (r : ℕ) (hr : r ≤ H) :
    lowerPrefix p (bundle A i) r ≤ upperPrefix p (bundle B i) r + 2*kappa/eta := by
  let G (i : Fin n) (j : ℕ) := prefixGain p A B i (j+1) + prefixGain (fun g => -p g) A B i (j+1)
  have hG (a : Fin n) (j : ℕ) : 0 ≤ G a j :=
    add_nonneg (prefixGain_nonnegative _ _ _ _ _) (prefixGain_nonnegative _ _ _ _ _)
  have hsub : (∑ j ∈ Finset.range r, G i j) ≤ ∑ j ∈ Finset.range H, G i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (fun j _ _ => hG i j)
  have hagent : (∑ j ∈ Finset.range H, G i j) ≤ ∑ a, ∑ j ∈ Finset.range H, G a j :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun j _ => hG a j)) (Finset.mem_univ i)
  have ht := nearScore_prefix_gains lo hi H v w p eta kappa heta.le A B hA hB ha hb
  have hs : (∑ a, ∑ j ∈ Finset.range H, G a j) ≤ 2*kappa/eta := by
    apply (le_div_iff₀ heta).mpr
    rw [mul_comm]
    exact ht
  have hcomp := (lower_sub_upper_le_prefix_gains p A B i r).trans (hsub.trans (hagent.trans hs))
  linarith

end FairDivision.FE.MixedManna.Interval
