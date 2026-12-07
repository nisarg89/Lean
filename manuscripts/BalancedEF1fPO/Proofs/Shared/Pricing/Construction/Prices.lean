import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Interlacing
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Dual
import FairDivision.Computation.Optimization.Prefixes.PrefixCardinal

/-! Realizing the signed interval of remaining bundle prices and charging
the paired removal to one agent's row and assigned-edge slack. -/

set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval

open FairDivision.Optimization

theorem lowerPrefix_realized {m : ℕ} (p : Fin m → ℝ) (X : Finset (Fin m))
    (r : ℕ) (hsize : X.card ≤ r+1) :
    (∃ D, CanDeleteOne D X ∧ (X \ D).card ≤ r ∧ lowerPrefix p X r = ∑ g ∈ X \ D, p g) ∧
    (∀ D, CanDeleteOne D X → (X \ D).card ≤ r → lowerPrefix p X r ≤ ∑ g ∈ X \ D, p g) := by
  classical
  by_cases hshort : X.card ≤ r
  · have full (u : Fin m → ℝ) (k : ℕ) (hk : X.card ≤ k) :
        prefixBest u X k = ∑ g ∈ X, max (u g) 0 := by
      rw [← finitePrefixBest_fin, finitePrefixBest_eq_clipped]
      exact finitePrefixBest_eq_sum_of_card_le _ X (fun _ _ => le_max_right _ _) k hk
    have hsum : (∑ g ∈ X, max (p g) 0) - (∑ g ∈ X, max (-p g) 0) = ∑ g ∈ X, p g := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => max_zero_sub_eq_self (p g)
    have he : lowerPrefix p X r = (∑ g ∈ X, p g) - prefixBest p X 1 := by
      rw [lowerPrefix, full p (r+1) hsize, full _ r hshort]
      linarith only [hsum]
    rw [he]
    constructor
    · obtain ⟨D,hD,heq⟩ := Finset.exists_mem_eq_sup' (prefixCandidates_nonempty X 1)
        (fun D => ∑ g ∈ D, p g)
      have hdel : CanDeleteOne D X := by simpa [CanDeleteOne, prefixCandidates] using hD
      refine ⟨D, hdel, (Finset.card_le_card Finset.sdiff_subset).trans hshort, ?_⟩
      change prefixBest p X 1 = _ at heq
      linarith only [heq, Finset.sum_sdiff (f := p) hdel.1]
    · intro D hD _
      have hle : (∑ g ∈ D, p g) ≤ prefixBest p X 1 :=
        Finset.le_sup' (fun D => ∑ g ∈ D, p g)
          (by simpa [CanDeleteOne, prefixCandidates] using hD : D ∈ prefixCandidates X 1)
      linarith only [hle, Finset.sum_sdiff (f := p) hD.1]
  · have hcard : X.card = r+1 := by omega
    have hX : X.Nonempty := Finset.card_pos.mp (by omega)
    have he : lowerPrefix p X r = (∑ g ∈ X, p g) - X.sup' hX p := by
      have h := (sum_sub_sup_eq_signedPrefixes p X hX).symm
      simpa [lowerPrefix, finitePrefixBest_fin, hcard] using h
    rw [he]
    constructor
    · obtain ⟨g,hg,hgmax⟩ := Finset.exists_mem_eq_sup' hX p
      refine ⟨{g}, ⟨by simpa using hg, by simp⟩, ?_, ?_⟩
      · simp [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hg,hcard]
      · rw [Finset.sdiff_singleton_eq_erase,hgmax]
        linarith only [Finset.sum_erase_add X p hg]
    · intro D hD hrem
      have hd1 : D.card = 1 := by
        have hc := Finset.card_sdiff_add_card_eq_card hD.1
        have := hD.2
        omega
      obtain ⟨g,rfl⟩ := Finset.card_eq_one.mp hd1
      have hg : g ∈ X := hD.1 (Finset.mem_singleton_self g)
      rw [Finset.sdiff_singleton_eq_erase]
      linarith only [Finset.sum_erase_add X p hg, Finset.le_sup' p hg]

theorem upperPrefix_realized {m : ℕ} (p : Fin m → ℝ) (X : Finset (Fin m))
    (r : ℕ) (hsize : X.card ≤ r+1) :
    (∃ D, CanDeleteOne D X ∧ (X \ D).card ≤ r ∧ upperPrefix p X r = ∑ g ∈ X \ D, p g) ∧
    (∀ D, CanDeleteOne D X → (X \ D).card ≤ r → (∑ g ∈ X \ D, p g) ≤ upperPrefix p X r) := by
  classical
  have he : upperPrefix p X r = -lowerPrefix (fun g => -p g) X r := by
    simp only [upperPrefix, lowerPrefix, neg_neg]
    ring
  rw [he]
  obtain ⟨⟨D,hD,hsizeD,hval⟩, hall⟩ := lowerPrefix_realized (fun g => -p g) X r hsize
  rw [Finset.sum_neg_distrib] at hval
  refine ⟨⟨D,hD,hsizeD,by linarith only [hval]⟩, ?_⟩
  intro G hG hg
  have h := hall G hG hg
  rw [Finset.sum_neg_distrib] at h
  linarith only [h]

theorem remaining_charge (L H a b u t : ℕ) (ξ s : ℝ)
    (hla : L ≤ a) (hah : a ≤ H) (hlb : L ≤ b) (ht : t ≤ H-1) (hh : 0 < H)
    (hua : u ≤ a) (hau : a ≤ u+1) (hbt : b ≤ t+1)
    (hstrong : ξ < -s → u ≤ L-1) (hl : L = 0 → 0 ≤ ξ) (hs : 0 ≤ s) :
    ((t : ℝ) - u)*ξ ≤ rowPenalty L H a ξ + s := by
  by_cases hp : 0 ≤ ξ
  · have hcNat : t+a ≤ H+u := by omega
    have hc : (t:ℝ) - u ≤ (H:ℝ) - a := by
      exact_mod_cast (show (t:ℤ)-u ≤ (H:ℤ)-a by omega)
    simp only [rowPenalty,max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_right hc hp, hs]
  · have hn : ξ < 0 := lt_of_not_ge hp
    have hLpos : L ≠ 0 := fun e => hp (hl e)
    have hnr : 0 ≤ -ξ := neg_nonneg.mpr hn.le
    simp only [rowPenalty,max_eq_right hn.le,max_eq_left hnr,mul_zero,zero_add]
    by_cases h : ξ < -s
    · have hu := hstrong h
      have htu : u ≤ t := by omega
      have hprod : ((t:ℝ)-u)*ξ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast htu)) hn.le
      have hlo : 0 ≤ (a:ℝ)-L := sub_nonneg.mpr (by exact_mod_cast hla)
      linarith only [hprod,mul_nonneg hlo hnr,hs]
    · have hcap : (u:ℝ)-t ≤ (a:ℝ)-L+1 := by
        exact_mod_cast (show (u:ℤ)-t ≤ (a:ℤ)-L+1 by omega)
      have hm := mul_le_mul_of_nonneg_right hcap hnr
      nlinarith only [hm, le_of_not_gt h]

theorem value_comparison {n m : ℕ} (v : Fin n → Fin m → ℝ) (w ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (hd : DualFeasible v w ξ p) (i : Fin n)
    (X Y Z : Finset (Fin m)) (hXZ : X ⊆ Z) :
    w i * (additiveValue v i Y - additiveValue v i X) ≤
      (∑ g ∈ Y, p g) - (∑ g ∈ X, p g) + ((Y.card : ℝ)-X.card)*ξ i +
        ∑ g ∈ Z, edgeSlack v w ξ p i g := by
  classical
  have expand (T : Finset (Fin m)) :
      w i * additiveValue v i T =
        (T.card:ℝ)*ξ i + (∑ g ∈ T, p g) - ∑ g ∈ T, edgeSlack v w ξ p i g := by
    unfold additiveValue edgeSlack
    rw [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hy : 0 ≤ ∑ g ∈ Y, edgeSlack v w ξ p i g :=
    Finset.sum_nonneg fun g _ => edgeSlack_nonneg v w ξ p hd i g
  have hsl := Finset.sum_le_sum_of_subset_of_nonneg hXZ
    (fun g _ _ => edgeSlack_nonneg v w ξ p hd i g)
  rw [mul_sub,expand Y,expand X,sub_mul]
  linarith only [hy,hsl]

theorem common_comparison {n m : ℕ} (L H : ℕ) (hH : 0 < H)
    (v : Fin n → Fin m → ℝ) (w ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (eta kappa s : ℝ) (heta : 0 < eta) (hs : 0 ≤ s) (hd : DualFeasible v w ξ p)
    (hl : L = 0 → ∀ i, 0 ≤ ξ i)
    (T : Finset (Allocation n m)) (ht : T.Nonempty)
    (hf : ∀ A ∈ T, IntegralFeasible L H A)
    (hnear : ∀ A ∈ T, ∀ C, IntegralFeasible L H C → score H v w p eta C ≤ score H v w p eta A + kappa)
    (hslack : ∀ A ∈ T, ∀ i, (∑ g ∈ bundle A i, edgeSlack v w ξ p i g) +
      rowPenalty L H (bundle A i).card (ξ i) ≤ s) :
    ∃ beta : Fin n → ℝ, ∀ A ∈ T, ∀ i j,
      ∃ C G, CanDeleteOne C (bundle A i) ∧ CanDeleteOne G (bundle A j) ∧
        w i * (additiveValue v i (bundle A j \ G) - additiveValue v i (bundle A i \ C)) ≤
          beta j - beta i + 2*s + 2*kappa/eta := by
  classical
  have hsize (A : Allocation n m) (hA : A ∈ T) (i : Fin n) :
      L ≤ (bundle A i).card ∧ (bundle A i).card ≤ H := by
    exact_mod_cast hf A hA i
  have hforced (A : Allocation n m) (hA : A ∈ T) (i : Fin n) (hξ : ξ i < -s) :
      (bundle A i).card = L := by
    have hlow := (hsize A hA i).1
    have hn : ξ i < 0 := by linarith only [hξ,hs]
    have hsl := hslack A hA i
    have hedges : 0 ≤ ∑ g ∈ bundle A i, edgeSlack v w ξ p i g :=
      Finset.sum_nonneg fun g _ => edgeSlack_nonneg v w ξ p hd i g
    simp only [rowPenalty, max_eq_right hn.le, max_eq_left (neg_nonneg.mpr hn.le),
      mul_zero, zero_add] at hsl
    by_contra hne
    have hr : (1:ℝ) ≤ (bundle A i).card - (L:ℝ) := by
      exact_mod_cast (show (1:ℤ) ≤ ((bundle A i).card:ℤ)-L by omega)
    have hm := mul_le_mul_of_nonneg_right hr (neg_nonneg.mpr hn.le)
    linarith only [hξ, hm, hsl, hedges]
  let rank (i : Fin n) := if ξ i < -s then L-1 else H-1
  have hrle (i : Fin n) : rank i ≤ H-1 := by
    have ⟨A,hA⟩ := ht
    have ⟨hlA,hhA⟩ := hsize A hA i
    dsimp [rank]; split <;> omega
  have hrsize (A : Allocation n m) (hA : A ∈ T) (i : Fin n) :
      (bundle A i).card ≤ rank i + 1 := by
    unfold rank
    split
    · next h => rw [hforced A hA i h]; omega
    · have hhA := (hsize A hA i).2
      omega
  let beta (i : Fin n) := T.sup' ht (fun A => lowerPrefix p (bundle A i) (H-1))
  refine ⟨beta, ?_⟩
  intro A hA i j
  have hj : (bundle A j).card ≤ H-1+1 := by have := (hsize A hA j).2; omega
  obtain ⟨⟨G,hG,hGcard,hg⟩,_⟩ := lowerPrefix_realized p _ (H-1) hj
  obtain ⟨⟨C,hC,hCcard,hc⟩,_⟩ := upperPrefix_realized p _ (rank i) (hrsize A hA i)
  have htarget : (∑ g ∈ bundle A j \ G, p g) ≤ beta j := by
    rw [← hg]
    exact Finset.le_sup' (fun B => lowerPrefix p (bundle B j) (H-1)) hA
  have hown : beta i ≤ (∑ g ∈ bundle A i \ C, p g) + 2*kappa/eta := by
    rw [← hc]
    apply Finset.sup'_le
    intro B hB
    obtain ⟨⟨D,hD,hDcard,hv⟩,_⟩ := lowerPrefix_realized p _ (rank i) (hrsize B hB i)
    have hbh : (bundle B i).card ≤ H-1+1 := by have := (hsize B hB i).2; omega
    have hlo := (lowerPrefix_realized p _ _ hbh).2 D hD (hDcard.trans (hrle i))
    rw [← hv] at hlo
    exact hlo.trans (nearScore_endpoint_comparison L H H v w p eta kappa heta B A
      (hf B hB) (hf A hA) (hnear B hB) (hnear A hA) i _ (by have := hrle i; omega))
  refine ⟨C, G, hC, hG, ?_⟩
  have hrem (X D : Finset (Fin m)) (hD : CanDeleteOne D X) :
      X.card ≤ (X \ D).card+1 := by
    have := Finset.card_sdiff_add_card_eq_card hD.1
    have := hD.2
    omega
  have hcapacity := remaining_charge L H (bundle A i).card (bundle A j).card
    (bundle A i \ C).card (bundle A j \ G).card (ξ i) s
    (hsize A hA i).1 (hsize A hA i).2 (hsize A hA j).1 hGcard hH
    (Finset.card_le_card Finset.sdiff_subset) (hrem _ _ hC) (hrem _ _ hG)
    (fun h => by simpa [rank,h] using hCcard) (fun h => hl h i) hs
  have hval := value_comparison v w ξ p hd i (bundle A i \ C) (bundle A j \ G)
    (bundle A i) Finset.sdiff_subset
  linarith only [hval,hcapacity,htarget,hown,hslack A hA i]

end FairDivision.FE.MixedManna.Interval
