import FairDivision.Cake.Algorithms.WeightedTwo
import FairDivision.Cake.Allocation.Rounding

/-! Schedule the positive weights in increasing agent order, with a fixed insertion ratio for
all the owner's calls during that insertion. Keep original weights and use the accumulated
prefix to normalize the running guarantees. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.Cake.InsertionWeights

open MeasureTheory Set
open scoped BigOperators
open FairDivision.Cake.WeightedTwo (splitFactor)
open FairDivision.Cake.Rounding (prefixSum)

abbrev Roster (n : ℕ) := Σ k : ℕ, (Fin k → Agent n) × (Fin k → ℝ)

def positiveSupport {n : ℕ} (f : Agent n → ℝ) : Finset (Agent n) :=
  Finset.univ.filter fun i => 0 < f i

def WeightSumOK {n : ℕ} (kind : Kind) (f : Agent n → ℝ) : Prop :=
  match kind with
  | .cake => ∑ i, f i ≤ 1
  | .burntCake => ∑ i, f i = 1

def splitCount (n : ℕ) : ℕ := n * (n - 1) / 2

def bundle {n : ℕ} (f : Agent n → ℝ) : Roster n :=
  let s := positiveSupport f
  let order := s.orderEmbOfFin rfl
  ⟨s.card,order,f ∘ order⟩

def ratio {m : ℕ} (w : Fin m → ℝ) (j : Fin m) : ℝ :=
  prefixSum w j.val / prefixSum w (j.val+1)

private theorem measurable_support {n : ℕ} : Measurable (@positiveSupport n) := by
  apply measurable_finset_iff.2
  intro i
  apply measurableSet_setOfPred.1
  simp only [positiveSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  exact measurableSet_lt measurable_const (measurable_pi_apply i)

private theorem measurable_sigmaMk {ι : Type*} {F : ι → Type*}
    [m : ∀ j, MeasurableSpace (F j)] (j : ι) : Measurable (@Sigma.mk ι F j) :=
  Measurable.of_le_map (iInf_le (fun k => (m k).map (Sigma.mk k)) j)

theorem measurable_bundle (n : ℕ) : Measurable (@bundle n) := by
  let F (k : ℕ) := (Fin k → Agent n) × (Fin k → ℝ)
  let select (z : Finset (Agent n) × (Agent n → ℝ)) : Sigma F :=
    let e := z.1.orderEmbOfFin rfl
    ⟨z.1.card,e,z.2 ∘ e⟩
  have hm : Measurable select := by
    apply measurable_from_prod_countable_right
    intro s
    have hs := @measurable_sigmaMk ℕ F (fun _ => inferInstance) s.card
    let e : Fin s.card → Agent n := s.orderEmbOfFin rfl
    have hf : Measurable (fun f : Agent n → ℝ => (e,fun j : Fin s.card => f (e j))) :=
      measurable_const.prodMk (Measurable.of_eval fun j => measurable_pi_apply (e j))
    exact hs.comp hf
  exact hm.comp (measurable_support.prodMk measurable_id)

theorem bundle_spec {n : ℕ} (f : Agent n → ℝ) (hn : ∀ i, 0 ≤ f i) :
    let B := bundle f
    StrictMono B.2.1 ∧ Set.range B.2.1 = ↑(positiveSupport f) ∧
      (∀ j, B.2.2 j = f (B.2.1 j)) ∧ (∑ j, B.2.2 j) = ∑ i, f i := by
  let s := positiveSupport f
  let e := s.orderEmbOfFin rfl
  refine ⟨e.strictMono,Finset.range_orderEmbOfFin _ _,fun _ => rfl,?_⟩
  calc
    (∑ j, (bundle f).2.2 j) = ∑ i ∈ Finset.univ.image e, f i := by
      rw [Finset.sum_image (fun a _ b _ he => e.injective he)]
      rfl
    _ = ∑ i ∈ s, f i := by rw [Finset.image_orderEmbOfFin_univ]
    _ = ∑ i, f i := by
      unfold s positiveSupport
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hp : 0 < f i
      · rw [ite_eq_left hp]
      · rw [ite_eq_right hp]
        exact le_antisymm (hn i) (le_of_not_gt hp)

private theorem measurable_prefixSum (m t : ℕ) : Measurable (fun w : Fin m → ℝ => prefixSum w t) := by
  unfold Rounding.prefixSum
  apply Finset.measurable_sum
  intro j _
  by_cases hj : j < m
  · simp only [Rounding.extend,dite_eq_left hj]
    exact measurable_pi_apply (X := fun _ : Fin m => ℝ) ⟨j,hj⟩
  · simp [Rounding.extend,hj]

theorem measurable_ratio (m : ℕ) : Measurable (fun z : (Fin m → ℝ) × Fin m => ratio z.1 z.2) := by
  apply measurable_from_prod_countable_left
  intro j
  exact (measurable_prefixSum m j.val).div (measurable_prefixSum m (j.val+1))

theorem ratios {m : ℕ} (w : Fin m → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hmin : ∀ i, 1/M ≤ w i) (htot : ∑ i, w i ≤ 1) (j : Fin m) (hj : 0 < j.val) :
    0 < ratio w j ∧ ratio w j < 1 ∧
      1/M ≤ ratio w j ∧ 1/M ≤ 1-ratio w j ∧ splitFactor (ratio w j) ≤ M ∧
      1-ratio w j = w j / prefixSum w (j.val+1) ∧
      ∀ i : Fin m, ratio w j * (w i / prefixSum w j.val) = w i / prefixSum w (j.val+1) := by
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hs : 0 < 1/M := one_div_pos.2 hMp
  have hw (i : Fin m) : 0 < w i := hs.trans_le (hmin i)
  have hm := Rounding.prefixSum_mono w fun i => (hw i).le
  let p := prefixSum w j.val
  let t := prefixSum w (j.val+1)
  have hpre : 1/M ≤ p := by
    let k : Fin m := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
    have hk : prefixSum w 1 = w k := by
      rw [Rounding.prefixSum_succ w k.isLt,Rounding.prefixSum_zero,zero_add]
    exact (hmin k).trans (hk ▸ hm hj)
  have hp : 0 < p := hs.trans_le hpre
  have hstep : t = p + w j := Rounding.prefixSum_succ w j.isLt
  have ht : 0 < t := by rw [hstep]; exact add_pos hp (hw j)
  have ht₁ : t ≤ 1 := (hm (Nat.succ_le_of_lt j.isLt)).trans (Rounding.prefixSum_total w ▸ htot)
  have hfrac : 1-ratio w j = w j / t := by
    change 1-p/t = _
    have ha : p/t + w j/t = 1 := by rw [← add_div,← hstep,div_self ht.ne']
    linarith
  have hmul : (1/M)*t ≤ 1/M := mul_le_of_le_one_right hs.le ht₁
  have hl : 1/M ≤ ratio w j := (le_div_iff₀ ht).2 (hmul.trans hpre)
  have hr : 1/M ≤ 1-ratio w j := hfrac ▸ (le_div_iff₀ ht).2 (hmul.trans (hmin j))
  refine ⟨hs.trans_le hl, by linarith [hs.trans_le hr],hl,hr,?_,hfrac,?_⟩
  · have hk : 1/M ≤ min (ratio w j) (1-ratio w j) := le_min hl hr
    have hkp : 0 < min (ratio w j) (1-ratio w j) := hs.trans_le hk
    have hd : 1/min (ratio w j) (1-ratio w j) ≤ M := (div_le_iff₀ hkp).2 (by
      have h := (div_le_iff₀ hMp).1 hk
      simpa only [mul_comm] using h)
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.2 hkp)
    unfold splitFactor
    linarith
  · intro i
    change (p/t)*(w i/p) = w i/t
    field_simp

theorem support_bound {m : ℕ} (w : Fin m → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hmin : ∀ i, 1/M ≤ w i) (htot : ∑ i, w i ≤ 1) : (m : ℝ) ≤ M := by
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hsum : (∑ _ : Fin m, 1/M) ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => hmin i
  have hprod : (m : ℝ)/M ≤ 1 := by simpa [div_eq_mul_inv] using hsum.trans htot
  simpa using (div_le_iff₀ hMp).1 hprod

theorem splitCount_succ (k : ℕ) : splitCount (k+1) = splitCount k + k :=
  Nat.triangle_succ k

theorem insertion_budget (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (M : ℝ)
    (hM : 1 ≤ M) (hm : (m : ℝ) ≤ M) :
    ∑ j ∈ Finset.range m, (2*(1+6*(splitCount j : ℝ)) + (j : ℝ)*(C*M+1)) ≤ (15+C)*M^3 := by
  have hMp : 0 ≤ M := zero_le_one.trans hM
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (15+C)*M^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hj).le
      have hjM := hjm.trans hm
      have hsj : (splitCount j : ℝ) ≤ (j : ℝ)^2 := by
        have h : splitCount j ≤ j*j :=
          (Nat.div_le_self (j*(j-1)) 2).trans (Nat.mul_le_mul_left j (Nat.sub_le _ _))
        exact_mod_cast (show splitCount j ≤ j^2 by simpa [pow_two] using h)
      have hJM : (j : ℝ)^2 ≤ M^2 := by gcongr
      have h1M : M ≤ M^2 := by nlinarith [mul_nonneg hMp (sub_nonneg.2 hM)]
      have hc : 0 ≤ C*M+1 := by positivity
      have hl := mul_le_mul_of_nonneg_right hjM hc
      nlinarith
    _ = (m : ℝ)*((15+C)*M^2) := by simp
    _ ≤ M*((15+C)*M^2) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

end FairDivision.Cake.InsertionWeights
