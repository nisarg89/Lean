import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.Integrality
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.Prices
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ScoreBounds
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.Grid
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.IntegralAllocationPolytopeGap
import Algorithms.Complexity.Kuhn.Triangulation.SpernerLatticeN
import FairDivision.Computation.Optimization.Convexity.FiniteCompactApproximation
import FairDivision.Computation.Optimization.Flow.FlowConsolidation
import FairDivision.Computation.Optimization.Convexity.SwapWelfare
import FairDivision.Computation.Optimization.Convexity.SimplexWeightBounds

/-! Quantitative interval witnesses. The ordered-coordinate chamber of the cube is
a triangulation of the simplex. The existing Kuhn lattice supplies its actual cells
and boundary-respecting colors. A fully labeled cell returns one of its own vertex
allocations. The allocation need not be optimal at the other vertices. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval

open CRNT.Analysis.SpernerN

def ApproxDeletions {n m : ℕ} (v : Fin n → Fin m → ℝ) (A : Allocation n m)
    (error : ℝ) : Prop :=
  ∀ i j, ∃ C G, CanDeleteOne C (bundle A i) ∧ CanDeleteOne G (bundle A j) ∧
    additiveValue v i (bundle A j \ G) ≤ additiveValue v i (bundle A i \ C) + error

/-- Ordinary EF[1,1] allows both agents' deletions to be omitted, even
when their bundles attain the upper quota. -/
noncomputable def envyResidual {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) (i j : Fin n) : ℝ :=
  additiveValue v i (bundle A j) - additiveValue v i (bundle A i) -
    Optimization.prefixBest (v i) (bundle A j) 1 -
    Optimization.prefixBest (fun g => -v i g) (bundle A i) 1

/-- The scalar residual is attained by two actual optional deletions and
is a lower bound on every permitted residual comparison. -/
theorem envyResidual_is_min {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) (i j : Fin n) :
    (∃ C G, CanDeleteOne C (bundle A i) ∧ CanDeleteOne G (bundle A j) ∧
      envyResidual v A i j = additiveValue v i (bundle A j \ G) - additiveValue v i (bundle A i \ C)) ∧
    (∀ C G, CanDeleteOne C (bundle A i) → CanDeleteOne G (bundle A j) →
      envyResidual v A i j ≤ additiveValue v i (bundle A j \ G) - additiveValue v i (bundle A i \ C)) := by
  classical
  have hbest (f : Fin m → ℝ) (X : Finset (Fin m)) :
      ∃ D, CanDeleteOne D X ∧ Optimization.prefixBest f X 1 = ∑ g ∈ D, f g := by
    obtain ⟨D,hD,he⟩ := Finset.exists_mem_eq_sup' (Optimization.prefixCandidates_nonempty X 1)
      (fun D => ∑ g ∈ D, f g)
    exact ⟨D, by simpa [CanDeleteOne, Optimization.prefixCandidates] using hD, he⟩
  have hle (f : Fin m → ℝ) (D X : Finset (Fin m)) (hd : CanDeleteOne D X) :
      (∑ g ∈ D, f g) ≤ Optimization.prefixBest f X 1 :=
    Finset.le_sup' (fun D => ∑ g ∈ D, f g)
      (by simpa [CanDeleteOne, Optimization.prefixCandidates] using hd :
        D ∈ Optimization.prefixCandidates X 1)
  have split (D X : Finset (Fin m)) (hD : CanDeleteOne D X) :
      additiveValue v i (X \ D) + additiveValue v i D = additiveValue v i X :=
    Finset.sum_sdiff (f := v i) hD.1
  constructor
  · obtain ⟨C,hC,hc⟩ := hbest (fun g => -v i g) (bundle A i)
    obtain ⟨G,hG,hg⟩ := hbest (v i) (bundle A j)
    refine ⟨C,G,hC,hG,?_⟩
    simp only [envyResidual,hc,hg,Finset.sum_neg_distrib]
    change _ - additiveValue v i G - (-additiveValue v i C) = _
    linarith only [split C _ hC,split G _ hG]
  · intro C G hC hG
    have hg := hle (v i) G _ hG
    have hc := hle (fun g => -v i g) C _ hC
    rw [Finset.sum_neg_distrib] at hc
    change additiveValue v i G ≤ _ at hg
    change -additiveValue v i C ≤ _ at hc
    unfold envyResidual
    linarith only [hg,hc,split C _ hC,split G _ hG]

theorem approxDeletions_iff_residual {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) (e : ℝ) : ApproxDeletions v A e ↔ ∀ i j, envyResidual v A i j ≤ e := by
  constructor
  · intro h i j
    obtain ⟨C,G,hC,hG,hle⟩ := h i j
    have hmin := (envyResidual_is_min v A i j).2 C G hC hG
    linarith
  · intro h i j
    obtain ⟨C,G,hC,hG,he⟩ := (envyResidual_is_min v A i j).1
    exact ⟨C,G,hC,hG,by linarith only [he,h i j]⟩

theorem envyResidual_le_raw {n m : ℕ} (v : Fin n → Fin m → ℝ) (A : Allocation n m)
    (i j : Fin n) : envyResidual v A i j ≤
      additiveValue v i (bundle A j) - additiveValue v i (bundle A i) := by
  simpa using (envyResidual_is_min v A i j).2 ∅ ∅ (by simp [CanDeleteOne]) (by simp [CanDeleteOne])

theorem envyResidual_abs_le {n m : ℕ} (v : Fin n → Fin m → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ i g, |v i g| ≤ V) (A : Allocation n m) (i j : Fin n) :
    |envyResidual v A i j| ≤ 2*m*V := by
  have sumBound (X : Finset (Fin m)) : |additiveValue v i X| ≤ (m : ℝ)*V := by
    have hcard : (X.card : ℝ) ≤ m := by exact_mod_cast (by simpa using X.card_le_univ : X.card ≤ m)
    calc
      _ ≤ ∑ g ∈ X, |v i g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ X, V := Finset.sum_le_sum (fun g _ => hv i g)
      _ = (X.card : ℝ)*V := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hV
  obtain ⟨C,G,_,_,he⟩ := (envyResidual_is_min v A i j).1
  rw [he]
  have ht := abs_sub (additiveValue v i (bundle A j \ G)) (additiveValue v i (bundle A i \ C))
  linarith only [ht,sumBound (bundle A j \ G),sumBound (bundle A i \ C)]

def WelfareLossAtMost {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℝ)
    (weights : Fin n → ℝ) (A : Allocation n m) (error : ℝ) : Prop :=
  ∀ x, FractionalFeasible lo hi x → Optimization.weightedWelfare v weights x ≤
    Optimization.weightedWelfare v weights (integralFractional A) + error


/-- Deletions are chosen afresh for each tolerance. Their finiteness makes
the set of admissible errors closed. -/
theorem isClosed_approxDeletions {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) : IsClosed {e : ℝ | ApproxDeletions v A e} := by
  classical
  simp only [ApproxDeletions, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iUnion_of_finite fun C => isClosed_iUnion_of_finite fun G =>
      isClosed_const.inter (isClosed_const.inter
        (isClosed_le continuous_const (continuous_const.add continuous_id)))

/-- Remove the final tolerance while keeping any property of the selected
allocation, including fractional Pareto optimality on the full interval. -/
theorem exact_deletions_of_arbitrary_tolerance {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (P : Allocation n m → Prop)
    (h : ∀ e : ℝ, 0 < e → ∃ A, P A ∧ ApproxDeletions v A e) :
    ∃ A, P A ∧ IsEF11 (additiveAsBundleValue v) A := by
  classical
  let S := {e : ℝ | ∃ A, P A ∧ ApproxDeletions v A e}
  have hc : IsClosed S := by
    dsimp only [S]
    rw [Set.ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro A
    rw [Set.ofPred_and]
    exact isClosed_const.inter (isClosed_approxDeletions v A)
  have hs : Set.Ioi (0 : ℝ) ⊆ S := fun e he => h e he
  have hzero : (0 : ℝ) ∈ S := by
    apply hc.closure_subset_iff.mpr hs
    simp
  obtain ⟨A, hP, hA⟩ := hzero
  exact ⟨A, hP, by simpa [ApproxDeletions, IsEF11, additiveAsBundleValue] using hA⟩


/-- At a fixed positive bias, taking the mesh error to zero preserves a
uniformly positive supporting vector and the chosen vertex allocation. -/
theorem supported_of_vertex_approximations {n m : ℕ} (lo hi : ℤ)
    (v : Fin n → Fin m → ℝ) (rho gamma slope : ℝ) (hr : 0 < rho)
    (h : ∀ e : ℝ, 0 < e →
      ∃ (A : Allocation n m) (t : ℝ) (w : Fin n → ℝ),
        0 ≤ t ∧ t ≤ 1 ∧ t ≤ e ∧ IntegralFeasible lo hi A ∧
        (∑ i, w i) = 1 ∧ (∀ i, rho ≤ w i ∧ w i ≤ 1) ∧
        WelfareLossAtMost lo hi v w A (t / 4) ∧ ApproxDeletions v A (gamma + slope * t)) :
    ∃ (A : Allocation n m) (w : Fin n → ℝ),
      IntegralFeasible lo hi A ∧ (∑ i, w i) = 1 ∧ (∀ i, rho ≤ w i) ∧
      Supported lo hi v (integralFractional A) w ∧ ApproxDeletions v A gamma := by
  classical
  let X := ℝ × (Fin n → ℝ)
  let loBox : X := (0, fun _ => rho)
  let hiBox : X := (1, fun _ => 1)
  let K (A : Allocation n m) : Set X := Set.Icc loBox hiBox ∩
    {z | IntegralFeasible lo hi A ∧ (∑ i, z.2 i) = 1 ∧
      WelfareLossAtMost lo hi v z.2 A (z.1 / 4) ∧ ApproxDeletions v A (gamma + slope * z.1)}
  have hW (x : Fin n → Fin m → ℝ) : Continuous
      (fun z : X => Optimization.weightedWelfare v z.2 x) := by
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul continuous_const)
  have hK (A : Allocation n m) : IsCompact (K A) := by
    apply isCompact_Icc.inter_right
    simp only [Set.ofPred_and]
    apply isClosed_const.inter
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_snd)
    apply IsClosed.inter
    · simp only [WelfareLossAtMost, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (hW x) ((hW _).add (continuous_fst.div_const _))
    · exact (isClosed_approxDeletions v A).preimage
        (continuous_const.add (continuous_const.mul continuous_fst))
  obtain ⟨A, ⟨t, w⟩, hmem, ht⟩ :=
    Optimization.exists_zero_in_finite_compact_family K hK (fun _ z => z.1)
      (fun _ => continuous_fst) (fun _ _ hz => hz.1.1.1) (by
        intro e he
        obtain ⟨A, t, w, ht, ht1, hte, hA, hs, hw, hW', hD⟩ := h e he
        refine ⟨A, (t, w), ⟨?_, hA, hs, hW', hD⟩, hte⟩
        exact ⟨⟨ht, fun i => (hw i).1⟩, ht1, fun i => (hw i).2⟩)
  change t = 0 at ht
  subst t
  obtain ⟨hb, hA, hs, hmax, hD⟩ := hmem
  refine ⟨A, w, hA, hs, hb.1.2, ⟨fun i => hr.trans_le (hb.1.2 i), ?_⟩, ?_⟩
  · intro y hy
    simpa using hmax y hy
  · simpa using hD

/-- A positive edge crosses a potential threshold with no entering flow.
An additive lower bound on the divergences therefore bounds every edge. -/
theorem ordered_edge_le {n : ℕ} (F : Fin n → Fin n → ℝ) (psi : Fin n → ℝ)
    (chi : ℝ) (hc : 0 ≤ chi) (hn : ∀ i j, 0 ≤ F i j)
    (hord : ∀ i j, 0 < F i j → psi i < psi j)
    (hd : ∀ i, -chi ≤ Optimization.orderedFlowDivergence (fun _ : Unit => F) () i)
    (i j : Fin n) : F i j ≤ (n : ℝ) * chi := by
  classical
  by_cases he : 0 < F i j
  · let S := Finset.univ.filter fun t => psi t ≤ psi i
    let div := Optimization.orderedFlowDivergence (fun _ : Unit => F) ()
    have hi : i ∈ S := by simp [S]
    have hj : j ∈ Sᶜ := by simpa [S] using hord i j he
    have incoming (a : Fin n) (ha : a ∈ S) :
        (∑ b ∈ Sᶜ, F b a) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hpa : psi a ≤ psi i := (Finset.mem_filter.mp ha).2
      have hpb : psi i < psi b := by simpa [S] using hb
      exact le_antisymm (le_of_not_gt fun h => (hord _ _ h).not_ge (hpa.trans hpb.le)) (hn _ _)
    have hcut : (∑ a ∈ S, div a) = ∑ a ∈ S, ∑ b ∈ Sᶜ, F a b := by
      have hd' (a : Fin n) (ha : a ∈ S) : div a =
          ((∑ b ∈ S, F a b) - ∑ b ∈ S, F b a) + ∑ b ∈ Sᶜ, F a b := by
        change (∑ b, F a b) - (∑ b, F b a) = _
        rw [← S.sum_add_sum_compl (F a), ← S.sum_add_sum_compl (fun b => F b a), incoming a ha]
        ring
      rw [Finset.sum_congr rfl hd', Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hnested : (∑ a ∈ S, ∑ b ∈ S, F b a) = ∑ a ∈ S, ∑ b ∈ S, F a b := Finset.sum_comm
      rw [hnested, sub_self, zero_add]
    have edge : F i j ≤ ∑ a ∈ S, ∑ b ∈ Sᶜ, F a b :=
      (Finset.single_le_sum (fun b _ => hn i b) hj).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) hi)
    have hzero := Optimization.sum_orderedFlowDivergence_eq_zero (fun _ : Unit => F) ()
    change ∑ a, div a = 0 at hzero
    rw [← S.sum_add_sum_compl div] at hzero
    have hcl : (∑ _a ∈ Sᶜ, -chi) ≤ ∑ a ∈ Sᶜ, div a := Finset.sum_le_sum fun a _ => hd a
    have hcard : (Sᶜ.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by simpa using Sᶜ.card_le_univ : Sᶜ.card ≤ n)
    have hm := mul_le_mul_of_nonneg_right hcard hc
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg] at hcl
    linarith
  · exact (le_of_not_gt he).trans (mul_nonneg (Nat.cast_nonneg _) hc)

/-- The selected vertex retains its own allocation and its own welfare guarantee. -/
noncomputable def envyFlow {n m : ℕ} (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (gamma delta : ℝ) (A : Allocation n m) (i j : Fin n) : ℝ :=
  max (w i * envyResidual v A i j + gamma*(w j-w i)-2*delta) 0

theorem exists_fair_vertex_of_near_min_labels {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w beta : Fin n → ℝ) (rho gamma delta chi : ℝ)
    (hr : 0 < rho) (hg : 0 ≤ gamma) (hd : 0 ≤ delta) (hc : 0 ≤ chi)
    (hw : ∀ i, rho ≤ w i) (A : Fin n → Allocation n m)
    (hprices : ∀ a i j, w i * envyResidual v (A a) i j ≤ beta j-beta i+2*delta)
    (hmin : ∀ a k, Optimization.orderedFlowDivergence (envyFlow v w gamma delta) (A a) a ≤
      Optimization.orderedFlowDivergence (envyFlow v w gamma delta) (A a) k + chi) :
    ∃ a, ApproxDeletions v (A a) (gamma+(2*delta+n*chi)/rho) := by
  classical
  let F := envyFlow v w gamma delta
  let psi := fun i => beta i + gamma*w i
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) psi
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hnon (k i j : Fin n) : 0 ≤ F (A k) i j := le_max_right _ _
  have hord (k i j : Fin n) (h : 0 < F (A k) i j) : psi i < psi j := by
    have hpos : 0 < w i * envyResidual v (A k) i j + gamma*(w j-w i)-2*delta :=
      (lt_max_iff.mp h).resolve_right (lt_irrefl 0)
    dsimp [psi]
    linarith only [hpos,hprices k i j]
  have hin (k : Fin n) : F (A a) k a = 0 := by
    apply le_antisymm _ (hnon a k a)
    exact le_of_not_gt fun h => (hord a k a h).not_ge (ha _ (Finset.mem_univ k))
  have hda : 0 ≤ Optimization.orderedFlowDivergence F (A a) a := by
    unfold Optimization.orderedFlowDivergence
    simp only [hin, Finset.sum_const_zero,sub_zero]
    exact Finset.sum_nonneg fun j _ => hnon a a j
  have hdiv (k : Fin n) : -chi ≤ Optimization.orderedFlowDivergence (fun _ : Unit => F (A a)) () k := by
    change -chi ≤ Optimization.orderedFlowDivergence F (A a) k
    linarith only [hda,hmin a k]
  refine ⟨a,(approxDeletions_iff_residual _ _ _).2 ?_⟩
  intro i j
  have hef := ordered_edge_le (F (A a)) psi chi hc (hnon a) (hord a) hdiv i j
  have hraw : w i*envyResidual v (A a) i j + gamma*(w j - w i)-2*delta ≤ F (A a) i j :=
    le_max_left _ _
  have hpos := hr.trans_le (hw i)
  have hzero := mul_nonneg hg (hr.le.trans (hw j))
  have hnum : 0 ≤ 2*delta + n*chi := by positivity
  have hstep : envyResidual v (A a) i j - gamma ≤ (2*delta+n*chi)/w i := by
    apply (le_div_iff₀ hpos).2
    linarith only [hraw,hef,hzero]
  have hbound := div_le_div_of_nonneg_left hnum hr (hw i)
  linarith only [hstep,hbound]

noncomputable def supportFloor (n m : ℕ) (V gamma : ℝ) : ℝ :=
  gamma / (4 * n * (gamma + n * (2 * m * V)))

theorem outside_divergence {n m : ℕ} (hn : 0 < n) (lo hi : ℤ)
    (v : Fin n → Fin m → ℝ) (w : stdSimplex ℝ (Fin n))
    (V rho gamma delta : ℝ) (hV : 0 ≤ V) (hv : ∀ i g, |v i g| ≤ V)
    (hr : 0 ≤ rho) (hg : 0 ≤ gamma) (hd : 0 ≤ delta) (hw : ∀ i, rho ≤ w.1 i)
    (hmargin : rho*(gamma+((n:ℝ)+1)*(2*m*V)) + (2+(n:ℝ)/4)*delta < gamma/n)
    (A : Allocation n m) (hA : IntegralFeasible lo hi A)
    (hloss : WelfareLossAtMost lo hi v w.val A (delta/4)) (i : Fin n) (hwi : w.val i = rho) :
    0 < Optimization.orderedFlowDivergence (envyFlow v w.val gamma delta) A i := by
  classical
  let B : ℝ := 2*m*V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hraw (X : Finset (Fin m)) :
      |additiveValue v i X| ≤ m*V := by
    have hc : (X.card : ℝ) ≤ m := by exact_mod_cast (by simpa using X.card_le_univ : X.card ≤ m)
    calc
      _ ≤ ∑ g ∈ X, |v i g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ X, V := Finset.sum_le_sum (fun g _ => hv i g)
      _ = (X.card:ℝ)*V := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hV
  let F := envyFlow v w.val gamma delta A
  have hin (k : Fin n) : F k i ≤ delta/4+rho*B := by
    have hbd : 0 ≤ delta/4+rho*B := by positivity
    apply max_le _ hbd
    by_cases hki : k = i
    · subst k
      have he := envyResidual_le_raw v A i i
      rw [sub_self] at he
      have hp := mul_nonpos_of_nonneg_of_nonpos (hr.trans (hw i)) he
      linarith only [hp,hd,hbd]
    · have hsw : IntegralFeasible lo hi (Optimization.swapBundles A k i) := by
        intro j
        by_cases hjk : j = k
        · subst j; rw [Optimization.bundle_swapBundles_left]; exact hA i
        by_cases hji : j = i
        · subst j; rw [Optimization.bundle_swapBundles_right]; exact hA k
        rw [Optimization.bundle_swapBundles_other A k i j hjk hji]
        exact hA j
      have hgain := hloss _ ((integralFractional_feasible_iff _ _ _).2 hsw)
      have hid := Optimization.weightedWelfare_swapBundles v w.val A k i hki
      have he := mul_le_mul_of_nonneg_left (envyResidual_le_raw v A k i) (hr.trans (hw k))
      have hb : -B ≤ additiveValue v i (bundle A k)-additiveValue v i (bundle A i) := by
        dsimp [B]
        linarith only [(abs_le.mp (hraw (bundle A k))).1,(abs_le.mp (hraw (bundle A i))).2]
      have hb' := mul_le_mul_of_nonneg_left hb hr
      have hdes := mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr (hw k))
      rw [hwi] at hid ⊢
      linarith only [hid,hgain,he,hb',hdes,hd]
  obtain ⟨a,ha⟩ := Optimization.exists_simplex_coordinate_ge_inv hn w
  have hlow := (abs_le.mp (envyResidual_abs_le v V hV hv A i a)).1
  have hout : gamma*(1/(n:ℝ)-rho)-rho*B-2*delta ≤ F i a := by
    apply le_trans _ (le_max_left _ _)
    rw [hwi]
    have hc := mul_le_mul_of_nonneg_left (sub_le_sub_right ha rho) hg
    have hvlo := mul_le_mul_of_nonneg_left hlow hr
    dsimp [B] at *
    linarith only [hc,hvlo]
  have houtsum := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
    (f := F i) (fun j _ => le_max_right _ _) (Finset.mem_univ a)
  have hinsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun k _ => hin k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hinsum
  change 0 < (∑ j, F i j) - ∑ j, F j i
  change rho*(gamma+((n:ℝ)+1)*B)+(2+(n:ℝ)/4)*delta < gamma/n at hmargin
  simp only [div_eq_mul_inv] at hmargin
  simp only [one_div] at hout
  linarith only [hinsum,houtsum,hout,hmargin]

theorem supportFloor_margin {n m : ℕ} (hn : 0 < n) (V gamma delta : ℝ)
    (hV : 0 ≤ V) (hg : 0 < gamma) (hd : 0 ≤ delta)
    (hsmall : delta ≤ gamma / (4*(n:ℝ)*((n:ℝ)+2))) :
    0 < supportFloor n m V gamma ∧ (n:ℝ)*supportFloor n m V gamma < 1 ∧
      supportFloor n m V gamma * (gamma+((n:ℝ)+1)*(2*m*V)) +
        (2+(n:ℝ)/4)*delta < gamma/n := by
  let B : ℝ := 2*m*V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hone : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : 0 < gamma+n*B := by positivity
  have hr : 0 < supportFloor n m V gamma := by
    change 0 < gamma / (4*(n:ℝ)*(gamma+n*B))
    positivity
  have hkey : supportFloor n m V gamma*(gamma+n*B) = gamma/(4*n) := by
    unfold supportFloor
    dsimp [B] at *
    field_simp
  refine ⟨hr,?_,?_⟩
  · have hb := mul_nonneg (show 0 ≤ n*B by positivity) hr.le
    have hf := (eq_div_iff (by positivity : 4*(n:ℝ) ≠ 0)).mp hkey
    have hnr : n*supportFloor n m V gamma ≤ 1/4 := by
      apply le_of_mul_le_mul_right (a := gamma) _ hg
      have hm := mul_nonneg (show 0 ≤ 4*(n:ℝ) by positivity) hb
      nlinarith only [hf,hm]
    linarith
  · change supportFloor n m V gamma * (gamma+((n:ℝ)+1)*B) +
        (2+(n:ℝ)/4)*delta < gamma/n
    have hb := mul_nonneg (sub_nonneg.mpr hone) hB
    have hcap : gamma+((n:ℝ)+1)*B ≤ 2*(gamma+n*B) := by nlinarith only [hb,hg]
    have hfirst := mul_le_mul_of_nonneg_left hcap hr.le
    have hfirst' : supportFloor n m V gamma*(gamma+((n:ℝ)+1)*B) ≤ 2*(gamma/(4*n)) := by
      rw [←hkey]; linarith only [hfirst]
    have hsecond := (le_div_iff₀ (by positivity)).mp hsmall
    have hcoef : 2+(n:ℝ)/4 ≤ n+2 := by linarith only [hn']
    have hh : (2+(n:ℝ)/4)*delta ≤ gamma/(4*n) := by
      apply (le_div_iff₀ (by positivity)).2
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hd)
        (show 0 ≤ 4*(n:ℝ) by positivity)
      linarith only [hm,hsecond]
    have hfinal : 3*(gamma/(4*n)) < gamma/n := by
      field_simp; linarith
    linarith only [hfirst',hh,hfinal]

noncomputable def vertexWeights {d mesh : ℕ} (rho : ℝ) (p : Pt d mesh) : Fin (d + 1) → ℝ :=
  fun i => rho + (1 - (d + 1 : ℕ) * rho) * realize p i

/-- Mathematical finite-cell property. The separate A2 contract requires a real
finite polynomial search reduction on binary input. -/
theorem finite_cell_witness {d m : ℕ} (lo hi : ℤ) (ha : Admissible (d+1) m lo hi)
    (v : Fin (d+1) → Fin m → ℝ) (V gamma delta : ℝ) (hV : 1 ≤ V)
    (hv : ∀ i g, |v i g| ≤ V) (hg : 0 < gamma) (hd : 0 < delta)
    (hsmall : delta ≤ min 1 (gamma / (4 * (d+1 : ℕ) * (d+3 : ℕ)))) :
    ∃ mesh : ℕ, 0 < mesh ∧ ∃ (C : SpernerColoring d mesh)
      (A : Pt d mesh → Allocation (d+1) m),
      (∀ p, IntegralFeasible lo hi (A p) ∧ WelfareLossAtMost lo hi v
        (vertexWeights (supportFloor (d+1) m V gamma) p) (A p) (delta / 4)) ∧
      ∀ c : Cell d mesh, (∀ i, ∃ k, C.color (c.vertex k) = i) →
        ∃ k, ApproxDeletions v (A (c.vertex k))
          (gamma + 3 * delta / supportFloor (d+1) m V gamma) := by
  classical
  let n := d+1
  have hn : 0 < n := Nat.succ_pos _
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hV0 := (by linarith only [hV] : 0 ≤ V)
  let rho := supportFloor n m V gamma
  have hsmall' : delta ≤ gamma/(4*(n:ℝ)*((n:ℝ)+2)) := by
    convert (hsmall.trans (min_le_right _ _)) using 1 <;> push_cast <;> dsimp [n] <;> push_cast <;> ring
  obtain ⟨hr,hrN,hmargin⟩ := supportFloor_margin (m := m) hn V gamma delta hV0 hg hd.le hsmall'
  have hr' : 0 < rho := hr
  let S := stdSimplex ℝ (Fin n)
  let α (x : S) := Optimization.simplexWeights rho x
  have hα (i : Fin n) : Continuous (fun x : S => α x i) := Optimization.simplexWeights_continuous _ _
  have hweights (x : S) := shifted_weight_simplex rho hr.le hrN.le x
  have hb (x : S) (i : Fin n) : 0 ≤ α x i ∧ α x i ≤ 1 := by
    exact ⟨(hweights x).1.1 i, (Optimization.simplex_coordinate_bounds ⟨_,(hweights x).1⟩ i).2⟩
  have hvw (x : S) (i : Fin n) (g : Fin m) : |α x i * v i g| ≤ V := by
    rw [abs_mul,abs_of_nonneg (hb x i).1]
    exact (mul_le_mul_of_nonneg_left (hv i g) (hb x i).1).trans
      (by simpa using mul_le_mul_of_nonneg_right (hb x i).2 hV0)
  obtain ⟨L,H,hH,hLH,had,hiff,hfrac⟩ := normalized_quotas hn lo hi ha
  let K := Optimization.dualBoxRadiusAt V
  let D : ℝ := ((n+m:ℕ):ℝ)*K^2
  let P := bonusBound n H K
  have hK : 0 ≤ K := by dsimp [K,Optimization.dualBoxRadiusAt]; linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 1 ≤ P := by dsimp [P,bonusBound]; apply le_add_of_nonneg_right; positivity
  let lam := delta/(4*(1+D))
  let eta := delta/(4*P)
  let kap := eta*delta/4
  let chi := delta/(n:ℝ)
  have hl : 0 < lam := by dsimp [lam]; positivity
  have he : 0 < eta := by dsimp [eta]; positivity
  have hk : 0 < kap := by dsimp [kap]; positivity
  have hc : 0 < chi := by dsimp [chi]; positivity
  have heP : eta*P = delta/4 := by dsimp [eta]; field_simp
  have hlD : lam*D ≤ delta/4 := by
    have heq : lam*(1+D)=delta/4 := by dsimp [lam]; field_simp
    linarith only [heq,hl]
  have he1 : eta ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith only [hP,hsmall.trans (min_le_left _ _)]
  have hkap : kap ≤ delta/4 := by dsimp [kap]; linarith only [mul_le_mul_of_nonneg_right he1 hd.le]
  have heqk : 2*kap/eta = delta/2 := by dsimp [kap]; field_simp; ring
  have hchi : (n:ℝ)*chi = delta := by dsimp [chi]; field_simp
  obtain ⟨z,hz,hopt⟩ := continuous_regularized_prices (L:ℝ) (H:ℝ) (by exact_mod_cast hLH)
    v α hα V hV0 hvw lam hl
  let sc (x : S) := score H v (α x) (z x).2 eta
  let div (x : S) := Optimization.orderedFlowDivergence (envyFlow v (α x) gamma delta)
  choose B hB hmax using fun x : S => exists_score_maximum hn L H had v (α x) (z x).2 eta
  let idx := Sum (Allocation n m) (Allocation n m × Fin n)
  let f (x : S) : idx → ℝ := Sum.elim (sc x) (fun t => div x t.1 t.2)
  have hf (i : idx) : Continuous (fun x : S => f x i) := by
    cases i with
    | inl A => exact continuous_score H v α _ eta (continuous_pi hα) (continuous_snd.comp hz) A
    | inr pair =>
      rcases pair with ⟨A,i⟩
      change Continuous (fun x : S => (∑ j, envyFlow v (α x) gamma delta A i j) -
        ∑ j, envyFlow v (α x) gamma delta A j i)
      have hF (a b : Fin n) : Continuous (fun x : S => envyFlow v (α x) gamma delta A a b) := by
        unfold envyFlow
        exact (((((hα a).mul continuous_const).add (continuous_const.mul ((hα b).sub (hα a)))).sub
          continuous_const).max continuous_const)
      exact (continuous_finsetSum _ (fun j _ => hF i j)).sub (continuous_finsetSum _ (fun j _ => hF j i))
  obtain ⟨N,hN,hclose⟩ := mesh_continuous_family f hf (min (kap/2) (chi/2))
    (lt_min (by positivity) (by positivity))
  let x (p : Pt d N) : S := latticeWeight hN p
  have hel (p : Pt d N) := near_score_bounds hn L H hH had v (α (x p)) V hV0 (hvw (x p))
    lam eta 0 hl.le he.le (z (x p)) (hopt (x p)).1 (hopt (x p)).2.2 (B (x p)) (hB (x p))
    (fun C hC => by simpa using hmax (x p) C hC)
  have hwloss (p : Pt d N) : WelfareLossAtMost lo hi v (α (x p)) (B (x p)) (delta/4) := by
    intro X hX
    have hb' := (hel p).1 _ (hfrac X hX)
    change _ ≤ _ + eta*P+0 at hb'
    linarith only [heP,hb']
  have hmn (p : Pt d N) : ∃ i : Fin n, ∀ k, div (x p) (B (x p)) i ≤ div (x p) (B (x p)) k := by
    obtain ⟨i,_,h⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
      (div (x p) (B (x p))) ⟨0,Finset.mem_univ _⟩
    exact ⟨i,fun k => h k (Finset.mem_univ k)⟩
  choose color minColor using hmn
  let C : SpernerColoring d N := ⟨color, by
    intro p i heqi
    subst i
    by_contra h
    have hzero : p.1 (color p) = 0 := Nat.eq_zero_of_not_pos h
    have hwi : α (x p) (color p) = rho := by
      change rho + (1-(n:ℝ)*rho) * realize p (color p) = _
      simp [realize,hzero]
    have hpos := outside_divergence hn lo hi v ⟨_,(hweights (x p)).1⟩ V rho gamma delta hV0 hv
      hr.le hg.le hd.le (hweights (x p)).2 hmargin (B (x p)) ((hiff _).2 (hB _)) (hwloss p) (color p) hwi
    change 0 < div (x p) (B (x p)) (color p) at hpos
    have hsum := Finset.sum_pos (s := (Finset.univ : Finset (Fin n))) (f := div (x p) (B (x p)))
      (fun j _ => hpos.trans_le (minColor p j)) ⟨0,Finset.mem_univ _⟩
    exact (ne_of_gt hsum) (Optimization.sum_orderedFlowDivergence_eq_zero _ _)⟩
  refine ⟨N,hN,C,fun p => B (x p),fun p => ⟨(hiff _).2 (hB _),hwloss p⟩,?_⟩
  intro c hcfull
  choose k hkColor using hcfull
  let pt (a : Fin n) := c.vertex (k a)
  let B' (a : Fin n) := B (x (pt a))
  let x0 := x (c.vertex 0)
  have scclose (a : Fin n) (A : Allocation n m) : |sc x0 A-sc (x (pt a)) A| < kap/2 :=
    (hclose c 0 (k a) (.inl A)).trans_le (min_le_left _ _)
  have dclose (a i : Fin n) : |div x0 (B' a) i-div (x (pt a)) (B' a) i| < chi/2 :=
    (hclose c 0 (k a) (.inr (B' a,i))).trans_le (min_le_right _ _)
  have near (a : Fin n) (Y : Allocation n m) (hY : IntegralFeasible L H Y) :
      sc x0 Y ≤ sc x0 (B' a)+kap := by
    have hy := hmax (x (pt a)) Y hY
    change sc (x (pt a)) Y ≤ sc (x (pt a)) (B' a) at hy
    linarith only [hy,(abs_lt.mp (scclose a Y)).2,(abs_lt.mp (scclose a (B' a))).1]
  let T := Finset.univ.image B'
  have hT : T.Nonempty := ⟨B' 0,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hTidx (A : Allocation n m) (h : A ∈ T) : ∃ i, B' i = A := by simpa [T] using h
  have hb' (a : Fin n) := hB (x (pt a))
  have hsl (a : Fin n) := (near_score_bounds hn L H hH had v (α x0) V hV0 (hvw x0)
    lam eta kap hl.le he.le (z x0) (hopt x0).1 (hopt x0).2.2 (B' a) (hb' a) (near a)).2
  obtain ⟨beta,hprice⟩ := common_comparison L H hH v (α x0) (z x0).1 (z x0).2 eta kap (3*delta/4)
    he (by positivity) (hopt x0).1.2.2 (fun h => (hopt x0).2.1 (by exact_mod_cast h)) T hT
    (fun A h => by obtain ⟨a,rfl⟩ := hTidx A h; exact hb' a)
    (fun A h => by obtain ⟨a,rfl⟩ := hTidx A h; exact near a)
    (fun A h i => by
      obtain ⟨a,rfl⟩ := hTidx A h
      have hh := hsl a i
      change _ ≤ lam*((n+m:ℕ):ℝ)*K^2+eta*P+kap at hh
      dsimp [D] at hlD
      linarith only [hh,hlD,heP,hkap])
  have hpr (a i j : Fin n) : α x0 i * envyResidual v (B' a) i j ≤ beta j-beta i+2*delta := by
    obtain ⟨U,G,hu,hg',hh⟩ := hprice (B' a) (Finset.mem_image_of_mem _ (Finset.mem_univ a)) i j
    have hle := mul_le_mul_of_nonneg_left ((envyResidual_is_min v (B' a) i j).2 U G hu hg') (hb x0 i).1
    linarith only [hh,hle,heqk]
  obtain ⟨a,ha'⟩ := exists_fair_vertex_of_near_min_labels hn v (α x0) beta rho gamma delta chi
    hr hg.le hd.le hc.le (hweights x0).2 B' hpr (fun a i => by
      have hcol : color (pt a) = a := hkColor a
      have hm := minColor (pt a) i
      rw [hcol] at hm
      change div (x (pt a)) (B' a) a ≤ div (x (pt a)) (B' a) i at hm
      change div x0 (B' a) a ≤ div x0 (B' a) i+chi
      linarith only [hm,(abs_lt.mp (dclose a a)).2,(abs_lt.mp (dclose a i)).1])
  refine ⟨k a,?_⟩
  change ApproxDeletions v (B' a) (gamma+3*delta/rho)
  rw [hchi,show 2*delta+delta = 3*delta by ring] at ha'
  exact ha'

/-- Fixing the bias before taking a mesh limit preserves a uniform positive
support floor, needed for the perturbation argument in A3. -/
theorem positive_weight_approximation {n m : ℕ} (hn : 0 < n)
    (lo hi : ℤ) (ha : Admissible n m lo hi) (v : Fin n → Fin m → ℝ)
    (V gamma : ℝ) (hV : 1 ≤ V) (hv : ∀ i g, |v i g| ≤ V) (hg : 0 < gamma) :
    ∃ (A : Allocation n m) (weights : Fin n → ℝ),
      IntegralFeasible lo hi A ∧ (∑ i, weights i) = 1 ∧
      (∀ i, supportFloor n m V gamma ≤ weights i) ∧
      Supported lo hi v (integralFractional A) weights ∧ ApproxDeletions v A gamma := by
  cases n with
  | zero => omega
  | succ d =>
    let N := d+1
    let rho := supportFloor N m V gamma
    have hh : (0:ℝ) < gamma/(4*(N:ℝ)*((N:ℝ)+2)) := by dsimp [N]; positivity
    have hr : 0 < rho := (supportFloor_margin (n := N) (m := m) (Nat.succ_pos _) V gamma 0
      (by linarith only [hV]) hg le_rfl hh.le).1
    apply supported_of_vertex_approximations lo hi v rho gamma (3/rho) hr
    intro e he
    let delta := min e (min 1 (gamma/(4*(N:ℝ)*((N:ℝ)+2))))
    have hd : 0 < delta := lt_min he (lt_min zero_lt_one hh)
    have hsmall : delta ≤ min 1 (gamma/(4*(d+1:ℕ)*(d+3:ℕ))) := by
      convert (min_le_right e (min 1 (gamma/(4*(N:ℝ)*((N:ℝ)+2))))) using 1 <;> dsimp [N] <;> push_cast <;> ring
    obtain ⟨q,hq,C,A,hall,hcell⟩ := finite_cell_witness lo hi ha v V gamma delta hV hv hg hd hsmall
    obtain ⟨c,hcol⟩ := exists_fully_labeled_cell hq C
    obtain ⟨k,hfair⟩ := hcell c hcol
    let p := c.vertex k
    have hup := (supportFloor_margin (n := N) (m := m) hn V gamma 0 (by linarith only [hV]) hg le_rfl hh.le).2.1
    have hweights := shifted_weight_simplex rho hr.le hup.le (latticeWeight hq p)
    refine ⟨A p,delta,vertexWeights rho p,hd.le,hsmall.trans (min_le_left _ _),min_le_left _ _,
      (hall p).1,hweights.1.2, ?_,(hall p).2, ?_⟩
    · intro i
      exact ⟨hweights.2 i,(Optimization.simplex_coordinate_bounds ⟨_,hweights.1⟩ i).2⟩
    · change ApproxDeletions v (A p) (gamma+3*delta/rho) at hfair
      convert hfair using 1
      ring

/-- Integer utility gap over the interval allocation polytope. -/
theorem positive_pareto_gain {n m : ℕ} (hn : 0 < n)
    (lo hi : ℤ) (ha : Admissible n m lo hi) (v : Fin n → Fin m → ℤ)
    (V : ℕ) (hv : ∀ i g, (v i g).natAbs ≤ V)
    (A : Allocation n m) (hf : IntegralFeasible lo hi A)
    (hbad : ¬ ParetoOptimal lo hi (fun i g => (v i g : ℝ)) (integralFractional A)) :
    let vr := fun i g => (v i g : ℝ)
    ∃ x, FractionalFeasible lo hi x ∧
      (∀ i, fractionalValue vr (integralFractional A) i ≤ fractionalValue vr x i) ∧
      (1 : ℝ) / (Nat.factorial (n+1) * (m*V+1)^(n+1) : ℕ) ≤
        ∑ i, (fractionalValue vr x i - fractionalValue vr (integralFractional A) i) := by
  classical
  let P := {x : Fin n → Fin m → ℝ | FractionalFeasible lo hi x}
  let T := {B : Allocation n m // IntegralFeasible lo hi B}
  letI : Fintype T := Fintype.ofFinite _
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  have hp : IsIntegralAllocationPolytope P := by
    refine ⟨Fintype.card T, fun j => (e j).1, (integralHull n m lo hi).trans ?_⟩
    apply congrArg (convexHull ℝ)
    ext x
    constructor
    · rintro ⟨B,hB,rfl⟩
      exact ⟨e.symm ⟨B,hB⟩, by simp⟩
    · rintro ⟨j,rfl⟩
      exact ⟨(e j).1,(e j).2,rfl⟩
  have ha' : integralFractional A ∈ P := (integralFractional_feasible_iff lo hi A).mpr hf
  have hnot : ¬ IsFPOInAllocationPolytope P (fun i g => (v i g : ℝ)) A := by
    intro hopt
    apply hbad
    intro y hy hdom
    apply hopt.2
    exact ⟨y, hy, by simpa using hdom⟩
  have hv' (i g) : |v i g| ≤ (V : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hv i g
  obtain ⟨y, hy, hweak, _, hgap⟩ :=
    integralAllocationPolytope_pareto_gap P hp v V hv' A ha' hnot
  refine ⟨y, hy, ?_, ?_⟩
  · simpa using hweak
  · simpa only [fractionalValue_integral, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_pow] using hgap

end FairDivision.FE.MixedManna.Interval
