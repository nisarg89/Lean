import RandomizedProportionalCake.Upper.BurntGainLaw
import RandomizedProportionalCake.Upper.BurntWitness
import RandomizedProportionalCake.Upper.RepairReplay

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
noncomputable section

namespace RandomizedProportionalCake.Upper.BurntGainAcceptance

open FairDivision.Cake

open Parameters (RoundParameters K δ)
open Thresholds (MassTable)
open TrialTest
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

def baseline {k b : ℕ} (S : RepairStage.State k b) (θ : Fin b → ℝ) (j : Fin b) : ℝ :=
  max (S.reference j + RepairStage.deficit .burntCake S j) (θ j)

theorem baseline_spec {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (S : RepairStage.State k b) (r : Agent k) (a : ℝ) (ha : RepairStage.Agrees S M r)
    (θ : Fin b → ℝ)
    (hcap : ∀ j i, i ∈ S.lists j → M.mass i j ≤ BurntWitness.listCap p a S.lists j) :
    ∀ j, max (M.mass r j) (θ j) ≤ baseline S θ j ∧
      ∀ i ∈ S.lists j, M.mass i j ≤ min (BurntWitness.listCap p a S.lists j) (baseline S θ j) := by
  intro j
  have hD : 0 ≤ RepairStage.deficit .burntCake S j := le_max_left _ _
  have hRef : M.mass r j ≤ baseline S θ j := by
    calc
      _ = S.reference j := (ha.1 j).symm
      _ ≤ S.reference j + RepairStage.deficit .burntCake S j := by linarith
      _ ≤ _ := le_max_left _ _
  refine ⟨max_le hRef (le_max_right _ _),?_⟩
  intro i hi
  obtain ⟨l,hl⟩ := RepairStage.worst_exists .burntCake S j ⟨i,hi⟩
  obtain ⟨hlM,hWorst,_⟩ := RepairStage.worst_spec hl
  have hBest : S.mass j i ≤ S.mass j l := by
    have h := hWorst i hi
    exact neg_le_neg_iff.mp h
  have hBound : -S.reference j + S.mass j l ≤ RepairStage.deficit .burntCake S j := by
    rw [RepairStage.deficit,RepairStage.worstValue,hl,Option.elim_some,RepairStage.score,RepairStage.score]
    simpa only [sub_neg_eq_add] using (le_max_right (0 : ℝ) _)
  apply le_min (hcap j i hi)
  rw [← ha.2 j i hi]
  exact (hBest.trans (by linarith : S.mass j l ≤ S.reference j +
    RepairStage.deficit .burntCake S j)).trans (le_max_left _ _)

theorem baseline_excess {k b : ℕ} (M : MassTable k b)
    (S : RepairStage.State k b) (r : Agent k) (ha : RepairStage.Agrees S M r)
    (θ : Fin b → ℝ) (hrepair : RepairStage.totalDeficit .burntCake S ≤
      2*RepairReplay.level .burntCake S θ) :
    0 ≤ (∑ j, baseline S θ j) - 1 ∧
      (∑ j, baseline S θ j) - 1 ≤ 3*Thresholds.excess .burntCake M θ r := by
  have hD (j : Fin b) : 0 ≤ RepairStage.deficit .burntCake S j := le_max_left _ _
  have hFrom (j : Fin b) : M.mass r j ≤ baseline S θ j := by
    rw [← ha.1 j]
    exact (le_add_of_nonneg_right (hD j)).trans (le_max_left _ _)
  have hNonneg := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hFrom j)
  rw [M.row_total r] at hNonneg
  refine ⟨sub_nonneg.2 hNonneg,?_⟩
  have hlevel : RepairReplay.level .burntCake S θ = Thresholds.excess .burntCake M θ r := by
    simp [RepairReplay.level,RepairStage.score,Thresholds.excess,Thresholds.better,ha.1]
  have hPoint (j : Fin b) : baseline S θ j - M.mass r j ≤
      RepairStage.deficit .burntCake S j + max 0 (θ j - M.mass r j) := by
    have h1 : 0 ≤ max 0 (θ j - M.mass r j) := le_max_left _ _
    have h2 : θ j - M.mass r j ≤ max 0 (θ j - M.mass r j) := le_max_right _ _
    rw [baseline,ha.1 j]
    rcases le_total (M.mass r j+RepairStage.deficit .burntCake S j) (θ j) with hl | hl
    · rw [max_eq_right hl]
      linarith [hD j]
    · rw [max_eq_left hl]
      linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hPoint j
  rw [Finset.sum_sub_distrib,M.row_total r,Finset.sum_add_distrib] at hsum
  have hex : (∑ j, max 0 (θ j-M.mass r j)) = Thresholds.excess .burntCake M θ r := by
    unfold Thresholds.excess
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold Thresholds.better
    ring
  rw [hex] at hsum
  change (∑ j, baseline S θ j) - 1 ≤
    RepairStage.totalDeficit .burntCake S + Thresholds.excess .burntCake M θ r at hsum
  rw [hlevel] at hrepair
  linarith

def retained {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {k b : ℕ}
    (p : RoundParameters) (M : MassTable k b) (θ : Fin b → ℝ)
    (agent : ι → Agent k) (draw : ι → Ω → Option (Fin b)) (ω : Ω) (j : Fin b) : Finset ι :=
  (Finset.univ.filter fun i => draw i ω = some j ∧ M.mass (agent i) j < θ j).filter fun i =>
    ω ∉ GoodsGainLaw.discarded p.γ draw (fun l => BurntGainLaw.load p M θ (agent l)) i

theorem retained_gain {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {k b : ℕ}
    (p : RoundParameters) (M : MassTable k b) (θ d : Fin b → ℝ)
    (agent : ι → Agent k) (draw : ι → Ω → Option (Fin b)) (ω : Ω) :
    let c (i : ι) := BurntGainLaw.load p M θ (agent i)
    let g (i : ι) := BurntGainLaw.gain p M θ d (agent i)
    (∑ j, ∑ i ∈ retained p M θ agent draw ω j, BurntWitness.shiftGain p M d (agent i) j) =
      ∑ i, if ω ∈ GoodsGainLaw.discarded p.γ draw c i then 0 else (draw i ω).elim 0 (g i) := by
  dsimp only
  simp only [retained,Finset.filter_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hr : ω ∈ GoodsGainLaw.discarded p.γ draw
    (fun l => BurntGainLaw.load p M θ (agent l)) i
  · simp only [hr,not_true_eq_false,and_false,ite_false,ite_true,Finset.sum_const_zero]
  · cases hd : draw i ω with
    | none => simp [hr]
    | some j =>
      simp only [hr,Option.some.injEq,not_false_eq_true,and_true,ite_false,Option.elim_some]
      rw [Finset.sum_eq_single j]
      · simp [BurntGainLaw.gain]
      · intro l _ hl
        simp [Ne.symm hl]
      · simp

theorem retained_charge {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {k b : ℕ}
    (p : RoundParameters) (M : MassTable k b) (θ : Fin b → ℝ)
    (agent : ι → Agent k) (draw : ι → Ω → Option (Fin b))
    (hc : ∀ i j, 0 ≤ BurntGainLaw.load p M θ (agent i) j)
    (hγ : 0 ≤ p.γ) (ω : Ω) (j : Fin b) :
    (∑ _i ∈ retained p M θ agent draw ω j, BurntWitness.burntWork p M j) ≤ p.γ/2 := by
  let R := retained p M θ agent draw ω j
  let c (i : ι) := BurntGainLaw.load p M θ (agent i)
  have hmem (i : ι) (hi : i ∈ R) : (draw i ω = some j ∧ M.mass (agent i) j < θ j) ∧
      ω ∉ GoodsGainLaw.discarded p.γ draw c i := by
    simpa [R,retained,c] using hi
  by_cases hempty : R.Nonempty
  · obtain ⟨i,hi⟩ := hempty
    have hall : c i j + GoodsGainLaw.otherLoad draw c i j ω ≤ p.γ/2 := by
      apply le_of_not_gt
      intro hover
      exact (hmem i hi).2 (Set.mem_iUnion.mpr ⟨j,(hmem i hi).1.1,hover⟩)
    have hd : c i j + GoodsGainLaw.otherLoad draw c i j ω =
        ∑ l with draw l ω = some j, c l j := by
      rw [Finset.sum_filter]
      simp only [GoodsGainLaw.otherLoad,RetainedGain.fiber,Set.indicator_apply,Set.mem_ofPred_eq]
      have h := Finset.sum_erase_add Finset.univ
        (fun l => if draw l ω = some j then c l j else 0) (Finset.mem_univ i)
      simpa only [(hmem i hi).1.1,ite_true,add_comm] using h
    have hb : R ⊆ Finset.univ.filter (fun l => draw l ω = some j) := fun l hl =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hmem l hl).1.1⟩
    change (∑ _l ∈ R, BurntWitness.burntWork p M j) ≤ _
    calc
      _ = ∑ l ∈ R, c l j := Finset.sum_congr rfl fun l hl =>
        (ite_eq_left ((hmem l hl).1.2)).symm
      _ ≤ ∑ l with draw l ω = some j, c l j :=
        Finset.sum_le_sum_of_subset_of_nonneg hb (fun l _ _ => hc l j)
      _ = c i j + GoodsGainLaw.otherLoad draw c i j ω := hd.symm
      _ ≤ _ := hall
  · have he := Finset.not_nonempty_iff_eq_empty.mp hempty
    change (∑ _i ∈ R, BurntWitness.burntWork p M j) ≤ _
    rw [he,Finset.sum_empty]
    exact div_nonneg hγ (by norm_num)

theorem retained_gain_failure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ] {k b : ℕ}
    {p : RoundParameters} (hb : b = p.cells k)
    [MeasurableSpace (Option (Fin b))] [MeasurableSingletonClass (Option (Fin b))]
    {M : MassTable k b} {w : Rounding.Amounts k} {a : ℝ} {θ d : Fin b → ℝ}
    (hp : p.Valid) (hk : 2*p.g ≤ k) (hw : WeightsValid w a)
    (hθ : Thresholds.Threshold .burntCake M θ) (hd : ∀ j, θ j ≤ d j)
    (agent : ι ↪ Agent k) (draw : ι → Ω → Option (Fin b))
    (hm : ∀ i, Measurable (draw i)) (hi : iIndepFun draw μ)
    (hlaw : ∀ i j, μ (RetainedGain.fiber (draw i) j) =
      ENNReal.ofReal (K*p.γ*((M.mean j+p.s k)/p.Z k)))
    (L : ℝ) (hL : 0 ≤ L)
    (hex : (k : ℝ)/20 ≤ ((Finset.univ.filter fun i =>
      L ≤ Thresholds.excess .burntCake M θ (agent i)).card : ℝ)) :
    let bad := {ω | (∑ j, ∑ i ∈ retained p M θ agent draw ω j,
      BurntWitness.shiftGain p M d (agent i) j) < K*p.γ*k*L/1280}
    MeasurableSet bad ∧ μ bad ≤ 1/100 := by
  subst b
  let c (i : ι) := BurntGainLaw.load p M θ (agent i)
  let g (i : ι) := BurntGainLaw.gain p M θ d (agent i)
  let G (ω : Ω) := ∑ i, if ω ∈ GoodsGainLaw.discarded p.γ draw c i then 0 else (draw i ω).elim 0 (g i)
  have ha (ω : Ω) : (∑ j, ∑ i ∈ retained p M θ agent draw ω j,
      BurntWitness.shiftGain p M d (agent i) j) = G ω :=
    retained_gain p M θ d agent draw ω
  have hG : Measurable G := by
    apply Finset.measurable_sum
    intro i _
    refine Measurable.ite (GoodsGainLaw.discarded_measurable p.γ draw c hm i)
      measurable_const ?_
    exact (measurable_of_countable (fun x : Option (Fin (p.cells k)) => x.elim 0 (g i))).comp (hm i)
  dsimp only
  simp_rw [ha]
  refine ⟨measurableSet_lt hG measurable_const,?_⟩
  let H : BurntGainLaw.Setup p M w a θ d := ⟨hp,hk,hw,hθ,hd⟩
  rcases hL.eq_or_lt with hzero | hpos
  · have hn (ω : Ω) : 0 ≤ G ω := by
      apply Finset.sum_nonneg
      intro i _
      by_cases hD : ω ∈ GoodsGainLaw.discarded p.γ draw c i
      · simp [hD]
      · cases he : draw i ω with
        | none => simp [hD]
        | some j => simpa [hD,he] using (BurntGainLaw.gain_load_bounds H (agent i) j).1
    have hs : {ω | G ω < K*p.γ*k*L/1280} = ∅ := by
      ext ω
      simp only [← hzero,mul_zero,zero_div,mem_ofPred_eq,mem_empty_iff_false]
      exact iff_false_intro (not_lt_of_ge (hn ω))
    rw [hs,measure_empty]
    exact zero_le
  · have hg := BurntGainLaw.burnt_retained_gain_bound μ H agent draw hm hi hlaw L hpos hex
    apply hg.trans
    have hbd := (Parameters.gain_failure_lt hp).le
    have hh : (2 : ℝ)*K*δ ≤ 24*K*δ := by norm_num [K,δ]
    simpa using ENNReal.ofReal_le_ofReal ((add_le_add_right hh _).trans hbd)

theorem integerCaps_eq_of_counts {k b : ℕ} (p : RoundParameters) (M : MassTable k b)
    (a : ℝ) (L L' : BurntWitness.Lists k b)
    (hL : ∀ j, (L j).card = (L' j).card) :
    BurntWitness.integerCaps p M a L = BurntWitness.integerCaps p M a L' := by
  funext j
  simp [BurntWitness.integerCaps,BurntWitness.burntCap,BurntWitness.listCap,hL j]

theorem feasible_of_recorded_gain {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {k b : ℕ} (p : RoundParameters) (hp : p.Valid) (hk : 2*p.g ≤ k)
    (M : MassTable k b) (S : RepairStage.State k b) (hS : S.Valid)
    (w : Rounding.Amounts k) (a : ℝ) (hw : WeightsValid w a)
    (θ : Fin b → ℝ) (hθ : ∀ j, θ j ≤ 2*M.mean j)
    (r : Agent k) (ha : RepairStage.Agrees S M r)
    (hcap : ∀ j i, i ∈ S.lists j → M.mass i j ≤ BurntWitness.listCap p a S.lists j)
    (hrepair : RepairStage.totalDeficit .burntCake S ≤ 2*RepairReplay.level .burntCake S θ)
    (hbudget : CubicBudget p.C₀ k (BurntWitness.integerCaps p M a S.lists))
    (agent : ι ↪ Agent k) (hunlisted : ∀ i j, agent i ∉ S.lists j)
    (draw : ι → Ω → Option (Fin b)) (ω : Ω) (o : Observed k b)
    (hlist : ∀ j i, i ∈ S.lists j → o.read i = some (j,M.mass i j))
    (hoff : ∀ i j, draw i ω = some j → o.read (agent i) = some (j,M.mass (agent i) j))
    (hcharge : ∀ i j, 0 ≤ BurntGainLaw.load p M θ (agent i) j)
    (hgain : K*p.γ*k*Thresholds.excess .burntCake M θ r/1280 ≤
      ∑ j, ∑ i ∈ retained p M θ agent draw ω j,
        BurntWitness.shiftGain p M (baseline S θ) (agent i) j) :
    ∃ R, CubicBudget p.C₀ k R ∧ ∃ y,
      BurntWitness (burntCandidates o R) (fun i => w i/2) p.γ y := by
  let d := baseline S θ
  let R (j : Fin b) := (retained p M θ agent draw ω j).map agent
  have hmem (i : ι) (j : Fin b) (hi : i ∈ retained p M θ agent draw ω j) :
      draw i ω = some j ∧ M.mass (agent i) j < θ j :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hkn : 0 < k := by
    have hg := (Parameters.trial_bounds p hp hk).g_pos
    omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkn
  have hL : 0 ≤ Thresholds.excess .burntCake M θ r :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hcomparison : (k : ℝ)*p.γ*((∑ j, d j)-1) ≤
      ∑ j, ∑ i ∈ R j, BurntWitness.shiftGain p M d i j := by
    calc
      _ ≤ (k : ℝ)*p.γ*(3*Thresholds.excess .burntCake M θ r) :=
        mul_le_mul_of_nonneg_left (baseline_excess M S r ha θ hrepair).2
          (mul_nonneg hkR.le hp.gamma_pos.le)
      _ ≤ K*p.γ*k*Thresholds.excess .burntCake M θ r/1280 := by
        have hs := (Parameters.trial_bounds p hp hk).gain_scale_ge
        have hs' := mul_le_mul_of_nonneg_right hs
          (mul_nonneg (mul_nonneg hkR.le hp.gamma_pos.le) hL)
        convert hs' using 1 <;> ring
      _ ≤ _ := by simpa only [R,Finset.sum_map,d,Function.Embedding.coeFn_mk] using hgain
  have H : BurntWitness.Conditions p M a o S.lists R θ d (M.mass r) := by
    refine ⟨hS.1,hlist,?_,?_,hθ,baseline_spec p M S r a ha θ hcap,?_,?_,hcomparison⟩
    · intro j i hi
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hi
      exact hoff l j (hmem l j hl).1
    · intro j
      refine Finset.disjoint_left.mpr fun i hi hr' => ?_
      obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hr'
      exact hunlisted l j hi
    · intro j i hi
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hi
      exact (hmem l j hl).2
    · intro j
      simpa only [R,Finset.sum_map] using
        retained_charge p M θ agent draw hcharge hp.gamma_pos.le ω j
  exact ⟨BurntWitness.integerCaps p M a S.lists,hbudget,_,
    BurntWitness.burnt_witness_from_retained p M w a o S.lists R θ d (M.mass r) hp hkn hw H⟩

end RandomizedProportionalCake.Upper.BurntGainAcceptance
