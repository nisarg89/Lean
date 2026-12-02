import RandomizedProportionalCake.Upper.RepairStage
import Mathlib.MeasureTheory.Measure.Prod

/-! Weighted bin probabilities and drift of the actual observed repair attempt. -/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.RepairReplay

open FairDivision.Cake

open Rounding RepairStage MeasureTheory Set
open Thresholds (MassTable δ)
open scoped BigOperators ENNReal unitInterval

abbrev Ranks := Point × Point
abbrev rankLaw : Measure Ranks := (volume : Measure Point).prod volume

private theorem delta_pos : 0 < δ := by norm_num [δ]

private def rankEdge {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j)
    (hd : 0 < total d) (t : ℕ) (ht : t ≤ b) : Point :=
  ⟨prefixSum d t / total d, ⟨div_nonneg (by
    rw [← prefixSum_zero d]
    exact prefixSum_mono d hn (Nat.zero_le _)) hd.le,
    (div_le_iff₀ hd).2 (by simpa only [one_mul, prefixSum_total, total] using prefixSum_mono d hn ht)⟩⟩

def rankBin {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j) (hd : 0 < total d)
    (j : Cells b) : Set Point :=
  Ico (rankEdge d hn hd j.val j.isLt.le) (rankEdge d hn hd (j.val+1) j.isLt)

private theorem mem_rankBin_iff {b : ℕ} {d : Amounts b} {hn : ∀ j, 0 ≤ d j} {hd : 0 < total d}
    {j : Cells b} {u : Point} : u ∈ rankBin d hn hd j ↔
      prefixSum d j.val ≤ u.val*total d ∧ u.val*total d < prefixSum d (j.val+1) := by
  change (prefixSum d j.val/total d ≤ u.val ∧ u.val < prefixSum d (j.val+1)/total d) ↔ _
  rw [div_le_iff₀ hd, lt_div_iff₀ hd]

private theorem chooseCell_iff_mem_rankBin {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j)
    (hd : 0 < total d) (j : Cells b) (u : Point) (hu : u < 1) :
    chooseCell d u = some j ↔ u ∈ rankBin d hn hd j := by
  constructor
  · intro hc
    exact mem_rankBin_iff.mpr ((chooseCell_spec d hn u hc).2.1 hu)
  · intro hm
    have hbin := mem_rankBin_iff.mp hm
    cases hc : chooseCell d u with
    | none => exact (hd.ne' ((chooseCell_none_iff d hn u).mp hc)).elim
    | some l =>
      have hl := (chooseCell_spec d hn u hc).2.1 hu
      suffices l = j by subst l; rfl
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hh : l.val+1 ≤ j.val := hlt
        have hp := prefixSum_mono d hn hh
        linarith [hl.2,hbin.1]
      · have hh : j.val+1 ≤ l.val := hlt
        have hp := prefixSum_mono d hn hh
        linarith [hbin.2,hl.1]

private def lastExtra {b : ℕ} (d : Amounts b) (j : Cells b) : Set Point :=
  if chooseCell d 1 = some j then {1} else ∅

private theorem lastExtra_measurable {b : ℕ} (d : Amounts b) (j : Cells b) :
    MeasurableSet (lastExtra d j) := by by_cases h : chooseCell d 1 = some j <;> simp [lastExtra,h]

private theorem lastExtra_null {b : ℕ} (d : Amounts b) (j : Cells b) :
    (volume : Measure Point) (lastExtra d j) = 0 := by
  by_cases h : chooseCell d 1 = some j <;> simp [lastExtra,h]

private theorem chooseCell_fiber {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j)
    (hd : 0 < total d) (j : Cells b) :
    {u | chooseCell d u = some j} = rankBin d hn hd j ∪ lastExtra d j := by
  ext u
  by_cases hu : u = 1
  · subst u
    have hout : (1 : Point) ∉ rankBin d hn hd j := by
      intro hu
      exact (not_lt_of_ge (rankEdge d hn hd (j.val+1) j.isLt).2.2) hu.2
    by_cases hc : chooseCell d 1 = some j <;> simp [lastExtra,hc,hout]
  · have hu' : u < 1 := lt_of_le_of_ne u.2.2 hu
    rw [Set.mem_ofPred_eq, chooseCell_iff_mem_rankBin d hn hd j u hu']
    by_cases hc : chooseCell d 1 = some j <;> simp [lastExtra,hc,hu]

theorem chooseCell_fiber_measurable {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j)
    (j : Cells b) : MeasurableSet {u | chooseCell d u = some j} := by
  by_cases hd : 0 < total d
  · rw [chooseCell_fiber d hn hd j]
    exact measurableSet_Ico.union (lastExtra_measurable d j)
  · have hz : total d = 0 := le_antisymm (le_of_not_gt hd) (Finset.sum_nonneg fun i _ => hn i)
    have he : {u | chooseCell d u = some j} = (∅ : Set Point) := by
      ext u
      simp [(chooseCell_none_iff d hn u).2 hz]
    rw [he]
    exact MeasurableSet.empty

/-- The closed unit tape endpoint does not affect the exact weighted-bin law. -/
theorem chooseCell_volume {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j)
    (hd : 0 < total d) (j : Cells b) :
    (volume : Measure Point) {u | chooseCell d u = some j} = ENNReal.ofReal (d j / total d) := by
  rw [chooseCell_fiber d hn hd j]
  have he : (volume : Measure Point) (rankBin d hn hd j ∪ lastExtra d j) = volume (rankBin d hn hd j) :=
    le_antisymm (by simpa only [lastExtra_null,add_zero] using
      measure_union_le (μ := volume) (rankBin d hn hd j) (lastExtra d j))
      (measure_mono subset_union_left)
  rw [he,rankBin,unitInterval.volume_Ico]
  change ENNReal.ofReal (prefixSum d (j.val+1)/total d-prefixSum d j.val/total d) = _
  rw [← sub_div, prefixSum_succ d j.isLt, add_sub_cancel_left]

def level {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ) : ℝ :=
  ∑ j, max 0 (score kind (S.reference j)-score kind (θ j))

def goodCells {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ) : Finset (Cells b) :=
  Finset.univ.filter fun j => max 0 (score kind (S.reference j)-score kind (θ j)) < deficit kind S j

theorem goodCells_weight_gt_half {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ)
    (hb : 2 * level kind S θ < totalDeficit kind S) :
    totalDeficit kind S/2 < ∑ j ∈ goodCells kind S θ, deficit kind S j := by
  let f := deficit kind S
  let g (j : Fin b) := max 0 (score kind (S.reference j)-score kind (θ j))
  let V := Finset.univ.filter fun j => ¬ g j < f j
  have hsum : (∑ j ∈ goodCells kind S θ, f j) + (∑ j ∈ V, f j) = totalDeficit kind S :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => g j < f j) f
  have hcomp : (∑ j ∈ V, f j) ≤ level kind S θ := by
    calc
      _ ≤ ∑ j ∈ V, g j := Finset.sum_le_sum fun _ hj => le_of_not_gt (Finset.mem_filter.mp hj).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) fun _ _ _ => le_max_left _ _
  linarith

theorem goodCell_worst_below {k b : ℕ} {kind : Kind} {S : State k b} {θ : Cells b → ℝ}
    {j : Cells b} (hj : j ∈ goodCells kind S θ) : worstValue kind S j < score kind (θ j) := by
  by_contra! hn
  exact (not_lt_of_ge (max_le_max_left 0 (sub_le_sub_left hn _))) (Finset.mem_filter.mp hj).2

def ThresholdCount {k b : ℕ} (kind : Kind) (M : MassTable k b) (θ : Cells b → ℝ) : Prop :=
  ∀ j, δ*(k : ℝ) ≤ ((Finset.univ.filter fun i => score kind (θ j) ≤ score kind (M.mass i j)).card : ℝ)

def Evaluates {k b : ℕ} (M : MassTable k b) (grid : Fin (b+1) → Point)
    (eval : EvalQuery k → ℝ) : Prop := ∀ o : Offer k b, eval (evalFor grid o) = M.mass o.agent o.cell

def goodAgents {k b : ℕ} (kind : Kind) (S : State k b) (M : MassTable k b)
    (θ : Cells b → ℝ) (j : Cells b) : Finset (Agent k) :=
  (unlisted S).filter fun i => score kind (θ j) ≤ score kind (M.mass i j)

theorem goodAgents_card_ge {k b : ℕ} (kind : Kind) (S : State k b) (M : MassTable k b)
    (θ : Cells b → ℝ) (j : Cells b) (hcap : ((listed S).card : ℝ) ≤ δ*k/2)
    (hθ : ThresholdCount kind M θ) : δ*k/2 ≤ ((goodAgents kind S M θ j).card : ℝ) := by
  let X := Finset.univ.filter fun i => score kind (θ j) ≤ score kind (M.mass i j)
  have he : goodAgents kind S M θ j = X \ listed S := by
    ext i
    simp [goodAgents,X,unlisted,and_comm]
  have hc : (X.card : ℝ) ≤ ((X \ listed S).card : ℝ) + (listed S).card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s := X) (t := listed S)
  have hh : δ*(k : ℝ) ≤ (X.card : ℝ) := hθ j
  rw [he]
  linarith

private theorem unlisted_nonempty {k b : ℕ} (S : State k b) (hk : 0 < k)
    (hcap : ((listed S).card : ℝ) ≤ δ*k/2) : (unlisted S).Nonempty := by
  have hδ : δ/2 ≤ 1/20 := by norm_num [δ]
  have hh := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  apply unlisted_nonempty_of_card S hk
  linarith

private theorem goodAgent_rank_volume {k b : ℕ} (kind : Kind) (S : State k b) (M : MassTable k b)
    (θ : Cells b → ℝ) (j : Cells b) (hcap : ((listed S).card : ℝ) ≤ δ*k/2)
    (hθ : ThresholdCount kind M θ) (hp : (unlisted S).Nonempty) :
    ENNReal.ofReal (δ/2) ≤
      (volume : Measure Point) (UniformChoice.draw (unlisted S) hp ⁻¹' (goodAgents kind S M θ j : Set _)) := by
  let U := unlisted S
  let V := goodAgents kind S M θ j
  have hV : MeasurableSet (V : Set (Agent k)) := V.finite_toSet.measurableSet
  rw [← Measure.map_apply (UniformChoice.measurable_draw U hp) hV,
    UniformChoice.draw_law U hp, Measure.uniformOfFinset_apply]
  have he : @Finset.filter _ (· ∈ (V : Set (Agent k))) (Classical.decPred _) U = V := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_coe]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  rw [he]
  have hu : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hp
  have hcu : (U.card : ℝ) ≤ k := by
    exact_mod_cast (show U.card ≤ k by simpa using Finset.card_le_univ U)
  have hreal : δ/2 ≤ (V.card : ℝ)/U.card := by
    apply (le_div_iff₀ hu).2
    calc
      _ ≤ (δ/2)*k := mul_le_mul_of_nonneg_left hcu (by have := delta_pos; positivity)
      _ = δ*k/2 := by ring
      _ ≤ _ := goodAgents_card_ge kind S M θ j hcap hθ
  have hc : ENNReal.ofReal ((V.card : ℝ)/U.card) = (V.card : ℝ≥0∞)/U.card := by
    rw [ENNReal.ofReal_div_of_pos hu, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq hc

/-- In a bad state, the actual observed attempt decreases the potential with
probability at least `δ/4` on its fresh pair of ranks. -/
theorem one_step_drift {k b : ℕ} (kind : Kind) (S : State k b) (M : MassTable k b)
    (ref : Agent k) (θ : Cells b → ℝ) (grid : Fin (b+1) → Point) (eval : EvalQuery k → ℝ)
    (hv : S.Valid) (_ha : Agrees S M ref) (hk : 0 < k)
    (hcap : ((listed S).card : ℝ) ≤ δ*k/2) (hθ : ThresholdCount kind M θ)
    (heval : Evaluates M grid eval) (hbad : 2 * level kind S θ < totalDeficit kind S) :
    ENNReal.ofReal (δ/4) ≤ rankLaw
      {z : Ranks | belowCount kind (attempt kind S grid z.1 z.2 eval).next θ < belowCount kind S θ} := by
  let d := deficit kind S
  let V := goodCells kind S θ
  have hn (j : Cells b) : 0 ≤ d j := le_max_left _ _
  have hL : 0 ≤ level kind S θ := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hd : 0 < total d := by change 0 < totalDeficit kind S; linarith
  have hp := unlisted_nonempty S hk hcap
  let pick := UniformChoice.draw (unlisted S) hp
  let F (j : Cells b) := {u | chooseCell d u = some j}
  let G (j : Cells b) := pick ⁻¹' (goodAgents kind S M θ j : Set (Agent k))
  let B (j : Cells b) := F j ×ˢ G j
  have hpair : Set.PairwiseDisjoint (V : Set (Cells b)) B := by
    intro j _ l _ hne
    apply Set.disjoint_left.mpr
    intro z hj hl
    have hj' : chooseCell d z.1 = some j := hj.1
    have hl' : chooseCell d z.1 = some l := hl.1
    exact hne (Option.some.inj (hj'.symm.trans hl'))
  have hmeas (j : Cells b) : MeasurableSet (B j) :=
    (chooseCell_fiber_measurable d hn j).prod
      ((UniformChoice.measurable_draw _ hp) (goodAgents kind S M θ j).finite_toSet.measurableSet)
  have hratio : (1/2 : ℝ) ≤ ∑ j ∈ V, d j/total d := by
    have hreal : (1/2 : ℝ) ≤ (∑ j ∈ V, d j)/total d := by
      apply (le_div_iff₀ hd).2
      have hh := goodCells_weight_gt_half kind S θ hbad
      change total d/2 < ∑ j ∈ V, d j at hh
      linarith
    simpa only [div_eq_mul_inv,Finset.sum_mul] using hreal
  have hδ : 0 ≤ δ/2 := by have := delta_pos; positivity
  have hhalf : δ/4 ≤ (∑ j ∈ V, d j/total d)*(δ/2) := by
    have hh := mul_le_mul_of_nonneg_right hratio hδ
    linarith
  have hsub : (⋃ j ∈ V, B j) ⊆
      {z : Ranks | belowCount kind (attempt kind S grid z.1 z.2 eval).next θ < belowCount kind S θ} := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨j,hj,hm⟩ := hz
    let o : Offer k b := ⟨j,pick z.2⟩
    have hcell : chooseCell d z.1 = some j := hm.1
    have ho : chooseOffer kind S z.1 z.2 = some o := chooseOffer_of_cell kind S z.1 z.2 hp hcell
    have hag : o.agent ∈ goodAgents kind S M θ j := hm.2
    have hre : score kind (θ j) ≤ score kind (eval (evalFor grid o)) := by
      rw [heval o]
      exact (Finset.mem_filter.mp hag).2
    have hg : GoodOffer kind S θ o (eval (evalFor grid o)) :=
      ⟨(Finset.mem_filter.mp hag).1,goodCell_worst_below hj,hre⟩
    exact (attempt_progress kind S θ grid z.1 z.2 eval hv).2.2.2.2.2 o ho hg
  calc
    _ ≤ ENNReal.ofReal ((∑ j ∈ V, d j/total d)*(δ/2)) := ENNReal.ofReal_le_ofReal hhalf
    _ = ∑ j ∈ V, ENNReal.ofReal (d j/total d)*ENNReal.ofReal (δ/2) := by
      have hnn (j : Cells b) : 0 ≤ d j/total d := div_nonneg (hn j) hd.le
      rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => hnn j),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j), Finset.sum_mul]
    _ ≤ ∑ j ∈ V, rankLaw (B j) := by
      apply Finset.sum_le_sum
      intro j _
      dsimp [B,F,G]
      rw [Measure.prod_prod, chooseCell_volume d hn hd j]
      exact mul_le_mul_of_nonneg_left (goodAgent_rank_volume kind S M θ j hcap hθ hp) zero_le
    _ = rankLaw (⋃ j ∈ V, B j) := (measure_biUnion_finset hpair (fun j _ => hmeas j)).symm
    _ ≤ _ := measure_mono hsub

end RandomizedProportionalCake.Upper.RepairReplay
