import AdditamentCore.Proofs.Computation.Progress
import AdditamentCore.Proofs.Computation.ThresholdRAM
import OAI.Optimization.LinearProgramming.RAM.ArrayFill
import OAI.Optimization.LinearProgramming.RAM.StrideCopy
import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.Array

/-! Appendix D's shifted quota and both complexity guarantees. The cost and
size bounds quantify over states of the same RAM execution whose output
committee satisfies both quota guarantees. -/

set_option autoImplicit false
open scoped BigOperators
open OAI.Optimization.LinearProgramming

namespace AdditamentPB

variable {n m : ℕ}

def shiftedRate (n b firstInfeasible : ℕ) : ℚ :=
  (n : ℚ) / firstInfeasible + 1 / ((b : ℚ) * firstInfeasible)

open Lean4CStheory.Algorithms.DynamicProgramming

private theorem rationalCost_eq (E : RationalElection n m) (W : Finset (Fin m)) :
    E.toElection.costOf W = ((∑ c ∈ W, E.cost c : ℕ) : ℝ) := by
  simp [Election.costOf, RationalElection.toElection]

private theorem threshold_reachable_iff (E : RationalElection n m) (t : ℕ) :
    SubsetSum.Reachable E.costList t ↔
      ∃ W, E.toElection.costOf W = (t : ℝ) := by
  constructor
  · rintro ⟨xs, hxs, hs⟩
    have hx : xs.Sublist ((List.finRange m).map E.cost) := hxs
    obtain ⟨l, hl, rfl⟩ := List.sublist_map_iff.mp hx
    refine ⟨l.toFinset, ?_⟩
    rw [rationalCost_eq, List.sum_toFinset _ ((List.nodup_finRange m).sublist hl), hs]
  · rintro ⟨W, hW⟩
    let l := (List.finRange m).filter (fun c => decide (c ∈ W))
    refine ⟨l.map E.cost, List.filter_sublist.map _, ?_⟩
    have he : l.toFinset = W := by ext c; simp [l]
    rw [← List.sum_toFinset _ ((List.nodup_finRange m).filter _), he]
    rw [rationalCost_eq] at hW
    exact_mod_cast hW

theorem budgetThreshold_realizes_leastInfeasibleCost (E : RationalElection n m) :
    match (BudgetThreshold.compute E.budget E.costList).ret with
    | none => E.toElection.feasible Finset.univ
    | some bpNat => ¬ E.toElection.feasible Finset.univ ∧
        E.toElection.leastInfeasibleCost = (bpNat : ℝ) := by
  cases h : (BudgetThreshold.compute E.budget E.costList).ret with
  | none =>
    have hle := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).mp h
    have he : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by ext c; simp
    rw [RationalElection.costList, ← List.sum_toFinset _ (List.nodup_finRange m), he] at hle
    change E.toElection.costOf Finset.univ ≤ (E.budget : ℝ)
    rw [rationalCost_eq]
    exact_mod_cast hle
  | some t =>
    obtain ⟨hbt, ht, hmin⟩ := (BudgetThreshold.compute_eq_some_iff E.budget t E.costList).mp h
    obtain ⟨W, hW⟩ := (threshold_reachable_iff E t).mp ht
    have hW' : E.toElection.budget < E.toElection.costOf W := by
      rw [hW]
      change (E.budget : ℝ) < (t : ℝ)
      exact_mod_cast hbt
    have huniv : ¬ E.toElection.feasible Finset.univ :=
      not_le.mpr (hW'.trans_le (E.toElection.costOf_mono (Finset.subset_univ W)))
    refine ⟨huniv, le_antisymm ?_ ?_⟩
    · exact (E.toElection.leastInfeasibleCost_spec huniv).2 _
        ((E.toElection.mem_infeasibleCosts).mpr ⟨W, hW', hW⟩)
    · obtain ⟨V, hV, he⟩ := (E.toElection.mem_infeasibleCosts).mp
        (E.toElection.leastInfeasibleCost_spec huniv).1
      let v := ∑ c ∈ V, E.cost c
      have hv : E.toElection.costOf V = (v : ℝ) := rationalCost_eq E V
      rw [hv] at he hV
      have hv' : E.budget < v := by
        change (E.budget : ℝ) < (v : ℝ) at hV
        exact_mod_cast hV
      rw [← he]
      exact_mod_cast hmin v hv' ((threshold_reachable_iff E v).2 ⟨V, hv⟩)

theorem shiftedRate_spec (E : RationalElection n m) {bpNat : ℕ}
    (hbpNat : (BudgetThreshold.compute E.budget E.costList).ret = some bpNat) :
    let q := (shiftedRate n E.budget bpNat : ℝ)
    q ≤ E.toElection.rate .hare ∧
      (∀ W, q * E.toElection.costOf W ≤ n ↔ E.toElection.feasible W) ∧
      (∀ W, ¬ E.toElection.feasible W →
        (n : ℝ) + (W.card : ℝ) * (1 / ((E.budget : ℝ) * m)) ≤ q * E.toElection.costOf W) ∧
      ∀ S T, E.toElection.affordableCommittee .droop S T →
        q * E.toElection.costOf T ≤ S.card := by
  let b : ℝ := E.budget
  let bp : ℝ := bpNat
  let q : ℝ := shiftedRate n E.budget bpNat
  have hbpNat' : E.budget < bpNat := ((BudgetThreshold.compute_eq_some_iff E.budget bpNat E.costList).mp hbpNat).1
  have hb : 0 < b := by dsimp [b]; exact_mod_cast E.budget_pos
  have hbp : 0 < bp := by dsimp [bp]; exact_mod_cast E.budget_pos.trans hbpNat'
  have hb1 : b + 1 ≤ bp := by
    have h : E.budget + 1 ≤ bpNat := hbpNat'
    dsimp [b, bp]
    exact_mod_cast h
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast E.voters_pos
  have hm : 0 < (m : ℝ) := by exact_mod_cast E.candidates_pos
  have hq : q = n / bp + 1 / (b * bp) := by simp [q, shiftedRate, b, bp]
  have hqpos : 0 < q := by rw [hq]; positivity
  have hqb : q * b = ((n : ℝ) * b + 1) / bp := by
    rw [hq]
    field_simp
  have hqbp : q * bp = (n : ℝ) + 1 / b := by
    rw [hq]
    field_simp
  have hqb_le : q * b ≤ n := by
    rw [hqb, div_le_iff₀ hbp]
    have hh := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ n by positivity)
    nlinarith only [hn, hh]
  have hbmin := budgetThreshold_realizes_leastInfeasibleCost E
  rw [hbpNat] at hbmin
  have hmin : E.toElection.leastInfeasibleCost = bp := hbmin.2
  have hcost (W : Finset (Fin m)) (hW : ¬ E.toElection.feasible W) :
      bp ≤ E.toElection.costOf W := by
    by_contra! h
    apply hW
    exact E.toElection.feasible_of_costOf_lt_leastInfeasibleCost (hmin ▸ h)
  have hmargin (W : Finset (Fin m)) (hW : ¬ E.toElection.feasible W) :
      (n : ℝ) + 1 / b ≤ q * E.toElection.costOf W :=
    hqbp ▸ mul_le_mul_of_nonneg_left (hcost W hW) hqpos.le
  change q ≤ n / b ∧ _
  refine ⟨(le_div_iff₀ hb).2 hqb_le, ?_, ?_, ?_⟩
  · intro W
    constructor
    · contrapose!
      intro hW
      exact (lt_add_of_pos_right _ (by positivity : 0 < (1 : ℝ) / b)).trans_le (hmargin W hW)
    · intro hW
      exact (mul_le_mul_of_nonneg_left hW hqpos.le).trans hqb_le
  · intro W hW
    have hc : (W.card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_univ W).trans_eq (Fintype.card_fin m)
    have hcard : (W.card : ℝ) * (1 / (b * m)) ≤ 1 / b := calc
      _ ≤ (m : ℝ) * (1 / (b * m)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / b := by field_simp
    exact (add_le_add_right hcard (n : ℝ)).trans (hmargin W hW)
  · intro S T h
    have ha : (n : ℝ) / bp * E.toElection.costOf T < (S.card : ℝ) := by
      have h' := h.2
      change (n : ℝ) / E.toElection.leastInfeasibleCost * E.toElection.costOf T < _ at h'
      rwa [hmin] at h'
    let t := ∑ c ∈ T, E.cost c
    have ht : E.toElection.costOf T = (t : ℝ) := rationalCost_eq E T
    rw [ht, div_mul_eq_mul_div, div_lt_iff₀ hbp] at ha
    have hnat : n * t + 1 ≤ S.card * bpNat := by
      have hcast : ((n * t : ℕ) : ℝ) < ((S.card * bpNat : ℕ) : ℝ) := by
        simpa [bp] using ha
      have hh : n * t < S.card * bpNat := by exact_mod_cast hcast
      exact hh
    have hS : (S.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    have hT : (t : ℝ) < bp := by
      by_contra! hc
      have hmul := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ n by positivity)
      have hmul' := mul_le_mul_of_nonneg_right hS hbp.le
      linarith only [ha, hmul, hmul']
    have hT' : (t : ℝ) ≤ b := by
      have hf := E.toElection.feasible_of_costOf_lt_leastInfeasibleCost
        (W := T) (by rw [hmin, ht]; exact hT)
      exact ht ▸ hf
    rw [ht]
    have hqt : q * (t : ℝ) = ((n : ℝ) * t + (t : ℝ) / b) / bp := by
      rw [hq]
      field_simp
    rw [hqt, div_le_iff₀ hbp]
    have htdiv : (t : ℝ) / b ≤ 1 := (div_le_one₀ hb).2 hT'
    have hnat' : (n : ℝ) * t + 1 ≤ (S.card : ℝ) * bp := by
      dsimp [bp]
      exact_mod_cast hnat
    linarith only [htdiv, hnat']

/-- The same stable search output satisfies the two quota conditions. -/
theorem both_quotas_of_shifted_stability (E : RationalElection n m) {bpNat : ℕ}
    (hb : (BudgetThreshold.compute E.budget E.costList).ret = some bpNat)
    (S : RationalSearchState n m)
    (hs : S.FullyStable E (shiftedRate n E.budget bpNat))
    (hcost : S.capCost E (shiftedRate n E.budget bpNat) ≤ n) :
    E.toElection.additamentCorePlus .hare 1 S.selected ∧
      E.toElection.additamentCore .droop 1 S.selected := by
  let q := shiftedRate n E.budget bpNat
  let R := E.toElection
  obtain ⟨hhare, hfeas, _, hdroop⟩ := shiftedRate_spec E hb
  have hcap : (S.capCost E q : ℝ) = (q : ℝ) * R.costOf S.selected := by
    unfold RationalSearchState.capCost Election.costOf
    push_cast
    rw [Finset.mul_sum]
    rfl
  have hbudget : (q : ℝ) * R.costOf S.selected ≤ n := by
    rw [← hcap]
    exact_mod_cast hcost
  have hf : R.feasible S.selected := (hfeas S.selected).mp hbudget
  refine ⟨⟨hf, ?_⟩, ⟨hf, ?_⟩⟩
  · intro D hD
    have hdc : 0 ≤ R.deviationCost D :=
      Finset.sum_nonneg (fun c _ => mul_nonneg (R.cost_pos c).le (D.z_nonneg c))
    have hqa : (q : ℝ) * R.deviationCost D ≤ ∑ i, D.y i :=
      (mul_le_mul_of_nonneg_right hhare hdc).trans hD
    exact no_block_of_fullyStable hs D hqa
  · intro C T hC hblock
    let D := Deviation.ofCommittee hC.1 T
    have hy : (∑ i, D.y i) = (C.card : ℝ) := by
      simp [D, Deviation.ofCommittee]
    have hz : R.deviationCost D = R.costOf T := by
      simp [D, Election.deviationCost, Election.costOf, Deviation.ofCommittee, mul_ite]
    have ha : (q : ℝ) * R.deviationCost D ≤ ∑ i, D.y i := by
      rw [hy, hz]
      exact hdroop C T hC
    exact no_block_of_fullyStable hs D ha
      ((R.blocks_ofCommittee_iff S.selected T hC.1 (fun i => R.favorite i S.selected) 1).2 hblock)

/-- The share of the executable correctness proof outside the deletion routine.
The parameter is a specification of the actual preparation and grid computations. -/
theorem rationalSearch_correct_of_removal (E : RationalElection n m)
    (hdelete : ∀ bp, (BudgetThreshold.compute E.budget E.costList).ret = some bp →
      let q := shiftedRate n E.budget bp
      let δ : ℚ := 1 / ((E.budget : ℚ) * m)
      let M := 4 * n * E.budget * m
      let J := 8 * n * m * E.budget * m
      let passFuel := 1 + 4 * n * m * M * E.budget * m
      ∀ S : RationalSearchState n m, S.Eligible E q →
        (∀ c ∈ S.selected, q * (E.cost c : ℚ) ≤ n) →
        (n : ℚ) < S.capCost E q →
        (n : ℚ) + (S.selected.card : ℚ) * δ ≤ S.capCost E q →
        ∃ d ∈ S.selected, ∃ P : RationalSearchState n m,
          rationalPrepare E q δ passFuel S = some (d, P) ∧
          let T := rationalRemoveOnGrid E q d J P
          T.Eligible E q ∧ S.selected.erase d ⊆ T.selected ∧
            (∀ c ∈ T.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
            S.score E q + 3 * (δ : ℝ) / 8 ≤ T.score E q) :
    ∃ W, rationalSearch E = some W ∧ E.toElection.additamentCorePlus .hare 1 W ∧
      E.toElection.additamentCore .droop 1 W := by
  classical
  by_cases hall : E.costList.sum ≤ E.budget
  · have hb := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).mpr hall
    have hbudget := budgetThreshold_realizes_leastInfeasibleCost E
    rw [hb] at hbudget
    have hcore (q : Quota) : E.toElection.additamentCorePlus q 1 Finset.univ := by
      refine ⟨hbudget, fun D _ hblock => ?_⟩
      obtain ⟨i, hi⟩ := D.participant
      have hle := deviationValue_le_of_no_outside_gain (E := E.toElection) (W := Finset.univ) D i
        (fun c hc => (hc (Finset.mem_univ c)).elim)
      exact (not_lt_of_ge hle) (hblock i hi).1
    exact ⟨Finset.univ, by simp only [rationalSearch, if_pos hall], hcore .hare,
      E.toElection.additamentCore_of_plus (hcore .droop)⟩
  obtain ⟨bp, hbp⟩ : ∃ bp, (BudgetThreshold.compute E.budget E.costList).ret = some bp := by
    cases h : (BudgetThreshold.compute E.budget E.costList).ret with
    | none => exact (hall ((BudgetThreshold.compute_eq_none_iff E.budget E.costList).mp h)).elim
    | some bp => exact ⟨bp, rfl⟩
  let q := shiftedRate n E.budget bp
  let δ : ℚ := 1 / ((E.budget : ℚ) * m)
  let M := 4 * n * E.budget * m
  let J := 8 * n * m * E.budget * m
  let passFuel := 1 + 4 * n * m * M * E.budget * m
  let stepFuel := 1 + 8 * n * (2 * m + 1) * E.budget * m + m
  let S₀ := initialSearchState E q
  have hq : 0 ≤ q := by dsimp [q, shiftedRate]; positivity
  have hδ : 0 < δ := by
    have hb : (0 : ℚ) < E.budget := by exact_mod_cast E.budget_pos
    have hm : (0 : ℚ) < m := by exact_mod_cast E.candidates_pos
    exact one_div_pos.mpr (mul_pos hb hm)
  have hS₀ : S₀.Eligible E q := initialSearchState_eligible E q hq
  have hcap₀ (c : Fin m) (hc : c ∈ S₀.selected) : q * (E.cost c : ℚ) ≤ n :=
    (Finset.mem_filter.mp hc).2
  have hcast (S : RationalSearchState n m) :
      (S.capCost E q : ℝ) = (q : ℝ) * E.toElection.costOf S.selected := by
    unfold RationalSearchState.capCost Election.costOf
    push_cast
    rw [Finset.mul_sum]
    rfl
  have hspecific (S : RationalSearchState n m) (hS : S.Eligible E q)
      (hcap : ∀ c ∈ S.selected, q * (E.cost c : ℚ) ≤ n) (hgap : (n : ℚ) < S.capCost E q) :
      ∃ d ∈ S.selected, ∃ P : RationalSearchState n m,
        rationalPrepare E q δ passFuel S = some (d, P) ∧
        let T := rationalRemoveOnGrid E q d J P
        T.Eligible E q ∧ S.selected.erase d ⊆ T.selected ∧
          (∀ c ∈ T.selected \ S.selected, q * (E.cost c : ℚ) ≤ n) ∧
          S.score E q + 3 * (δ : ℝ) / 8 ≤ T.score E q := by
    obtain ⟨_, hf, hm, _⟩ := shiftedRate_spec E hbp
    have hg : ¬ E.toElection.feasible S.selected := by
      intro h
      have hle : (q : ℝ) * E.toElection.costOf S.selected ≤ n := (hf S.selected).mpr h
      rw [← hcast S] at hle
      exact (not_le_of_gt hgap) (by exact_mod_cast hle)
    have hmargin := hm S.selected hg
    change (n : ℝ) + (S.selected.card : ℝ) * (1 / ((E.budget : ℝ) * m)) ≤
      (q : ℝ) * E.toElection.costOf S.selected at hmargin
    rw [← hcast S] at hmargin
    have hδcast : (δ : ℝ) = 1 / ((E.budget : ℝ) * m) := by simp [δ]
    rw [← hδcast] at hmargin
    have hmargin' : (n : ℚ) + (S.selected.card : ℚ) * δ ≤ S.capCost E q := by
      exact_mod_cast hmargin
    exact hdelete bp hbp S hS hcap hgap hmargin'
  have hfuel : ((δ : ℝ) / 8) * m <
      rationalSearchPotential E q δ S₀ + (stepFuel : ℝ) * ((δ : ℝ) / 8) := by
    have hs := (rationalScore_range hq hS₀ hcap₀).1
    have hd : (0 : ℝ) < (δ : ℝ) / 8 := div_pos (by exact_mod_cast hδ) (by norm_num)
    have hpos : (0 : ℝ) ≤ ((δ : ℝ) / 8) * S₀.selected.card := by positivity
    have hcost : ((8 * n * (2 * m + 1) * E.budget * m : ℕ) : ℝ) * ((δ : ℝ) / 8) =
        (n : ℝ) * (2 * m + 1) := by
      have hb : (0 : ℝ) < E.budget := by exact_mod_cast E.budget_pos
      have hm : (0 : ℝ) < m := by exact_mod_cast E.candidates_pos
      simp only [δ, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast]
      push_cast
      field_simp
    unfold rationalSearchPotential
    have hFuel : (stepFuel : ℝ) = 1 + ((8 * n * (2 * m + 1) * E.budget * m : ℕ) : ℝ) + m := by
      exact_mod_cast (show stepFuel = _ by rfl)
    rw [hFuel, add_mul, add_mul, hcost, one_mul]
    linarith only [hs, hd, hpos]
  obtain ⟨T, hT, hstable, hcap⟩ :=
    rationalSearchLoop_of_removal hq hδ passFuel J hspecific stepFuel S₀ hS₀ hcap₀ hfuel
  refine ⟨T.selected, ?_, both_quotas_of_shifted_stability E hbp T hstable hcap⟩
  rw [rationalSearch, if_neg hall, hbp]
  change (do
    let state ← rationalSearchLoop E q δ passFuel J stepFuel S₀
    pure state.selected) = some T.selected
  rw [hT]
  rfl


/-- The integer fuels of the executable search satisfy the three exact
inequalities used by the preparation potential and the removal grid. -/
theorem appendixD_delete_fuels (n m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    let δ : ℚ := 1 / ((b : ℚ) * m)
    let M := 4 * n * b * m
    let J := 8 * n * m * b * m
    let passFuel := 1 + 4 * n * m * M * b * m
    (4 * n : ℚ) ≤ δ * (M : ℚ) ∧
      ((8 * n * m : ℕ) : ℚ) ≤ δ * (J : ℚ) ∧
      (n : ℚ) * m * M < (passFuel : ℚ) * (δ / 4) := by
  let δ : ℚ := 1 / ((b : ℚ) * m)
  let M := 4 * n * b * m
  let J := 8 * n * m * b * m
  let passFuel := 1 + 4 * n * m * M * b * m
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hδ : 0 < δ := one_div_pos.mpr (mul_pos hbq hmq)
  have hM : δ * (M : ℚ) = 4 * n := by
    dsimp [δ, M]
    push_cast
    field_simp
    <;> ring
  have hJ : δ * (J : ℚ) = ((8 * n * m : ℕ) : ℚ) := by
    dsimp [δ, J]
    push_cast
    field_simp
    <;> ring
  have hPass : (passFuel : ℚ) * (δ / 4) = (n : ℚ) * m * M + δ / 4 := by
    dsimp [passFuel, δ]
    push_cast
    field_simp
    <;> ring
  change _ ≤ δ * (M : ℚ) ∧ _ ≤ δ * (J : ℚ) ∧ _ < (passFuel : ℚ) * (δ / 4)
  rw [hM, hJ, hPass]
  exact ⟨le_rfl, le_rfl, lt_add_of_pos_right _ (div_pos hδ (by norm_num))⟩

/-- The concrete rational search terminates and returns one committee meeting
both quota guarantees. -/
theorem rationalSearch_correct (E : RationalElection n m) :
    ∃ W, rationalSearch E = some W ∧ E.toElection.additamentCorePlus .hare 1 W ∧
      E.toElection.additamentCore .droop 1 W := by
  refine rationalSearch_correct_of_removal E ?_
  intro bp hbp
  dsimp only
  intro S hS hcap hgap hmargin
  let q := shiftedRate n E.budget bp
  let δ : ℚ := 1 / ((E.budget : ℚ) * m)
  let M := 4 * n * E.budget * m
  let J := 8 * n * m * E.budget * m
  let passFuel := 1 + 4 * n * m * M * E.budget * m
  have ⟨hM, hJ, htime⟩ := appendixD_delete_fuels n m E.budget E.candidates_pos E.budget_pos
  have hm₀ : (0 : ℚ) < m := by exact_mod_cast E.candidates_pos
  have hb₀ : (0 : ℚ) < E.budget := by exact_mod_cast E.budget_pos
  have hδ : 0 < δ := one_div_pos.mpr (mul_pos hb₀ hm₀)
  have hfuel : S.transferGamma E M < (passFuel : ℚ) * (δ / 4) :=
    ((RationalSearchState.transferGamma_bounds hS.preparedAmounts M).2).trans_lt htime
  obtain ⟨P, hP⟩ := prepareDeletion_run hS hδ hgap hmargin M hM passFuel hfuel
  have ⟨hT, hsub, _, hcost, hscore⟩ := gridRemoval_progress_run P hδ J hJ
  exact ⟨P.target, P.target_selected, ⟨S.selected, P.amounts⟩, hP, hT, hsub, hcost, hscore⟩

/-- For the fixed dimensions and budget of Appendix D, every positive shift
misses a blocking fractional deviation in some rational election. -/
theorem no_uniform_fractional_droop_shift (shift : ℝ) (hshift : 0 < shift) :
    ∃ (E : RationalElection 2 3) (d : Fin 3), E.unitCosts ∧ E.budget = 1 ∧
      E.toElection.feasible {d} ∧ ¬ E.toElection.additamentCorePlus .droop 1 {d} ∧
      ∀ D : Deviation 2 3,
        (E.toElection.rate .droop + shift) * E.toElection.deviationCost D ≤
            ∑ i, D.y i →
        ¬ E.toElection.blocks {d} D (fun i => E.toElection.favorite i {d}) 1 := by
  have hlow : (0 : ℝ) < min 1 shift := lt_min zero_lt_one hshift
  obtain ⟨ε, he₀, he₁⟩ := exists_rat_btwn hlow
  have he_pos : (0 : ℚ) < ε := by exact_mod_cast he₀
  have he_one : ε < 1 := by exact_mod_cast (he₁.trans_le (min_le_left 1 shift))
  have he_shift : (ε : ℝ) < shift := he₁.trans_le (min_le_right 1 shift)
  let E : RationalElection 2 3 :=
    { voters_pos := by decide
      candidates_pos := by decide
      cost := fun _ => 1
      cost_pos := fun _ => by decide
      budget := 1
      budget_pos := by decide
      utility := ![![1, 0, 0], ![ε, 1, 0]]
      utility_nonneg := by intro i c; fin_cases i <;> fin_cases c <;> simp [he_pos.le]
      utility_le_one := by intro i c; fin_cases i <;> fin_cases c <;> simp [he_one.le]
      utility_attains_one := by
        intro i
        fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩ }
  let W : Finset (Fin 3) := {2}
  have hu : E.toElection.unitCosts := fun _ => by simp [E, RationalElection.toElection]
  have hr : E.toElection.rate .droop = 1 := by
    unfold Election.rate
    rw [E.toElection.leastInfeasibleCost_eq_succ (k := 1) hu (by simp [E, RationalElection.toElection])
      (by decide)]
    norm_num
  have hV (i : Fin 2) : E.toElection.value i W = 0 := by
    fin_cases i <;> simp [W, E, FairDivision.additiveValue, RationalElection.toElection]
  have ha (i : Fin 2) : E.toElection.favorite i W = 1 := by
    apply le_antisymm (E.toElection.favoriteIn_le_one i W Finset.univ)
    fin_cases i
    · have h := E.toElection.utility_le_favoriteIn (W := W) (X := Finset.univ)
        (c := 0) 0 (by decide)
      simpa [E, RationalElection.toElection] using h
    · have h := E.toElection.utility_le_favoriteIn (W := W) (X := Finset.univ)
        (c := 1) 1 (by decide)
      simpa [E, RationalElection.toElection] using h
  have hd (D : Deviation 2 3) :
      E.toElection.deviationCost D = D.z 0 + D.z 1 + D.z 2 := by
    simp [Election.deviationCost, E, RationalElection.toElection, Fin.sum_univ_three, add_assoc]
  have hd₀ (D : Deviation 2 3) : E.toElection.deviationValue W D 0 = D.z 0 := by
    simp [Election.deviationValue, FairDivision.fractionalValue, E, RationalElection.toElection,
      W, Fin.sum_univ_three]
  have hd₁ (D : Deviation 2 3) :
      E.toElection.deviationValue W D 1 = (ε : ℝ) * D.z 0 + D.z 1 := by
    simp [Election.deviationValue, FairDivision.fractionalValue, E, RationalElection.toElection,
      W, Fin.sum_univ_three, mul_comm]
  refine ⟨E, 2, (fun _ => rfl), rfl, ?_, ?_, ?_⟩
  · change E.toElection.costOf W ≤ E.toElection.budget
    rw [E.toElection.costOf_eq_card hu]
    simp [W, E, RationalElection.toElection]
  · change ¬ E.toElection.additamentCorePlus .droop 1 W
    intro h
    let D : Deviation 2 3 :=
      { y := ![1, (ε : ℝ)]
        z := ![1, 0, 0]
        y_nonneg := by intro i; fin_cases i <;> simp [he₀.le]
        z_nonneg := by intro c; fin_cases c <;> simp
        participant := ⟨0, by simp⟩ }
    have haf : E.toElection.affordable .droop D := by
      change E.toElection.rate .droop * E.toElection.deviationCost D < ∑ i, D.y i
      rw [hr, hd]
      simp [Fin.sum_univ_two, D, he₀]
    apply h.2 D haf
    intro i hi
    fin_cases i
    · simp [hV, ha, hd₀, D]
    · simp [hV, ha, hd₁, D, he₀]
  · intro D haf hblocks
    change E.toElection.blocks W D (fun i => E.toElection.favorite i W) 1 at hblocks
    change (E.toElection.rate .droop + shift) * E.toElection.deviationCost D ≤ _ at haf
    rw [hr, Fin.sum_univ_two] at haf
    have hb₀ : D.y 0 ≤ D.z 0 := by
      by_cases h : 0 < D.y 0
      · simpa [hV, ha, hd₀] using (hblocks 0 h).2
      · exact (le_of_not_gt h).trans (D.z_nonneg 0)
    have hb₁ : D.y 1 ≤ (ε : ℝ) * D.z 0 + D.z 1 := by
      by_cases h : 0 < D.y 1
      · simpa [hV, ha, hd₁] using (hblocks 1 h).2
      · exact (le_of_not_gt h).trans (by have := D.z_nonneg 0; have := D.z_nonneg 1; positivity)
    have hbalance : D.y 0 + D.y 1 ≤ (1 + (ε : ℝ)) * E.toElection.deviationCost D := by
      rw [hd]
      have h₀ := D.z_nonneg 0
      have h₁ := D.z_nonneg 1
      have h₂ := D.z_nonneg 2
      nlinarith only [hb₀, hb₁, h₁, h₂, mul_nonneg he₀.le h₁, mul_nonneg he₀.le h₂]
    obtain ⟨i, hi⟩ := D.participant
    have hsum : 0 < D.y 0 + D.y 1 := by
      fin_cases i
      · exact add_pos_of_pos_of_nonneg hi (D.y_nonneg 1)
      · exact add_pos_of_nonneg_of_pos (D.y_nonneg 0) hi
    have hc : 0 < E.toElection.deviationCost D := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh))
        (hsum.trans_le hbalance)
    exact (not_lt_of_ge (haf.trans hbalance))
      (mul_lt_mul_of_pos_right (show 1 + (ε : ℝ) < 1 + shift by linarith only [he_shift]) hc)

end AdditamentPB

/-! The fixed RAM program fragment for the two-scan row clipping solver. -/
namespace AdditamentPB.ClipRAM

open OAI.Optimization.LinearProgramming
open scoped BigOperators

namespace Address

abbrev count : ℕ := 1
abbrev utilityBase : ℕ := 40
abbrev payBase : ℕ := 41
abbrev selectedBase : ℕ := 42
abbrev outer : ℕ := 43
abbrev inner : ℕ := 44
abbrev utilityOuter : ℕ := 45
abbrev payOuter : ℕ := 46
abbrev selectedOuter : ℕ := 47
abbrev utilityInner : ℕ := 48
abbrev payInner : ℕ := 49
abbrev selectedInner : ℕ := 50

end Address

namespace Scalar

abbrev reserve : ℕ := 40
abbrev zero : ℕ := 41
abbrev one : ℕ := 42
abbrev selected : ℕ := 43
abbrev utility : ℕ := 44
abbrev amount : ℕ := 45
abbrev ratio : ℕ := 46
abbrev mass : ℕ := 47
abbrev innerSelected : ℕ := 48
abbrev term : ℕ := 49
abbrev innerPay : ℕ := 50
abbrev saturatedPay : ℕ := 51
abbrev freeUtility : ℕ := 52
abbrev numerator : ℕ := 53
abbrev denominator : ℕ := 54
abbrev result : ℕ := 55

end Scalar

private def scanPointers (utility pay selected startUtility startPay startSelected : ℕ) : RAM.Block :=
  .straight [.addrCopy utility startUtility, .addrCopy pay startPay, .addrCopy selected startSelected]

private def nextColumn (utility pay selected : ℕ) : RAM.Block :=
  .straight [.incr utility utility, .incr pay pay, .incr selected selected]

private def innerUpdate : RAM.Block :=
  .seq (.straight [.load Scalar.term Address.utilityInner,
      .mul Scalar.term Scalar.term Scalar.ratio,
      .load Scalar.innerPay Address.payInner])
    (.seq
      (.branch (.scalarLT Scalar.innerPay Scalar.term) (.op (.copy Scalar.term Scalar.innerPay)) .skip)
      (.op (.add Scalar.mass Scalar.mass Scalar.term)))

private def innerStep : RAM.Block :=
  .seq (.op (.load Scalar.innerSelected Address.selectedInner))
    (.seq (.branch (.scalarLT Scalar.zero Scalar.innerSelected) innerUpdate .skip)
      (nextColumn Address.utilityInner Address.payInner Address.selectedInner))

/-- Evaluate the clipping equation at the current breakpoint. -/
def massBlock : RAM.Block :=
  .seq (.op (.mul Scalar.mass Scalar.reserve Scalar.ratio))
    (.seq
      (scanPointers Address.utilityInner Address.payInner Address.selectedInner
        Address.utilityBase Address.payBase Address.selectedBase)
      (.forRange Address.inner Address.count innerStep))

private def classify : RAM.Block :=
  .seq (.straight [.load Scalar.amount Address.payOuter, .div Scalar.ratio Scalar.amount Scalar.utility])
    (.seq massBlock
      (.branch (.scalarLT Scalar.one Scalar.mass)
        (.op (.add Scalar.freeUtility Scalar.freeUtility Scalar.utility))
        (.op (.add Scalar.saturatedPay Scalar.saturatedPay Scalar.amount))))

private def outerClassify : RAM.Block :=
  .seq (.op (.load Scalar.selected Address.selectedOuter))
    (.branch (.scalarLT Scalar.zero Scalar.selected)
      (.seq (.op (.load Scalar.utility Address.utilityOuter))
        (.branch (.scalarLT Scalar.zero Scalar.utility) classify .skip))
      .skip)

private def outerStep : RAM.Block :=
  .seq outerClassify
    (nextColumn Address.utilityOuter Address.payOuter Address.selectedOuter)

/-- Inputs are three row-base registers, the length, and a positive scalar
reserve. The rows contain utility, amount and selection indicators in that
order. All row addresses must lie above the fixed scalar scratch registers. -/
def clipBlock : RAM.Block :=
  .seq
    (.seq (.straight [.const Scalar.zero 0, .const Scalar.one 1,
        .const Scalar.saturatedPay 0, .const Scalar.freeUtility 0])
      (scanPointers Address.utilityOuter Address.payOuter Address.selectedOuter
        Address.utilityBase Address.payBase Address.selectedBase))
    (.seq (.forRange Address.outer Address.count outerStep)
      (.straight [.sub Scalar.numerator Scalar.one Scalar.saturatedPay,
        .add Scalar.denominator Scalar.reserve Scalar.freeUtility,
        .div Scalar.result Scalar.numerator Scalar.denominator]))

def clipProgram : RAM.Program := clipBlock.compile 0 ++ [.halt 0]

/-- Evaluate the arithmetic of one selected entry, preserving the row memory
and a caller-supplied scalar bound. -/
theorem innerUpdate_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hPay : 55 < s.index Address.payInner)
    (hprod : P (s.data (s.index Address.utilityInner) * s.data Scalar.ratio))
    (hadd : P (s.data Scalar.mass +
      min (s.data (s.index Address.payInner))
        (s.data (s.index Address.utilityInner) * s.data Scalar.ratio))) :
    ∃ t k, k ≤ 7 ∧ RAM.Block.Eval (RAM.Memory.AllData P) innerUpdate s k t ∧
      t.index = s.index ∧
      t.data Scalar.mass = s.data Scalar.mass + min (s.data (s.index Address.payInner))
        (s.data (s.index Address.utilityInner) * s.data Scalar.ratio) ∧
      ∀ a, a ≠ Scalar.mass → a ≠ Scalar.term → a ≠ Scalar.innerPay → t.data a = s.data a := by
  let u := s.data (s.index Address.utilityInner)
  let p := s.data (s.index Address.payInner)
  let x := u * s.data Scalar.ratio
  let w := s.data Scalar.mass
  let s1 := s.putData Scalar.term u
  let s2 := s1.putData Scalar.term x
  let s3 := s2.putData Scalar.innerPay p
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have hs2 : s2.AllData P := hs1.putData _ hprod
  have hs3 : s3.AllData P := hs2.putData _ (hs _)
  have e1 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.load Scalar.term Address.utilityInner)) s 1 s1 :=
    RAM.Block.Eval.op_load _ _ _ hs hs1
  have hprodEq : s1.data Scalar.term * s1.data Scalar.ratio = x := by
    simp only [s1, x, RAM.Memory.putData_same]
    rw [RAM.Memory.putData_ne _ (by decide : Scalar.ratio ≠ Scalar.term)]
  have hs2' : (s1.putData Scalar.term (s1.data Scalar.term * s1.data Scalar.ratio)).AllData P := by
    rw [hprodEq]
    exact hs2
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.mul Scalar.term Scalar.term Scalar.ratio))
      s1 1 s2 := by
    simpa only [hprodEq] using RAM.Block.Eval.op_mul s1 Scalar.term Scalar.term Scalar.ratio hs1 hs2'
  have hp49 : s.index Address.payInner ≠ Scalar.term := by
    change s.index Address.payInner ≠ 49
    omega
  have hpayEq : s2.data (s2.index Address.payInner) = p := by
    simp only [s2, s1, p, RAM.Memory.putData_index]
    rw [RAM.Memory.putData_ne _ hp49, RAM.Memory.putData_ne _ hp49]
  have hs3' : (s2.putData Scalar.innerPay (s2.data (s2.index Address.payInner))).AllData P := by
    rw [hpayEq]
    exact hs3
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.load Scalar.innerPay Address.payInner))
      s2 1 s3 := by
    simpa only [hpayEq] using RAM.Block.Eval.op_load s2 Scalar.innerPay Address.payInner hs2 hs3'
  let B := RAM.Block.branch (.scalarLT Scalar.innerPay Scalar.term)
    (.op (.copy Scalar.term Scalar.innerPay)) .skip
  have h3p : s3.data Scalar.innerPay = p := RAM.Memory.putData_same _ _ _
  have h3x : s3.data Scalar.term = x := by
    simp only [s3, s2, RAM.Memory.putData_ne _ (by decide : Scalar.term ≠ Scalar.innerPay),
      RAM.Memory.putData_same]
  have h3w : s3.data Scalar.mass = w := by simp [s3, s2, s1, w]
  have middle : ∃ s4 j, j ≤ 3 ∧ RAM.Block.Eval (RAM.Memory.AllData P) B s3 j s4 ∧
      s4.index = s3.index ∧ s4.data Scalar.term = min p x ∧
      ∀ a, a ≠ Scalar.term → s4.data a = s3.data a := by
    by_cases hp : p < x
    · let s4 := s3.putData Scalar.term p
      have hs4 : s4.AllData P := hs3.putData _ (hs _)
      have hs4' : (s3.putData Scalar.term (s3.data Scalar.innerPay)).AllData P := by
        rw [h3p]
        exact hs4
      have e4 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.copy Scalar.term Scalar.innerPay)) s3 1 s4 := by
        simpa only [h3p] using RAM.Block.Eval.op_copy s3 Scalar.term Scalar.innerPay hs3 hs4'
      have htest : (RAM.Cond.scalarLT Scalar.innerPay Scalar.term).test s3 = true := by
        simp [RAM.Cond.test, h3p, h3x, hp]
      exact ⟨s4, 3, le_rfl, .branchTrue htest e4, rfl,
        by rw [RAM.Memory.putData_same, min_eq_left hp.le],
        fun a ha => RAM.Memory.putData_ne _ ha _⟩
    · have htest : (RAM.Cond.scalarLT Scalar.innerPay Scalar.term).test s3 = false := by
        simp [RAM.Cond.test, h3p, h3x, hp]
      exact ⟨s3, 1, by norm_num, .branchFalse htest (.skip hs3), rfl,
        h3x.trans (min_eq_right (le_of_not_gt hp)).symm, fun _ _ => rfl⟩
  obtain ⟨s4, j, hj, e4, hi, hmin, hframe⟩ := middle
  let t := s4.putData Scalar.mass (w + min p x)
  have ht : t.AllData P := e4.safe_end.putData _ hadd
  have hsumEq : s4.data Scalar.mass + s4.data Scalar.term = w + min p x := by
    rw [hmin, hframe _ (by decide : Scalar.mass ≠ Scalar.term), h3w]
  have ht' : (s4.putData Scalar.mass (s4.data Scalar.mass + s4.data Scalar.term)).AllData P := by
    rw [hsumEq]
    exact ht
  have e5 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.add Scalar.mass Scalar.mass Scalar.term))
      s4 1 t := by
    simpa only [hsumEq] using RAM.Block.Eval.op_add s4 Scalar.mass Scalar.mass Scalar.term e4.safe_end ht'
  refine ⟨t, 3 + (j + 1), by omega, ?_, hi, RAM.Memory.putData_same _ _ _, ?_⟩
  · exact .seq (.seq e1 (.seq e2 (.seq e3 (.skip hs3)))) (.seq e4 e5)
  · intro a hm ha hp
    rw [show t.data a = s4.data a from RAM.Memory.putData_ne _ hm _, hframe _ ha]
    simp only [s3, s2, s1, RAM.Memory.putData_ne _ hp, RAM.Memory.putData_ne _ ha]

/-- The inner loop contributes the minimum of the payment and scaled utility
only for a selected column, then advances all three row pointers. -/
theorem innerStep_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hq : s.data Scalar.zero = 0)
    (hU : 55 < s.index Address.utilityInner) (hP : 55 < s.index Address.payInner)
    (hprod : P (s.data (s.index Address.utilityInner) * s.data Scalar.ratio))
    (hadd : P (s.data Scalar.mass +
      min (s.data (s.index Address.payInner))
        (s.data (s.index Address.utilityInner) * s.data Scalar.ratio))) :
    ∃ t k, k ≤ 13 ∧ RAM.Block.Eval (RAM.Memory.AllData P) innerStep s k t ∧
      t.index Address.utilityInner = s.index Address.utilityInner + 1 ∧
      t.index Address.payInner = s.index Address.payInner + 1 ∧
      t.index Address.selectedInner = s.index Address.selectedInner + 1 ∧
      (∀ a, a ≠ Address.utilityInner → a ≠ Address.payInner → a ≠ Address.selectedInner →
        t.index a = s.index a) ∧
      t.data Scalar.mass = s.data Scalar.mass +
        (if 0 < s.data (s.index Address.selectedInner) then min (s.data (s.index Address.payInner))
          (s.data (s.index Address.utilityInner) * s.data Scalar.ratio) else 0) ∧
      ∀ a, a ≠ Scalar.mass → a ≠ Scalar.term → a ≠ Scalar.innerPay →
        a ≠ Scalar.innerSelected → t.data a = s.data a := by
  let w := s.data Scalar.mass
  let p := s.data (s.index Address.payInner)
  let x := s.data (s.index Address.utilityInner) * s.data Scalar.ratio
  let flag := s.data (s.index Address.selectedInner)
  let s1 := s.putData Scalar.innerSelected flag
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have e1 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.load Scalar.innerSelected Address.selectedInner)) s 1 s1 :=
    RAM.Block.Eval.op_load _ _ _ hs hs1
  have hUk : s.index Address.utilityInner ≠ Scalar.innerSelected := by
    change _ ≠ 48
    omega
  have hPk : s.index Address.payInner ≠ Scalar.innerSelected := by
    change _ ≠ 48
    omega
  have hflag : s1.data Scalar.innerSelected = flag := RAM.Memory.putData_same _ _ _
  have hzero : s1.data Scalar.zero = 0 := by simpa [s1] using hq
  have hmass : s1.data Scalar.mass = w := by simp [s1, w]
  have hp : s1.data (s1.index Address.payInner) = p := by
    simp only [s1, p, RAM.Memory.putData_index, RAM.Memory.putData_ne _ hPk]
  have hx : s1.data (s1.index Address.utilityInner) * s1.data Scalar.ratio = x := by
    simp only [s1, x, RAM.Memory.putData_index, RAM.Memory.putData_ne _ hUk,
      RAM.Memory.putData_ne _ (by decide : Scalar.ratio ≠ Scalar.innerSelected)]
  let B := RAM.Block.branch (.scalarLT Scalar.zero Scalar.innerSelected) innerUpdate .skip
  have econd : ∃ s2 j, j ≤ 9 ∧ RAM.Block.Eval (RAM.Memory.AllData P) B s1 j s2 ∧
      s2.index = s.index ∧ s2.data Scalar.mass = w + (if 0 < flag then min p x else 0) ∧
      ∀ a, a ≠ Scalar.mass → a ≠ Scalar.term → a ≠ Scalar.innerPay →
        a ≠ Scalar.innerSelected → s2.data a = s.data a := by
    by_cases hf : 0 < flag
    · obtain ⟨s2, j, hj, eval, hi, hv, hframe⟩ := innerUpdate_correct P s1 hs1 hP
        (hx.symm ▸ hprod) (by simpa only [hmass, hp, hx] using hadd)
      have htest : (RAM.Cond.scalarLT Scalar.zero Scalar.innerSelected).test s1 = true := by
        simp [RAM.Cond.test, hzero, hflag, hf]
      refine ⟨s2, 1+j+1, by omega, .branchTrue htest eval, hi, ?_, ?_⟩
      · simpa only [hmass, hp, hx, if_pos hf] using hv
      · intro a hm ht hp hf
        rw [hframe a hm ht hp]
        exact RAM.Memory.putData_ne _ hf _
    · have htest : (RAM.Cond.scalarLT Scalar.zero Scalar.innerSelected).test s1 = false := by
        simp [RAM.Cond.test, hzero, hflag, hf]
      refine ⟨s1, 1, by norm_num, .branchFalse htest (.skip hs1), rfl, ?_, ?_⟩
      · rw [hmass, if_neg hf, add_zero]
      · intro a _ _ _ ha
        exact RAM.Memory.putData_ne _ ha _
  obtain ⟨s2, j, hj, e2, hi, hfinal, hframe⟩ := econd
  let s3 := s2.putIndex Address.utilityInner (s2.index Address.utilityInner + 1)
  let s4 := s3.putIndex Address.payInner (s3.index Address.payInner + 1)
  let t := s4.putIndex Address.selectedInner (s4.index Address.selectedInner + 1)
  have hs2 := e2.safe_end
  have hs3 : s3.AllData P := hs2
  have hs4 : s4.AllData P := hs3
  have ht : t.AllData P := hs4
  have e3 := RAM.Block.Eval.op_incr s2 Address.utilityInner Address.utilityInner hs2 hs3
  have e4 := RAM.Block.Eval.op_incr s3 Address.payInner Address.payInner hs3 hs4
  have e5 := RAM.Block.Eval.op_incr s4 Address.selectedInner Address.selectedInner hs4 ht
  refine ⟨t, 1 + (j + 3), by omega, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.skip ht))))),
    ?_, ?_, ?_, ?_, hfinal, hframe⟩
  · simp [t, s4, s3, hi]
  · simp [t, s4, s3, hi]
  · simp [t, s4, s3, hi]
  · intro a hu hp hs
    simp only [t, s4, s3, RAM.Memory.putIndex_ne _ hu, RAM.Memory.putIndex_ne _ hp,
      RAM.Memory.putIndex_ne _ hs, hi]

private def utilityTerm (s : RAM.Memory ℚ) (j : ℕ) : ℚ :=
  s.data (s.index Address.utilityBase + j) * s.data Scalar.ratio

private def clippedTerm (s : RAM.Memory ℚ) (j : ℕ) : ℚ :=
  min (s.data (s.index Address.payBase + j)) (utilityTerm s j)

private def clippedTermIfSelected (s : RAM.Memory ℚ) (j : ℕ) : ℚ :=
  if 0 < s.data (s.index Address.selectedBase + j) then clippedTerm s j else 0

/-- Clipping mass of the first `j` columns at the given breakpoint. -/
def massPrefix (s : RAM.Memory ℚ) (j : ℕ) : ℚ :=
  s.data Scalar.reserve * s.data Scalar.ratio +
    ∑ i ∈ Finset.range j, clippedTermIfSelected s i

private structure MassAt (s : RAM.Memory ℚ) (j : ℕ) (t : RAM.Memory ℚ) : Prop where
  cursor : t.index Address.inner = j
  utilityPointer : t.index Address.utilityInner = s.index Address.utilityBase + j
  payPointer : t.index Address.payInner = s.index Address.payBase + j
  selectedPointer : t.index Address.selectedInner = s.index Address.selectedBase + j
  massSum : t.data Scalar.mass = massPrefix s j
  dataFrame : ∀ a, a ≠ Scalar.mass → a ≠ Scalar.term → a ≠ Scalar.innerPay →
    a ≠ Scalar.innerSelected → t.data a = s.data a
  indexFrame : ∀ a, a ≠ Address.inner → a ≠ Address.utilityInner → a ≠ Address.payInner →
    a ≠ Address.selectedInner → t.index a = s.index a

/-- The complete RAM mass scan computes the clipping-equation left side.
The scalar safety hypotheses describe each intermediate product and sum. -/
theorem massBlock_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ)
    (hs : s.AllData P) (hz : s.data Scalar.zero = 0) (hm : s.index Address.count = m)
    (hu : 55 < s.index Address.utilityBase) (hp : 55 < s.index Address.payBase)
    (hsel : 55 < s.index Address.selectedBase)
    (hzero : P (massPrefix s 0)) (hprod : ∀ j < m, P (utilityTerm s j))
    (hadd : ∀ j < m, P (massPrefix s j + clippedTerm s j)) :
    ∃ t k, k ≤ 16 * m + 6 ∧ RAM.Block.Eval (RAM.Memory.AllData P) massBlock s k t ∧
      t.data Scalar.mass = massPrefix s m ∧
      (∀ a, a ≠ Scalar.mass → a ≠ Scalar.term → a ≠ Scalar.innerPay →
        a ≠ Scalar.innerSelected → t.data a = s.data a) ∧
      ∀ a, a ≠ Address.inner → a ≠ Address.utilityInner → a ≠ Address.payInner →
        a ≠ Address.selectedInner → t.index a = s.index a := by
  let s1 := s.putData Scalar.mass (s.data Scalar.reserve * s.data Scalar.ratio)
  let s2 := s1.putIndex Address.utilityInner (s1.index Address.utilityBase)
  let s3 := s2.putIndex Address.payInner (s2.index Address.payBase)
  let s4 := s3.putIndex Address.selectedInner (s3.index Address.selectedBase)
  have hs1 : s1.AllData P := hs.putData _ (by simpa [massPrefix] using hzero)
  have hs2 : s2.AllData P := hs1
  have hs3 : s3.AllData P := hs2
  have hs4 : s4.AllData P := hs3
  have e1 := RAM.Block.Eval.op_mul s Scalar.mass Scalar.reserve Scalar.ratio hs hs1
  have e2 := RAM.Block.Eval.op_addrCopy s1 Address.utilityInner Address.utilityBase hs1 hs2
  have e3 := RAM.Block.Eval.op_addrCopy s2 Address.payInner Address.payBase hs2 hs3
  have e4 := RAM.Block.Eval.op_addrCopy s3 Address.selectedInner Address.selectedBase hs3 hs4
  have hMstart : MassAt s 0 (s4.putIndex Address.inner 0) := by
    constructor
    · simp [s4, s3, s2, s1]
    · simp [s4, s3, s2, s1]
    · simp [s4, s3, s2, s1]
    · simp [s4, s3, s2, s1]
    · simp [s4, s3, s2, s1, massPrefix]
    · intro a h _ _ _
      simp [s4, s3, s2, s1, h]
    · intro a h h1 h2 h3
      simp [s4, s3, s2, s1, h, h1, h2, h3]
  let I (j : ℕ) (t : RAM.Memory ℚ) : Prop := t.AllData P ∧ MassAt s j t
  obtain ⟨t, k, hk, hrun, _, hT⟩ :=
    RAM.Block.Eval.forRange_invariant (body := innerStep)
      Address.inner Address.count m 13 I s4 hs4 ⟨hs4, hMstart⟩
      (fun j w ⟨hw, hAt⟩ => ⟨hw, hAt.cursor,
        (hAt.indexFrame _ (by decide) (by decide) (by decide) (by decide)).trans hm⟩)
      (by
        intro j hj w ⟨hw, hAt⟩
        have hread (i : ℕ) (hi : 55 < i) : w.data i = s.data i :=
          hAt.dataFrame i
            (by change i ≠ 47; omega) (by change i ≠ 49; omega)
            (by change i ≠ 50; omega) (by change i ≠ 48; omega)
        have hU : 55 < w.index Address.utilityInner := by rw [hAt.utilityPointer]; omega
        have hP : 55 < w.index Address.payInner := by rw [hAt.payPointer]; omega
        have hSel : 55 < w.index Address.selectedInner := by rw [hAt.selectedPointer]; omega
        have hRatio := hAt.dataFrame Scalar.ratio (by decide) (by decide) (by decide) (by decide)
        have hZero := (hAt.dataFrame Scalar.zero (by decide) (by decide) (by decide) (by decide)).trans hz
        have hUterm : w.data (w.index Address.utilityInner) * w.data Scalar.ratio = utilityTerm s j := by
          rw [hread _ hU, hAt.utilityPointer, hRatio]
          rfl
        have hPterm : w.data (w.index Address.payInner) = s.data (s.index Address.payBase + j) := by
          rw [hread _ hP, hAt.payPointer]
        have hSelTerm : w.data (w.index Address.selectedInner) = s.data (s.index Address.selectedBase + j) := by
          rw [hread _ hSel, hAt.selectedPointer]
        obtain ⟨z, l, hl, eval, hu', hp', hs', hi', hadd', hd'⟩ :=
          innerStep_correct P w hw hZero hU hP (hUterm.symm ▸ hprod j hj)
            (by simpa only [hAt.massSum, hPterm, hUterm, clippedTerm] using hadd j hj)
        let z' := z.putIndex Address.inner (z.index Address.inner + 1)
        have hcursor : z.index Address.inner = j :=
          (hi' _ (by decide) (by decide) (by decide)).trans hAt.cursor
        refine ⟨z, l, hl, eval, eval.safe_end, ?_⟩
        change MassAt s (j+1) z'
        constructor
        · simp only [z', RAM.Memory.putIndex_same, hcursor]
        · simp only [z', RAM.Memory.putIndex_ne _ (by decide : Address.utilityInner ≠ Address.inner),
            hu', hAt.utilityPointer, Nat.add_assoc]
        · simp only [z', RAM.Memory.putIndex_ne _ (by decide : Address.payInner ≠ Address.inner),
            hp', hAt.payPointer, Nat.add_assoc]
        · simp only [z', RAM.Memory.putIndex_ne _ (by decide : Address.selectedInner ≠ Address.inner),
            hs', hAt.selectedPointer, Nat.add_assoc]
        · change z.data Scalar.mass = _
          rw [hadd', hAt.massSum, hUterm, hPterm, hSelTerm]
          simp only [massPrefix, Finset.sum_range_succ, clippedTermIfSelected, clippedTerm, add_assoc]
        · intro a a1 a2 a3 a4
          change z.data a = _
          exact (hd' a a1 a2 a3 a4).trans (hAt.dataFrame a a1 a2 a3 a4)
        · intro a a1 a2 a3 a4
          rw [show z'.index a = z.index a from RAM.Memory.putIndex_ne _ a1 _,
            hi' a a2 a3 a4, hAt.indexFrame a a1 a2 a3 a4])
  exact ⟨t, 1 + (3 + k), by omega, .seq e1 (.seq (.seq e2 (.seq e3 (.seq e4 (.skip hs4)))) hrun),
    hT.massSum, hT.dataFrame, hT.indexFrame⟩

/-- A selected positive-utility candidate is saturated precisely when the
complete breakpoint load is at most one. The block charges the inner scan
plus a constant number of instructions. -/
theorem classify_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ)
    (hs : s.AllData P) (hm : s.index Address.count = m)
    (hz : s.data Scalar.zero = 0) (ho : s.data Scalar.one = 1)
    (hu : 55 < s.index Address.utilityBase) (hp : 55 < s.index Address.payBase)
    (hsel : 55 < s.index Address.selectedBase)
    (hpos : 0 < s.data Scalar.utility)
    (hratio : P (s.data (s.index Address.payOuter) / s.data Scalar.utility))
    (hfree : P (s.data Scalar.freeUtility + s.data Scalar.utility))
    (hsat : P (s.data Scalar.saturatedPay + s.data (s.index Address.payOuter))) :
    let sx := (s.putData Scalar.amount (s.data (s.index Address.payOuter))).putData
      Scalar.ratio (s.data (s.index Address.payOuter) / s.data Scalar.utility)
    P (massPrefix sx 0) →
    (∀ j < m, P (utilityTerm sx j)) →
    (∀ j < m, P (massPrefix sx j + clippedTerm sx j)) →
    ∃ t k, k ≤ 16 * m + 11 ∧ RAM.Block.Eval (RAM.Memory.AllData P) classify s k t ∧
      t.data Scalar.freeUtility =
        s.data Scalar.freeUtility + (if 1 < massPrefix sx m then s.data Scalar.utility else 0) ∧
      t.data Scalar.saturatedPay =
        s.data Scalar.saturatedPay + (if 1 < massPrefix sx m then 0 else s.data (s.index Address.payOuter)) ∧
      (∀ i, i ≠ Scalar.amount → i ≠ Scalar.ratio → i ≠ Scalar.mass → i ≠ Scalar.term →
        i ≠ Scalar.innerPay → i ≠ Scalar.innerSelected → i ≠ Scalar.freeUtility →
        i ≠ Scalar.saturatedPay → t.data i = s.data i) ∧
      ∀ i, i ≠ Address.inner → i ≠ Address.utilityInner → i ≠ Address.payInner →
        i ≠ Address.selectedInner → t.index i = s.index i := by
  let v := s.data Scalar.utility
  let p := s.data (s.index Address.payOuter)
  let s1 := s.putData Scalar.amount p
  let sx := s1.putData Scalar.ratio (p / v)
  change P (massPrefix sx 0) → (∀ j < m, P (utilityTerm sx j)) →
    (∀ j < m, P (massPrefix sx j + clippedTerm sx j)) → _
  intro h0 hprod hadd
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have hsx : sx.AllData P := hs1.putData _ hratio
  have e1 := RAM.Block.Eval.op_load s Scalar.amount Address.payOuter hs hs1
  have hunchanged : s1.data Scalar.utility = v :=
    RAM.Memory.putData_ne s (by decide : Scalar.utility ≠ Scalar.amount) _
  have hpayment : s1.data Scalar.amount = p := RAM.Memory.putData_same _ _ _
  have hsx' : (s1.putData Scalar.ratio (s1.data Scalar.amount / s1.data Scalar.utility)).AllData P := by
    rw [hpayment, hunchanged]
    exact hsx
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.div Scalar.ratio Scalar.amount Scalar.utility)) s1 1 sx := by
    have hv : s1.data Scalar.utility ≠ 0 := hunchanged.symm ▸ hpos.ne'
    simpa only [hpayment, hunchanged] using RAM.Block.Eval.op_div s1 _ _ _ hv hs1 hsx'
  have hDataSx (i : ℕ) (h1 : i ≠ Scalar.amount) (h2 : i ≠ Scalar.ratio) :
      sx.data i = s.data i := by
    simp only [sx, s1, RAM.Memory.putData_ne _ h1, RAM.Memory.putData_ne _ h2]
  have hz' := (hDataSx Scalar.zero (by decide) (by decide)).trans hz
  obtain ⟨u, k, hk, eu, hmass, hdata, haddr⟩ :=
    massBlock_correct P sx m hsx hz' hm hu hp hsel h0 hprod hadd
  have hsafe := eu.safe_end
  have hD (i : ℕ) (h1 : i ≠ Scalar.mass) (h2 : i ≠ Scalar.term)
      (h3 : i ≠ Scalar.innerPay) (h4 : i ≠ Scalar.innerSelected)
      (h5 : i ≠ Scalar.amount) (h6 : i ≠ Scalar.ratio) :
      u.data i = s.data i := (hdata i h1 h2 h3 h4).trans (hDataSx i h5 h6)
  have hf1 : u.data Scalar.freeUtility = s.data Scalar.freeUtility :=
    hD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1' : u.data Scalar.saturatedPay = s.data Scalar.saturatedPay :=
    hD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv1 : u.data Scalar.utility = v :=
    hD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp1 : u.data Scalar.amount = p :=
    (hdata _ (by decide) (by decide) (by decide) (by decide)).trans
      ((RAM.Memory.putData_ne _ (by decide : Scalar.amount ≠ Scalar.ratio) _).trans hpayment)
  have ho1 : u.data Scalar.one = 1 :=
    (hD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ho
  by_cases hbranch : (1 : ℚ) < massPrefix sx m
  · let t := u.putData Scalar.freeUtility (s.data Scalar.freeUtility + v)
    have ht : (u.putData Scalar.freeUtility
        (u.data Scalar.freeUtility + u.data Scalar.utility)).AllData P := by
      rw [hf1, hv1]
      exact hsafe.putData _ hfree
    have ea : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.add Scalar.freeUtility Scalar.freeUtility Scalar.utility)) u 1 t := by
      simpa only [hf1, hv1] using RAM.Block.Eval.op_add u _ _ _ hsafe ht
    have hb : (RAM.Cond.scalarLT Scalar.one Scalar.mass).test u = true := by
      simp [RAM.Cond.test, ho1, hmass, hbranch]
    dsimp only [sx, s1, p, v] at hbranch
    refine ⟨t, 2 + (k + 3), by omega, ?_, ?_, ?_, ?_, haddr⟩
    · exact .seq (.seq e1 (.seq e2 (.skip hsx))) (.seq eu (.branchTrue hb ea))
    · simp only [t, RAM.Memory.putData_same, if_pos hbranch, v]
    · simp only [t, RAM.Memory.putData_ne _ (by decide : Scalar.saturatedPay ≠ Scalar.freeUtility),
        hs1', if_pos hbranch, add_zero]
    · intro i hi1 hi2 hi3 hi4 hi5 hi6 hi7 _
      exact (RAM.Memory.putData_ne _ hi7 _).trans (hD i hi3 hi4 hi5 hi6 hi1 hi2)
  · let t := u.putData Scalar.saturatedPay (s.data Scalar.saturatedPay + p)
    have ht : (u.putData Scalar.saturatedPay
        (u.data Scalar.saturatedPay + u.data Scalar.amount)).AllData P := by
      rw [hs1', hp1]
      exact hsafe.putData _ hsat
    have ea : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.add Scalar.saturatedPay Scalar.saturatedPay Scalar.amount)) u 1 t := by
      simpa only [hs1', hp1] using RAM.Block.Eval.op_add u _ _ _ hsafe ht
    have hb : (RAM.Cond.scalarLT Scalar.one Scalar.mass).test u = false := by
      simp [RAM.Cond.test, ho1, hmass, hbranch]
    dsimp only [sx, s1, p, v] at hbranch
    refine ⟨t, 2 + (k + 2), by omega, ?_, ?_, ?_, ?_, haddr⟩
    · exact .seq (.seq e1 (.seq e2 (.skip hsx))) (.seq eu (.branchFalse hb ea))
    · simp only [t, RAM.Memory.putData_ne _ (by decide : Scalar.freeUtility ≠ Scalar.saturatedPay),
        hf1, if_neg hbranch, add_zero]
    · simp only [t, RAM.Memory.putData_same, if_neg hbranch, p]
    · intro i hi1 hi2 hi3 hi4 hi5 hi6 _ hi8
      exact (RAM.Memory.putData_ne _ hi8 _).trans (hD i hi3 hi4 hi5 hi6 hi1 hi2)

private structure ClipRowsAgree (s t : RAM.Memory ℚ) : Prop where
  reserve : t.data Scalar.reserve = s.data Scalar.reserve
  utilityBase : t.index Address.utilityBase = s.index Address.utilityBase
  payBase : t.index Address.payBase = s.index Address.payBase
  selectedBase : t.index Address.selectedBase = s.index Address.selectedBase
  dataAbove : ∀ a, 55 < a → t.data a = s.data a

private theorem ClipRowsAgree.refl (s : RAM.Memory ℚ) : ClipRowsAgree s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem ClipRowsAgree.trans {s t w : RAM.Memory ℚ}
    (h₁ : ClipRowsAgree s t) (h₂ : ClipRowsAgree t w) : ClipRowsAgree s w :=
  ⟨h₂.reserve.trans h₁.reserve, h₂.utilityBase.trans h₁.utilityBase,
    h₂.payBase.trans h₁.payBase, h₂.selectedBase.trans h₁.selectedBase,
    fun a ha => (h₂.dataAbove a ha).trans (h₁.dataAbove a ha)⟩

/-- The row selection and clipping coefficients, read by address. -/
def rowSelected (s : RAM.Memory ℚ) (i : ℕ) : Prop :=
  0 < s.data (s.index Address.selectedBase + i)
instance (s : RAM.Memory ℚ) (i : ℕ) : Decidable (rowSelected s i) :=
  inferInstanceAs (Decidable (0 < s.data (s.index Address.selectedBase+i)))

def rowUtility (s : RAM.Memory ℚ) (i : ℕ) : ℚ :=
  s.data (s.index Address.utilityBase + i)

def rowPayment (s : RAM.Memory ℚ) (i : ℕ) : ℚ :=
  s.data (s.index Address.payBase + i)

def breakpointMass (s : RAM.Memory ℚ) (v : ℚ) (j : ℕ) : ℚ :=
  s.data Scalar.reserve * v +
    ∑ i ∈ Finset.range j, if rowSelected s i then min (rowPayment s i) (rowUtility s i * v) else 0

def candidateRatio (s : RAM.Memory ℚ) (i : ℕ) : ℚ := rowPayment s i / rowUtility s i

private theorem read_massPrefix (s : RAM.Memory ℚ) (j : ℕ) :
    massPrefix s j = breakpointMass s (s.data Scalar.ratio) j := rfl

private theorem ClipRowsAgree.breakpoints {s t : RAM.Memory ℚ} (h : ClipRowsAgree s t)
    (hu : 55 < s.index Address.utilityBase) (hp : 55 < s.index Address.payBase)
    (hsel : 55 < s.index Address.selectedBase) :
    (∀ j, rowUtility t j = rowUtility s j) ∧
    (∀ j, rowPayment t j = rowPayment s j) ∧
    (∀ j, rowSelected t j ↔ rowSelected s j) ∧
    (∀ v j, breakpointMass t v j = breakpointMass s v j) := by
  have hU (j : ℕ) : rowUtility t j = rowUtility s j := by
    unfold rowUtility
    rw [h.utilityBase, h.dataAbove _ (by omega)]
  have hP (j : ℕ) : rowPayment t j = rowPayment s j := by
    unfold rowPayment
    rw [h.payBase, h.dataAbove _ (by omega)]
  have hS (j : ℕ) : rowSelected t j ↔ rowSelected s j := by
    unfold rowSelected
    rw [h.selectedBase, h.dataAbove _ (by omega)]
  refine ⟨hU, hP, hS, ?_⟩
  intro v j
  unfold breakpointMass
  simp only [h.reserve, hU, hP, hS]

/-- The final three instructions solve the classified clipping equation. -/
theorem solveBlock_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P)
    (hnum : P (s.data Scalar.one - s.data Scalar.saturatedPay))
    (hden : P (s.data Scalar.reserve + s.data Scalar.freeUtility))
    (hden0 : s.data Scalar.reserve + s.data Scalar.freeUtility ≠ 0)
    (hquot : P ((s.data Scalar.one - s.data Scalar.saturatedPay) /
      (s.data Scalar.reserve + s.data Scalar.freeUtility))) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.sub Scalar.numerator Scalar.one Scalar.saturatedPay,
        .add Scalar.denominator Scalar.reserve Scalar.freeUtility,
        .div Scalar.result Scalar.numerator Scalar.denominator]) s 3 t ∧
      t.data Scalar.result = (s.data Scalar.one - s.data Scalar.saturatedPay) /
        (s.data Scalar.reserve + s.data Scalar.freeUtility) ∧
      (∀ a, a ≠ Scalar.numerator → a ≠ Scalar.denominator → a ≠ Scalar.result →
        t.data a = s.data a) ∧ t.index = s.index := by
  let num := s.data Scalar.one - s.data Scalar.saturatedPay
  let den := s.data Scalar.reserve + s.data Scalar.freeUtility
  let s1 := s.putData Scalar.numerator num
  let s2 := s1.putData Scalar.denominator den
  let t := s2.putData Scalar.result (num / den)
  have hs1 : s1.AllData P := hs.putData _ hnum
  have hs2 : s2.AllData P := hs1.putData _ hden
  have ht : t.AllData P := hs2.putData _ hquot
  have e1 := RAM.Block.Eval.op_sub s Scalar.numerator Scalar.one Scalar.saturatedPay hs hs1
  have q1 : s1.data Scalar.reserve + s1.data Scalar.freeUtility = den := by simp [s1, den]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.add Scalar.denominator Scalar.reserve Scalar.freeUtility)) s1 1 s2 := by
    have hs2' : (s1.putData Scalar.denominator
        (s1.data Scalar.reserve + s1.data Scalar.freeUtility)).AllData P := by
      rw [q1]
      exact hs2
    simpa only [q1] using RAM.Block.Eval.op_add s1 _ _ _ hs1 hs2' 
  have q2 : s2.data Scalar.numerator = num := by simp [s2, s1]
  have q3 : s2.data Scalar.denominator = den := RAM.Memory.putData_same ..
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.div Scalar.result Scalar.numerator Scalar.denominator)) s2 1 t := by
    have ht' : (s2.putData Scalar.result
        (s2.data Scalar.numerator / s2.data Scalar.denominator)).AllData P := by
      rw [q2, q3]
      exact ht
    simpa only [q2, q3] using RAM.Block.Eval.op_div s2 _ _ _ (q3.symm ▸ hden0) hs2 ht'
  exact ⟨t, e1.seq (e2.seq (e3.seq (.skip ht))), RAM.Memory.putData_same ..,
    fun _ h1 h2 h3 => by simp [t, s2, s1, h1, h2, h3], rfl⟩

/-- Scalar values written by the two-scan clipping block, expressed as
prefixes of the input row independently of its scratch registers. -/
def breakpointSaturated (s : RAM.Memory ℚ) (m i : ℕ) : Prop :=
  rowSelected s i ∧ 0 < rowUtility s i ∧ breakpointMass s (candidateRatio s i) m ≤ 1
instance (s : RAM.Memory ℚ) (m i : ℕ) : Decidable (breakpointSaturated s m i) :=
  inferInstanceAs (Decidable (rowSelected s i ∧ 0 < rowUtility s i ∧
    breakpointMass s (candidateRatio s i) m ≤ 1))

def satPrefix (s : RAM.Memory ℚ) (m j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, if breakpointSaturated s m i then rowPayment s i else 0

def freePrefix (s : RAM.Memory ℚ) (m j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, if rowSelected s i ∧ 0 < rowUtility s i ∧
    1 < breakpointMass s (candidateRatio s i) m then rowUtility s i else 0

private structure OuterFrame (s t : RAM.Memory ℚ) : Prop where
  staticData : ∀ a, a ≤ 40 ∨ 55 < a → t.data a = s.data a
  staticIndex : ∀ a, a < 43 ∨ 50 < a → t.index a = s.index a

private theorem OuterFrame.refl (s : RAM.Memory ℚ) : OuterFrame s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem OuterFrame.trans {s t w : RAM.Memory ℚ}
    (h₁ : OuterFrame s t) (h₂ : OuterFrame t w) : OuterFrame s w :=
  ⟨fun a ha => (h₂.staticData a ha).trans (h₁.staticData a ha),
    fun a ha => (h₂.staticIndex a ha).trans (h₁.staticIndex a ha)⟩

private theorem OuterFrame.rows {s t : RAM.Memory ℚ} (h : OuterFrame s t) : ClipRowsAgree s t :=
  ⟨h.staticData _ (Or.inl (by decide)), h.staticIndex _ (Or.inl (by decide)),
    h.staticIndex _ (Or.inl (by decide)), h.staticIndex _ (Or.inl (by decide)),
    fun a ha => h.staticData a (Or.inr ha)⟩

private theorem outerClassify_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m j : ℕ)
    (hs : s.AllData P) (hm : s.index Address.count = m)
    (hz : s.data Scalar.zero = 0) (ho : s.data Scalar.one = 1)
    (hu : 55 < s.index Address.utilityBase) (hp : 55 < s.index Address.payBase)
    (hsel : 55 < s.index Address.selectedBase)
    (huj : s.index Address.utilityOuter = s.index Address.utilityBase + j)
    (hpj : s.index Address.payOuter = s.index Address.payBase + j)
    (hsj : s.index Address.selectedOuter = s.index Address.selectedBase + j)
    (hArith : rowSelected s j → 0 < rowUtility s j →
      let r := candidateRatio s j
      P r ∧ P (s.data Scalar.reserve * r) ∧
      (∀ i < m, P (rowUtility s i * r) ∧
        P (breakpointMass s r i + min (rowPayment s i) (rowUtility s i * r))) ∧
      P (s.data Scalar.freeUtility + rowUtility s j) ∧
      P (s.data Scalar.saturatedPay + rowPayment s j)) :
    ∃ t k, k ≤ 16*m+17 ∧ RAM.Block.Eval (RAM.Memory.AllData P) outerClassify s k t ∧
      t.data Scalar.freeUtility = s.data Scalar.freeUtility +
        (if rowSelected s j ∧ 0 < rowUtility s j ∧ 1 < breakpointMass s (candidateRatio s j) m
          then rowUtility s j else 0) ∧
      t.data Scalar.saturatedPay = s.data Scalar.saturatedPay +
        (if breakpointSaturated s m j then rowPayment s j else 0) ∧
      OuterFrame s t ∧ t.index Address.outer = s.index Address.outer ∧
      t.index Address.utilityOuter = s.index Address.utilityOuter ∧
      t.index Address.payOuter = s.index Address.payOuter ∧
      t.index Address.selectedOuter = s.index Address.selectedOuter ∧
      t.data Scalar.zero = s.data Scalar.zero ∧ t.data Scalar.one = s.data Scalar.one := by
  let s1 := s.putData Scalar.selected (s.data (s.index Address.selectedOuter))
  let s2 := s1.putData Scalar.utility (s.data (s.index Address.utilityOuter))
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have hs2 : s2.AllData P := hs1.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_load s Scalar.selected Address.selectedOuter hs hs1
  have hutility : s1.data (s1.index Address.utilityOuter) = s.data (s.index Address.utilityOuter) := by
    have hn : s.index Address.utilityOuter ≠ Scalar.selected := by
      have hu0 : 55 < s.index 40 := hu
      rw [huj]
      change s.index 40 + j ≠ 43
      omega
    simp [s1, hn]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.load Scalar.utility Address.utilityOuter)) s1 1 s2 := by
    have hsafe : (s1.putData Scalar.utility (s1.data (s1.index Address.utilityOuter))).AllData P := by
      rw [hutility]
      exact hs2
    simpa only [hutility] using RAM.Block.Eval.op_load s1 _ _ hs1 hsafe
  have hframe1 : OuterFrame s s1 := by
    refine ⟨?_, fun _ _ => rfl⟩
    intro a ha
    change a ≤ 40 ∨ 55 < a at ha
    exact RAM.Memory.putData_ne _ (by change a ≠ 43; omega) _
  have hframe2 : OuterFrame s s2 := by
    refine hframe1.trans ⟨?_, fun _ _ => rfl⟩
    intro a ha
    exact RAM.Memory.putData_ne _ (by change a ≠ 44; omega) _
  have h1 : s1.data Scalar.selected = s.data (s.index Address.selectedBase+j) := by
    rw [RAM.Memory.putData_same, hsj]
  have h2 : s2.data Scalar.utility = rowUtility s j := by
    rw [RAM.Memory.putData_same, huj]
    rfl
  have hz1 : s1.data Scalar.zero = 0 := by simp [s1,hz]
  have hz2 : s2.data Scalar.zero = 0 := by simp [s2,s1,hz]
  have ho2 : s2.data Scalar.one = 1 := by simp [s2,s1,ho]
  have hfree2 : s2.data Scalar.freeUtility = s.data Scalar.freeUtility := by simp [s2, s1]
  have hsat2 : s2.data Scalar.saturatedPay = s.data Scalar.saturatedPay := by simp [s2, s1]
  by_cases hselj : rowSelected s j
  · have hselTrue : (RAM.Cond.scalarLT Scalar.zero Scalar.selected).test s1 = true := by
      simpa only [RAM.Cond.test, hz1, h1, decide_eq_true_eq, rowSelected] using hselj
    by_cases hujpos : 0 < rowUtility s j
    · have huTrue : (RAM.Cond.scalarLT Scalar.zero Scalar.utility).test s2 = true := by
        simp [RAM.Cond.test, hz2, h2, hujpos]
      have hp2 : s2.data (s2.index Address.payOuter) = rowPayment s j := by
        change s2.data (s.index Address.payOuter) = _
        rw [hframe2.staticData _ (Or.inr (by omega)), hpj]
        rfl
      let sx := (s2.putData Scalar.amount (s2.data (s2.index Address.payOuter))).putData Scalar.ratio
        (s2.data (s2.index Address.payOuter) / s2.data Scalar.utility)
      have hframex : OuterFrame s sx := by
        refine hframe2.trans ⟨?_, fun _ _ => rfl⟩
        intro a ha
        rw [RAM.Memory.putData_ne _ (by change a ≠ 46; omega),
          RAM.Memory.putData_ne _ (by change a ≠ 45; omega)]
      have hratx : sx.data Scalar.ratio = candidateRatio s j := by
        rw [RAM.Memory.putData_same, hp2, h2]
        rfl
      obtain ⟨hU, hP, hS, hM⟩ := hframex.rows.breakpoints hu hp hsel
      have hprefix (i : ℕ) : massPrefix sx i = breakpointMass s (candidateRatio s j) i := by
        rw [read_massPrefix, hratx, hM]
      have hterm (i : ℕ) : utilityTerm sx i = rowUtility s i * candidateRatio s j := by
        change rowUtility sx i * sx.data Scalar.ratio = _
        rw [hU, hratx]
      have hclip (i : ℕ) :
          clippedTerm sx i = min (rowPayment s i) (rowUtility s i * candidateRatio s j) := by
        change min (rowPayment sx i) (utilityTerm sx i) = _
        rw [hP, hterm]
      obtain ⟨hr, h0, hterms, hf, ha⟩ := hArith hselj hujpos
      have hm0 : P (massPrefix sx 0) := by
        rw [hprefix]
        simpa [breakpointMass] using h0
      obtain ⟨t, k, hk, he, hfree, hsat, hd, hi⟩ :=
        classify_correct P s2 m hs2 hm hz2 ho2 hu hp hsel (h2.symm ▸ hujpos)
          (by rw [hp2, h2]; exact hr) (by rw [hfree2,h2]; exact hf)
          (by rw [hsat2,hp2]; exact ha) hm0
          (fun i hi => by rw [hterm]; exact (hterms i hi).1)
          (fun i hi => by rw [hprefix,hclip]; exact (hterms i hi).2)
      change t.data Scalar.freeUtility = _ + (if 1 < massPrefix sx m then _ else _) at hfree
      change t.data Scalar.saturatedPay = _ + (if 1 < massPrefix sx m then _ else _) at hsat
      rw [hprefix, hfree2, h2] at hfree
      rw [hprefix, hsat2, hp2] at hsat
      refine ⟨t, k+6, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have eq : k + 6 = 1 + (1 + (1 + (1 + k + 1)) + 1) := by omega
        rw [eq]
        exact e1.seq (.branchTrue hselTrue (e2.seq (.branchTrue huTrue he)))
      · simpa only [true_and, hselj, hujpos] using hfree
      · by_cases h : 1 < breakpointMass s (candidateRatio s j) m
        · simpa [h, breakpointSaturated, hselj, hujpos, not_le.mpr h] using hsat
        · simpa [h, breakpointSaturated, hselj, hujpos, le_of_not_gt h] using hsat
      · apply hframe2.trans
        refine ⟨?_, ?_⟩
        · intro a ha
          exact hd a (by change a ≠ 45; omega) (by change a ≠ 46; omega)
            (by change a ≠ 47; omega) (by change a ≠ 49; omega)
            (by change a ≠ 50; omega) (by change a ≠ 48; omega)
            (by change a ≠ 52; omega) (by change a ≠ 51; omega)
        · intro a ha
          exact hi a (by change a ≠ 44; omega) (by change a ≠ 48; omega)
            (by change a ≠ 49; omega) (by change a ≠ 50; omega)
      · exact hi _ (by decide) (by decide) (by decide) (by decide)
      · exact hi _ (by decide) (by decide) (by decide) (by decide)
      · exact hi _ (by decide) (by decide) (by decide) (by decide)
      · exact hi _ (by decide) (by decide) (by decide) (by decide)
      · rw [hd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        simp [s2,s1]
      · rw [hd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)]
        simp [s2,s1]
    · have huFalse : (RAM.Cond.scalarLT Scalar.zero Scalar.utility).test s2 = false := by
        simp [RAM.Cond.test, hz2, h2, hujpos]
      refine ⟨s2, 5, by omega, e1.seq (.branchTrue hselTrue (e2.seq (.branchFalse huFalse (.skip hs2)))),
        ?_, ?_, hframe2, rfl, rfl, rfl, rfl, by simp [s2,s1], by simp [s2,s1]⟩
      · simpa [hujpos] using hfree2
      · simpa [breakpointSaturated, hujpos] using hsat2
  · have hselFalse : (RAM.Cond.scalarLT Scalar.zero Scalar.selected).test s1 = false := by
      simp [RAM.Cond.test, hz1, h1, show ¬ 0 < s.data (s.index Address.selectedBase+j) from hselj]
    refine ⟨s1, 2, by omega, e1.seq (.branchFalse hselFalse (.skip hs1)),
      ?_, ?_, hframe1, rfl, rfl, rfl, rfl, by simp [s1], by simp [s1]⟩
    · simp [hselj, s1]
    · simp [breakpointSaturated, hselj, s1]

private structure OuterAt (s : RAM.Memory ℚ) (m j : ℕ) (t : RAM.Memory ℚ) : Prop where
  frame : OuterFrame s t
  cursor : t.index Address.outer = j
  utilityPointer : t.index Address.utilityOuter = s.index Address.utilityBase + j
  payPointer : t.index Address.payOuter = s.index Address.payBase + j
  selectedPointer : t.index Address.selectedOuter = s.index Address.selectedBase + j
  free : t.data Scalar.freeUtility = freePrefix s m j
  sat : t.data Scalar.saturatedPay = satPrefix s m j

private theorem advanceOuter_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (hs : s.AllData P) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P)
      (nextColumn Address.utilityOuter Address.payOuter Address.selectedOuter) s 3 t ∧
      t.data = s.data ∧ OuterFrame s t ∧
      t.index Address.outer = s.index Address.outer ∧
      t.index Address.utilityOuter = s.index Address.utilityOuter + 1 ∧
      t.index Address.payOuter = s.index Address.payOuter + 1 ∧
      t.index Address.selectedOuter = s.index Address.selectedOuter + 1 := by
  let s1 := s.putIndex Address.utilityOuter (s.index Address.utilityOuter + 1)
  let s2 := s1.putIndex Address.payOuter (s.index Address.payOuter + 1)
  let t := s2.putIndex Address.selectedOuter (s.index Address.selectedOuter + 1)
  have hs1 : s1.AllData P := hs
  have hs2 : s2.AllData P := hs
  have ht : t.AllData P := hs
  have e1 := RAM.Block.Eval.op_incr s Address.utilityOuter Address.utilityOuter hs hs1
  have hP : s1.index Address.payOuter = s.index Address.payOuter := by simp [s1]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.incr Address.payOuter Address.payOuter)) s1 1 s2 := by
    have hs2' : (s1.putIndex Address.payOuter (s1.index Address.payOuter + 1)).AllData P := hs1
    simpa only [hP] using RAM.Block.Eval.op_incr s1 _ _ hs1 hs2'
  have hS : s2.index Address.selectedOuter = s.index Address.selectedOuter := by simp [s2, s1]
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.incr Address.selectedOuter Address.selectedOuter)) s2 1 t := by
    have ht' : (s2.putIndex Address.selectedOuter (s2.index Address.selectedOuter + 1)).AllData P := hs2
    simpa only [hS] using RAM.Block.Eval.op_incr s2 _ _ hs2 ht'
  refine ⟨t, e1.seq (e2.seq (e3.seq (.skip ht))), rfl, ⟨fun _ _ => rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [t, s2, s1, RAM.Memory.putIndex_ne _ (by change a ≠ 47; omega),
      RAM.Memory.putIndex_ne _ (by change a ≠ 46; omega),
      RAM.Memory.putIndex_ne _ (by change a ≠ 45; omega)]
  all_goals simp [t, s2, s1]

private theorem freePrefix_nonneg (s : RAM.Memory ℚ) (m j : ℕ) : 0 ≤ freePrefix s m j := by
  unfold freePrefix
  apply Finset.sum_nonneg
  intro i _
  split
  · rename_i h
    exact h.2.1.le
  · exact le_rfl

private theorem outerStep_from_prefix (P : ℚ → Prop) (s w : RAM.Memory ℚ) (m j : ℕ)
    (hw : w.AllData P) (hAt : OuterAt s m j w) (hm : s.index Address.count = m)
    (hz : w.data Scalar.zero = 0) (ho : w.data Scalar.one = 1)
    (hu : 55 < s.index Address.utilityBase) (hp : 55 < s.index Address.payBase)
    (hsel : 55 < s.index Address.selectedBase)
    (hArith : rowSelected s j → 0 < rowUtility s j →
      let r := candidateRatio s j
      P r ∧ P (s.data Scalar.reserve * r) ∧
      (∀ i < m, P (rowUtility s i * r) ∧
        P (breakpointMass s r i + min (rowPayment s i) (rowUtility s i * r))) ∧
      P (freePrefix s m j + rowUtility s j) ∧ P (satPrefix s m j + rowPayment s j)) :
    ∃ t k, k ≤ 16*m+20 ∧ RAM.Block.Eval (RAM.Memory.AllData P) outerStep w k t ∧
      OuterAt s m (j+1) (t.putIndex Address.outer (t.index Address.outer + 1)) ∧
      t.data Scalar.zero = 0 ∧ t.data Scalar.one = 1 := by
  have hb := hAt.frame.rows
  obtain ⟨hU, hP, hS, hM⟩ := hb.breakpoints hu hp hsel
  have hr (i : ℕ) : candidateRatio w i = candidateRatio s i := by
    unfold candidateRatio
    rw [hP,hU]
  have hc : breakpointSaturated w m j ↔ breakpointSaturated s m j := by
    simp only [breakpointSaturated, hr, hU, hS, hM]
  have hArith' : rowSelected w j → 0 < rowUtility w j →
      let r := candidateRatio w j
      P r ∧ P (w.data Scalar.reserve * r) ∧
      (∀ i < m, P (rowUtility w i * r) ∧
        P (breakpointMass w r i + min (rowPayment w i) (rowUtility w i * r))) ∧
      P (w.data Scalar.freeUtility + rowUtility w j) ∧
      P (w.data Scalar.saturatedPay + rowPayment w j) := by
    simpa only [hS, hU, hP, hr, hM, hb.reserve, hAt.free, hAt.sat] using hArith
  obtain ⟨v,k,hk,ev,hf,ha,hframe,hcur,hvo,hpo,hso,hv0,hv1⟩ := outerClassify_correct P w m j hw
    ((hAt.frame.staticIndex _ (Or.inl (by decide))).trans hm)
    hz ho
    (hb.utilityBase.symm ▸ hu) (hb.payBase.symm ▸ hp) (hb.selectedBase.symm ▸ hsel)
    (by rw [hAt.utilityPointer,hb.utilityBase])
    (by rw [hAt.payPointer,hb.payBase])
    (by rw [hAt.selectedPointer,hb.selectedBase]) hArith'
  obtain ⟨t, et, hd, hF, hcur', hu', hp', hs'⟩ := advanceOuter_correct P v ev.safe_end
  refine ⟨t,k+3,by omega,.seq ev et,?_,by rw [hd,hv0,hz],by rw [hd,hv1,ho]⟩
  let z := t.putIndex Address.outer (t.index Address.outer + 1)
  have hzframe : OuterFrame t z := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro a ha
    exact RAM.Memory.putIndex_ne _ (by change a ≠ 43; omega) _
  refine ⟨hAt.frame.trans (hframe.trans (hF.trans hzframe)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RAM.Memory.putIndex_same, hcur', hcur, hAt.cursor]
  · rw [RAM.Memory.putIndex_ne _ (by decide : Address.utilityOuter ≠ Address.outer),
      hu',hvo,hAt.utilityPointer,Nat.add_assoc]
  · rw [RAM.Memory.putIndex_ne _ (by decide : Address.payOuter ≠ Address.outer),
      hp',hpo,hAt.payPointer,Nat.add_assoc]
  · rw [RAM.Memory.putIndex_ne _ (by decide : Address.selectedOuter ≠ Address.outer),
      hs',hso,hAt.selectedPointer,Nat.add_assoc]
  · change t.data Scalar.freeUtility = _
    simp only [hd,hf,hAt.free,hr,hS,hU,hM,freePrefix, Finset.sum_range_succ]
  · change t.data Scalar.saturatedPay = _
    simp only [hd,ha,hAt.sat,hc,hP,satPrefix,Finset.sum_range_succ]

private theorem clipInitialize_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ)
    (hs : s.AllData P) (h0 : P 0) (h1 : P 1) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P)
      (.seq (.straight [.const Scalar.zero 0, .const Scalar.one 1,
          .const Scalar.saturatedPay 0, .const Scalar.freeUtility 0])
        (scanPointers Address.utilityOuter Address.payOuter Address.selectedOuter
          Address.utilityBase Address.payBase Address.selectedBase)) s 7 t ∧
      t.data Scalar.zero = 0 ∧ t.data Scalar.one = 1 ∧
      OuterAt s m 0 (t.putIndex Address.outer 0) := by
  let s0 := s.putData Scalar.zero 0
  let s1 := s0.putData Scalar.one 1
  let s2 := s1.putData Scalar.saturatedPay 0
  let s3 := s2.putData Scalar.freeUtility 0
  let s4 := s3.putIndex Address.utilityOuter (s.index Address.utilityBase)
  let s5 := s4.putIndex Address.payOuter (s.index Address.payBase)
  let t := s5.putIndex Address.selectedOuter (s.index Address.selectedBase)
  have hs0 : s0.AllData P := hs.putData _ h0
  have hs1 : s1.AllData P := hs0.putData _ h1
  have hs2 : s2.AllData P := hs1.putData _ h0
  have hs3 : s3.AllData P := hs2.putData _ h0
  have hs4 : s4.AllData P := hs3
  have hs5 : s5.AllData P := hs3
  have ht : t.AllData P := hs3
  have e0 := RAM.Block.Eval.op_const s Scalar.zero 0 hs hs0
  have e1 := RAM.Block.Eval.op_const s0 Scalar.one 1 hs0 hs1
  have e2 := RAM.Block.Eval.op_const s1 Scalar.saturatedPay 0 hs1 hs2
  have e3 := RAM.Block.Eval.op_const s2 Scalar.freeUtility 0 hs2 hs3
  have e4 := RAM.Block.Eval.op_addrCopy s3 Address.utilityOuter Address.utilityBase hs3 hs4
  have hP : s4.index Address.payBase = s.index Address.payBase := by simp [s4,s3,s2,s1,s0]
  have e5 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy Address.payOuter Address.payBase)) s4 1 s5 := by
    have hw : (s4.putIndex Address.payOuter (s4.index Address.payBase)).AllData P := hs4
    simpa only [hP] using RAM.Block.Eval.op_addrCopy s4 _ _ hs4 hw
  have hS : s5.index Address.selectedBase = s.index Address.selectedBase := by simp [s5,s4,s3,s2,s1,s0]
  have e6 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy Address.selectedOuter Address.selectedBase)) s5 1 t := by
    have hw : (s5.putIndex Address.selectedOuter (s5.index Address.selectedBase)).AllData P := hs5
    simpa only [hS] using RAM.Block.Eval.op_addrCopy s5 _ _ hs5 hw
  let w := t.putIndex Address.outer 0
  refine ⟨t, .seq (.seq e0 (.seq e1 (.seq e2 (.seq e3 (.skip hs3)))))
    (.seq e4 (.seq e5 (.seq e6 (.skip ht)))), ?_, ?_, ?_⟩
  · simp [t,s5,s4,s3,s2,s1,s0]
  · simp [t,s5,s4,s3,s2,s1,s0]
  have hf : OuterFrame s w := by
    constructor
    · intro a h
      simp only [w,t,s5,s4,s3,s2,s1,s0,RAM.Memory.putIndex_data,
        RAM.Memory.putData_ne _ (by change a ≠ 52; omega),
        RAM.Memory.putData_ne _ (by change a ≠ 51; omega),
        RAM.Memory.putData_ne _ (by change a ≠ 42; omega),
        RAM.Memory.putData_ne _ (by change a ≠ 41; omega)]
    · intro a h
      simp only [w,t,s5,s4,s3,s2,s1,s0,RAM.Memory.putData_index,
        RAM.Memory.putIndex_ne _ (by change a ≠ 43; omega),
        RAM.Memory.putIndex_ne _ (by change a ≠ 47; omega),
        RAM.Memory.putIndex_ne _ (by change a ≠ 46; omega),
        RAM.Memory.putIndex_ne _ (by change a ≠ 45; omega)]
  refine ⟨hf,RAM.Memory.putIndex_same ..,?_,?_,?_,?_,?_⟩ <;>
    simp [w,t,s5,s4,s3,s2,s1,s0,satPrefix,freePrefix]

/-- Safety conditions for the arithmetic writes of the exact row solver.
They refer only to row data and sums over its immutable snapshot. -/
structure ClipArithmetic (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ) : Prop where
  zero : P 0
  one : P 1
  inner : ∀ j < m, rowSelected s j → 0 < rowUtility s j →
    let r := candidateRatio s j
    P r ∧ P (s.data Scalar.reserve * r) ∧
    (∀ i < m, P (rowUtility s i * r) ∧
      P (breakpointMass s r i + min (rowPayment s i) (rowUtility s i * r))) ∧
    P (freePrefix s m j + rowUtility s j) ∧ P (satPrefix s m j + rowPayment s j)
  numerator : P (1 - satPrefix s m m)
  denominator : P (s.data Scalar.reserve + freePrefix s m m)
  result : P ((1 - satPrefix s m m) / (s.data Scalar.reserve + freePrefix s m m))

/-- The two-scan block solves one clipping row within its quadratic instruction
budget, retaining all scalars above the scratch range and all unrelated indices. -/
theorem clipBlock_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ)
    (hs : s.AllData P) (hm : s.index Address.count = m)
    (hu : 55 < s.index Address.utilityBase) (hp : 55 < s.index Address.payBase)
    (hsel : 55 < s.index Address.selectedBase)
    (hreserve : 0 < s.data Scalar.reserve) (hA : ClipArithmetic P s m) :
    ∃ t k, k ≤ m*(16*m+23)+12 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) clipBlock s k t ∧
      t.data Scalar.result = (1 - satPrefix s m m) / (s.data Scalar.reserve + freePrefix s m m) ∧
      (∀ a, 55 < a → t.data a = s.data a) ∧
      (∀ a, a < 43 ∨ 50 < a → t.index a = s.index a) := by
  obtain ⟨z, ez, hz, hz1, hZ⟩ := clipInitialize_correct P s m hs hA.zero hA.one
  let I (j : ℕ) (t : RAM.Memory ℚ) : Prop :=
    t.AllData P ∧ OuterAt s m j t ∧ t.data Scalar.zero = 0 ∧ t.data Scalar.one = 1
  obtain ⟨w, k, hk, ew, ⟨_, hW, _, hW1⟩⟩ := RAM.Block.Eval.forRange_invariant
    (body := outerStep) Address.outer Address.count m (16*m+20) I z ez.safe_end
    ⟨ez.safe_end, hZ, hz, hz1⟩
    (fun j t ⟨ht, hAt, _, _⟩ => ⟨ht, hAt.cursor,
      (hAt.frame.staticIndex _ (Or.inl (by decide))).trans hm⟩)
    (by
      intro j hj t ⟨ht,hAt,ht0,ht1⟩
      obtain ⟨v,l,hl,ev,hv,hv0,hv1⟩ := outerStep_from_prefix P s t m j ht hAt hm ht0 ht1
        hu hp hsel (hA.inner j hj)
      exact ⟨v,l,hl,ev,ev.safe_end,hv,hv0,hv1⟩)
  have hres := hW.frame.rows.reserve
  have hden : 0 < s.data Scalar.reserve + freePrefix s m m :=
    add_pos_of_pos_of_nonneg hreserve (freePrefix_nonneg s m m)
  obtain ⟨v,ev,hr,hframe,hi⟩ := solveBlock_correct P w ew.safe_end
    (by rw [hW1,hW.sat]; exact hA.numerator)
    (by rw [hres,hW.free]; exact hA.denominator)
    (by rw [hres,hW.free]; exact hden.ne')
    (by rw [hW1,hW.sat,hres,hW.free]; exact hA.result)
  change k ≤ m*(16*m+23)+2 at hk
  refine ⟨v, 7+(k+3), by omega, ?_, ?_, ?_, ?_⟩
  · rw [show clipBlock =
      .seq (.seq (.straight [.const Scalar.zero 0, .const Scalar.one 1,
          .const Scalar.saturatedPay 0, .const Scalar.freeUtility 0])
        (scanPointers Address.utilityOuter Address.payOuter Address.selectedOuter
          Address.utilityBase Address.payBase Address.selectedBase))
      (.seq (.forRange Address.outer Address.count outerStep)
        (.straight [.sub Scalar.numerator Scalar.one Scalar.saturatedPay,
          .add Scalar.denominator Scalar.reserve Scalar.freeUtility,
          .div Scalar.result Scalar.numerator Scalar.denominator])) from rfl]
    exact ez.seq (ew.seq ev)
  · rw [hr,hW1,hW.sat,hres,hW.free]
  · intro a ha
    exact (hframe a (by change a ≠ 53; omega) (by change a ≠ 54; omega)
      (by change a ≠ 55; omega)).trans (hW.frame.staticData _ (Or.inr ha))
  · intro a ha
    rw [hi,hW.frame.staticIndex _ ha]

/-- The row layout accepts exactly the utility/payment functions and committee
used by the rational clipping algorithm. -/
structure EncodedRow (s : RAM.Memory ℚ) {m : ℕ} (W : Finset (Fin m))
    (u p : Fin m → ℚ) : Prop where
  utility : ∀ c : Fin m, rowUtility s c.val = u c
  payment : ∀ c : Fin m, rowPayment s c.val = p c
  selected : ∀ c : Fin m, rowSelected s c.val ↔ c ∈ W

theorem EncodedRow.mass {m : ℕ} {s : RAM.Memory ℚ} {W : Finset (Fin m)}
    {u p : Fin m → ℚ} (h : EncodedRow s W u p) (v : ℚ) :
    breakpointMass s v m = rationalClipMass W u p (s.data Scalar.reserve) v := by
  unfold breakpointMass rationalClipMass
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← Finset.sum_filter]
  congr 1
  ext c
  simp [h.selected]
  all_goals first | rfl | simp [h.payment,h.utility]

theorem EncodedRow.rate {m : ℕ} {s : RAM.Memory ℚ} {W : Finset (Fin m)}
    {u p : Fin m → ℚ} (h : EncodedRow s W u p) (hu : ∀ c, 0 ≤ u c) :
    (1 - satPrefix s m m) / (s.data Scalar.reserve + freePrefix s m m) =
      rationalClipScanRate W u p (s.data Scalar.reserve) := by
  let A := W.filter fun c => 0 < u c ∧
    rationalClipMass W u p (s.data Scalar.reserve) (p c / u c) ≤ 1
  have hr (c : Fin m) : candidateRatio s c.val = p c / u c := by
    simp only [candidateRatio, h.payment, h.utility]
  have hs (c : Fin m) : breakpointSaturated s m c.val ↔ c ∈ A := by
    simp only [breakpointSaturated,h.selected,h.utility,h.mass,hr,A,Finset.mem_filter]
  have hsat : satPrefix s m m = ∑ c ∈ A, p c := by
    unfold satPrefix
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hs,h.payment]
    rw [← Finset.sum_filter]
    congr 1
    ext c
    simp
  have hfree : freePrefix s m m = ∑ c ∈ W \ A, u c := by
    unfold freePrefix
    have hw : Finset.univ.filter (fun c : Fin m => c ∈ W \ A) = W \ A := by
      ext c
      simp
    rw [← Fin.sum_univ_eq_sum_range, ← hw, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    simp only [h.selected,h.utility,h.mass,hr,Finset.mem_univ,Finset.mem_sdiff]
    by_cases hpos : 0 < u c
    · by_cases hc : c ∈ W <;> simp [A,hc,hpos,not_le]
    · simp [le_antisymm (le_of_not_gt hpos) (hu c)]
  rw [hsat,hfree]
  rfl

private theorem sum_prefix_fin (m j : ℕ) (hj : j ≤ m) (f : ℕ → ℚ) :
    (∑ k ∈ Finset.range j, f k) =
      ∑ c ∈ (Finset.univ : Finset (Fin m)).filter (fun c => c.val < j), f c.val := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k => if k<j then f k else 0) m,
    ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_range,Finset.mem_filter]
  omega

private theorem EncodedRow.mass_prefix {m j : ℕ} {s : RAM.Memory ℚ} {W : Finset (Fin m)}
    {u p : Fin m → ℚ} (h : EncodedRow s W u p) (v : ℚ) (hj : j ≤ m) :
    breakpointMass s v j =
      rationalClipMass (W.filter (fun c => c.val < j)) u p (s.data Scalar.reserve) v := by
  unfold breakpointMass rationalClipMass
  congr 1
  rw [sum_prefix_fin m j hj, ← Finset.sum_filter]
  simp only [h.selected,h.payment,h.utility]
  congr 1
  ext c
  simp [and_comm]

private theorem EncodedRow.saturated_prefix {m j : ℕ} {s : RAM.Memory ℚ} {W : Finset (Fin m)}
    {u p : Fin m → ℚ} (h : EncodedRow s W u p) (hj : j ≤ m) :
    let A := W.filter fun c => 0 < u c ∧
      rationalClipMass W u p (s.data Scalar.reserve) (p c/u c) ≤ 1
    satPrefix s m j = ∑ c ∈ A.filter (fun c => c.val < j), p c := by
  unfold satPrefix
  rw [sum_prefix_fin m j hj, ← Finset.sum_filter]
  simp only [breakpointSaturated,candidateRatio,h.selected,h.utility,h.payment,h.mass]
  congr 1
  ext c
  simp [and_comm, and_left_comm]

private theorem EncodedRow.free_prefix {m j : ℕ} {s : RAM.Memory ℚ} {W : Finset (Fin m)}
    {u p : Fin m → ℚ} (h : EncodedRow s W u p) (hj : j ≤ m) :
    let F := W.filter fun c => 0 < u c ∧
      1 < rationalClipMass W u p (s.data Scalar.reserve) (p c/u c)
    freePrefix s m j = ∑ c ∈ F.filter (fun c => c.val < j), u c := by
  unfold freePrefix
  rw [sum_prefix_fin m j hj, ← Finset.sum_filter]
  simp only [candidateRatio,h.selected,h.utility,h.payment,h.mass]
  congr 1
  ext c
  simp [and_comm, and_left_comm]

/-- The machine safety premises follow by bounding only the rational row's
breakpoints, subset sums and final clipped rate. -/
theorem ClipArithmetic.of_model {m : ℕ} (P : ℚ → Prop) {s : RAM.Memory ℚ}
    {W : Finset (Fin m)} {u p : Fin m → ℚ} (h : EncodedRow s W u p)
    (hu : ∀ c, 0 ≤ u c) (h0 : P 0) (h1 : P 1)
    (hRat : ∀ c : Fin m, c ∈ W → 0 < u c → P (p c/u c))
    (hProduct : ∀ c e : Fin m, c ∈ W → 0 < u c → P (u e * (p c/u c)))
    (hMass : ∀ c : Fin m, c ∈ W → 0 < u c → ∀ T : Finset (Fin m),
      P (rationalClipMass T u p (s.data Scalar.reserve) (p c/u c)))
    (hPaid : ∀ T : Finset (Fin m), P (∑ c ∈ T, p c) ∧ P (1 - ∑ c ∈ T, p c))
    (hFree : ∀ T : Finset (Fin m), P (∑ c ∈ T, u c) ∧
      P (s.data Scalar.reserve + ∑ c ∈ T, u c))
    (hRate : P (rationalClipScanRate W u p (s.data Scalar.reserve))) :
    ClipArithmetic P s m := by
  let A := W.filter fun c => 0 < u c ∧
    rationalClipMass W u p (s.data Scalar.reserve) (p c/u c) ≤ 1
  let F := W.filter fun c => 0 < u c ∧
    1 < rationalClipMass W u p (s.data Scalar.reserve) (p c/u c)
  refine ⟨h0,h1,?_,?_,?_,?_⟩
  · intro j hj hs huj
    let c : Fin m := ⟨j,hj⟩
    have hcw : c ∈ W := (h.selected c).mp hs
    have hcu : 0 < u c := (h.utility c) ▸ huj
    have hr : candidateRatio s j = p c/u c := by
      change rowPayment s c.val / rowUtility s c.val = _
      rw [h.payment,h.utility]
    dsimp only
    rw [hr]
    refine ⟨hRat c hcw hcu, ?_, ?_, ?_, ?_⟩
    · simpa only [rationalClipMass,Finset.sum_empty,add_zero] using hMass c hcw hcu ∅
    · intro i hi
      let e : Fin m := ⟨i,hi⟩
      have hu' : rowUtility s i = u e := h.utility e
      have hp' : rowPayment s i = p e := h.payment e
      rw [hu',hp',h.mass_prefix _ hi.le]
      refine ⟨hProduct c e hcw hcu, ?_⟩
      let T := W.filter (fun c => c.val < i)
      have hne : e ∉ T := by simp [e,T]
      have hEq : rationalClipMass T u p (s.data Scalar.reserve) (p c/u c) +
          min (p e) (u e * (p c/u c)) =
            rationalClipMass (insert e T) u p (s.data Scalar.reserve) (p c/u c) := by
        unfold rationalClipMass
        rw [Finset.sum_insert hne]
        ring
      rw [hEq]
      exact hMass c hcw hcu (insert e T)
    · rw [h.free_prefix hj.le, show rowUtility s j = u c from h.utility c]
      let T := F.filter fun x => x.val < j
      have hc : c ∉ T := by simp [c,T]
      have hEq : (∑ e ∈ T, u e) + u c = ∑ e ∈ insert c T, u e := by
        rw [Finset.sum_insert hc,add_comm]
      rw [hEq]
      exact (hFree (insert c T)).1
    · rw [h.saturated_prefix hj.le, show rowPayment s j = p c from h.payment c]
      let T := A.filter fun x => x.val < j
      have hc : c ∉ T := by simp [c,T]
      have hEq : (∑ e ∈ T, p e) + p c = ∑ e ∈ insert c T, p e := by
        rw [Finset.sum_insert hc,add_comm]
      rw [hEq]
      exact (hPaid (insert c T)).1
  · rw [h.saturated_prefix (le_refl m)]
    exact (hPaid _).2
  · rw [h.free_prefix (le_refl m)]
    exact (hFree _).2
  · rwa [h.rate hu]

end AdditamentPB.ClipRAM

namespace AdditamentPB.SearchRAM
open OAI.Optimization.LinearProgramming

namespace Address

abbrev voters : ℕ := 0
abbrev candidates : ℕ := 1
abbrev inputEnd : ℕ := 64
abbrev inputRow : ℕ := 65
abbrev seekIndex : ℕ := 66
abbrev stageBase : ℕ := 67
abbrev stageSource : ℕ := 68
abbrev stageDestination : ℕ := 69
abbrev stageLength : ℕ := 70
abbrev stageCounter : ℕ := 71
abbrev outputBase : ℕ := 72
abbrev outputLength : ℕ := 73
abbrev outputPointer : ℕ := 74
abbrev outputCounter : ℕ := 75

end Address

/-- Compute the input length by advancing an address across the candidate row
and all utility rows. Scalar input remains intact. -/
def inputLengthBlock : RAM.Block :=
  .seq (.op (.addrConst Address.inputEnd 1))
    (.seq
      (RAM.seekBlock Address.inputEnd Address.inputEnd Address.seekIndex Address.candidates)
      (.forRange Address.inputRow Address.voters
        (RAM.seekBlock Address.inputEnd Address.inputEnd Address.seekIndex Address.candidates)))

/-- Copy the input to a disjoint area before the main algorithm uses direct
scalar registers as scratch. Save register zero before the copy uses it. -/
def stageInputBlock : RAM.Block :=
  .seq inputLengthBlock
    (.seq (.seq (.op (.store Address.inputEnd 0)) (.op (.addrCopy Address.stageBase Address.inputEnd)))
      (.seq (.straight (List.replicate 128 (.incr Address.stageBase Address.stageBase)))
        (.seq (.straight [.addrConst Address.stageSource 1,
          .incr Address.stageDestination Address.stageBase,
          .decr Address.stageLength Address.inputEnd])
          (.seq (RAM.StrideCopy.block false Address.stageSource Address.stageDestination
            Address.stageCounter Address.stageLength 0 1 1)
            (.straight [.load 0 Address.inputEnd, .store Address.stageBase 0])))))

def returnAllBlock : RAM.Block :=
  .seq (.straight [.const 0 1, .addrConst Address.outputBase 1,
      .decr Address.outputLength Address.candidates])
    (RAM.fillBlock 0 Address.outputBase Address.outputPointer Address.outputCounter Address.outputLength)

/-- The fully affordable return writes one on exactly the m output positions. -/
theorem returnAllBlock_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ)
    (hs : s.AllData P) (h1 : P 1) (hm : s.index Address.candidates = m) (hm0 : 0 < m) :
    ∃ t k, k ≤ 5*m+1 ∧ RAM.Block.Eval (RAM.Memory.AllData P) returnAllBlock s k t ∧
      (∀ j < m, t.data j = 1) ∧ (∀ j, m ≤ j → t.data j = s.data j) := by
  let s1 := s.putData 0 1
  let s2 := s1.putIndex Address.outputBase 1
  let s3 := s2.putIndex Address.outputLength (m - 1)
  have hs1 : s1.AllData P := hs.putData _ h1
  have hs2 : s2.AllData P := hs1
  have hs3 : s3.AllData P := hs2
  have e1 := RAM.Block.Eval.op_const s 0 1 hs hs1
  have e2 := RAM.Block.Eval.op_addrConst s1 Address.outputBase 1 hs1 hs2
  have hsc : s2.index Address.candidates = m := by simp [s2, s1, hm]
  have hs3' : (s2.putIndex Address.outputLength (s2.index Address.candidates - 1)).AllData P := by
    rw [hsc]
    exact hs3
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.decr Address.outputLength Address.candidates)) s2 1 s3 := by
    simpa only [hsc] using RAM.Block.Eval.op_decr s2 Address.outputLength Address.candidates hs2 hs3'
  have hb : s3.index Address.outputBase = 1 := by simp [s3, s2]
  obtain ⟨t, e4, ht, hframe, _, _, _⟩ := RAM.fillBlock_correct P s3
    0 Address.outputBase Address.outputPointer Address.outputCounter Address.outputLength (m-1)
    (by decide) (by decide) (by decide) (RAM.Memory.putIndex_same ..) (by rw [hb]; decide) hs3
  have hv : s3.data 0 = 1 := by simp [s3, s2, s1]
  refine ⟨t, 3 + (5 * (m-1) + 3), by omega, .seq (.seq e1 (.seq e2 (.seq e3 (.skip hs3)))) e4, ?_, ?_⟩
  · intro j hj
    by_cases hj0 : j=0
    · subst j
      rw [hframe _ (Or.inl (by rw [hb]; decide))]
      exact hv
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hkm : k < m-1 := by omega
      have hh := ht k hkm
      rw [hb, Nat.add_comm] at hh
      simpa only [hk] using hh.trans hv
  · intro j hj
    have h := hframe j (Or.inr (by rw [hb]; omega))
    change t.data j = s1.data j at h
    exact h.trans (RAM.Memory.putData_ne _ (by omega : j ≠ 0) _)

/-- Computing the input end address uses counted, bounded pointer scans. -/
theorem inputLengthBlock_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (n m : ℕ)
    (hs : s.AllData P) (hn : s.index Address.voters = n) (hm : s.index Address.candidates = m) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) inputLengthBlock s ((n+1)*(4*m+6)) t ∧
      t.index Address.inputEnd = 1 + m + n*m ∧ t.data = s.data ∧
      ∀ a, a ≠ Address.inputEnd → a ≠ Address.inputRow → a ≠ Address.seekIndex →
        t.index a = s.index a := by
  let s1 := s.putIndex Address.inputEnd 1
  have hs1 : s1.AllData P := hs
  have e1 := RAM.Block.Eval.op_addrConst s Address.inputEnd 1 hs hs1
  have hm1 : s1.index Address.candidates = m := by simp [s1, hm]
  obtain ⟨s2, e2, hdata2, _, hptr2, hframe2⟩ := RAM.seekBlock_correct P s1
    Address.inputEnd Address.inputEnd Address.seekIndex Address.candidates m
    (by decide) (by decide) (by decide) hm1 hs1
  have hptr : s2.index Address.inputEnd = 1 + m := by
    simpa only [s1, RAM.Memory.putIndex_same] using hptr2
  have hdata : s2.data = s.data := hdata2
  have hframe (a : ℕ) (hI : a ≠ Address.inputEnd) (hS : a ≠ Address.seekIndex) :
      s2.index a = s.index a := (hframe2 _ hS hI).trans (RAM.Memory.putIndex_ne _ hI _)
  let I (j : ℕ) (t : RAM.Memory ℚ) : Prop :=
    t.data = s.data ∧ t.index Address.inputRow = j ∧
      t.index Address.inputEnd = 1+m+j*m ∧
      ∀ a, a ≠ Address.inputEnd → a ≠ Address.inputRow → a ≠ Address.seekIndex →
        t.index a = s.index a
  have hs2 := e2.safe_end
  have hstart : I 0 (s2.putIndex Address.inputRow 0) := by
    refine ⟨hdata, RAM.Memory.putIndex_same .., ?_, ?_⟩
    · simp only [RAM.Memory.putIndex_ne _ (by decide : Address.inputEnd ≠ Address.inputRow),
        hptr, Nat.zero_mul, add_zero]
    · intro a hI hR hS
      rw [RAM.Memory.putIndex_ne _ hR, hframe a hI hS]
  obtain ⟨t, et, hT⟩ := RAM.Block.Eval.forRange_invariant_exact (safe := RAM.Memory.AllData P)
    (body := RAM.seekBlock Address.inputEnd Address.inputEnd Address.seekIndex Address.candidates)
    Address.inputRow Address.voters n (4*m+3) I s2 hs2 hstart
    (fun j u ⟨hu, hi, _, hf⟩ =>
      ⟨by
        change u.AllData P
        intro k
        rw [hu]
        exact hs k, hi,
        (hf _ (by decide) (by decide) (by decide)).trans hn⟩)
    (by
      intro j hj u ⟨hDu, hIu, hEu, hFu⟩
      have hMu := (hFu Address.candidates (by decide) (by decide) (by decide)).trans hm
      have hSu : u.AllData P := fun k => by rw [hDu]; exact hs k
      obtain ⟨v, ev, hDv, _, hEv, hFv⟩ := RAM.seekBlock_correct P u
        Address.inputEnd Address.inputEnd Address.seekIndex Address.candidates m
        (by decide) (by decide) (by decide) hMu hSu
      refine ⟨v, ev, hDv.trans hDu, ?_, ?_, ?_⟩
      · rw [RAM.Memory.putIndex_same, hFv _ (by decide) (by decide), hIu]
      · rw [RAM.Memory.putIndex_ne _ (by decide : Address.inputEnd ≠ Address.inputRow),
          hEv, hEu, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      · intro a hI hR hS
        exact (RAM.Memory.putIndex_ne _ hR _).trans ((hFv a hS hI).trans (hFu a hI hR hS)))
  obtain ⟨hDt, _, hEt, hFt⟩ := hT
  refine ⟨t, ?_, hEt, hDt, hFt⟩
  have ev : RAM.Block.Eval (RAM.Memory.AllData P) inputLengthBlock s
      (1 + (4*m + 3 + (n*(4*m+3+3)+2))) t := e1.seq (e2.seq et)
  have heq : 1 + (4*m + 3 + (n*(4*m+3+3)+2)) = (n+1)*(4*m+6) := by ring
  simpa only [heq] using ev

theorem incrRepeated_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (a k : ℕ) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight (List.replicate k (.incr a a))) s k t ∧
      t.data = s.data ∧ t.index a = s.index a + k ∧
      ∀ j, j ≠ a → t.index j = s.index j := by
  induction k generalizing s with
  | zero =>
    exact ⟨s, RAM.Block.Eval.skip hs, rfl, by simp, fun _ _ => rfl⟩
  | succ k ih =>
    let s' := s.putIndex a (s.index a + 1)
    have hsafe : s'.AllData P := hs
    obtain ⟨t, hrun, hd, ha, hf⟩ := ih s' hsafe
    have ha0 : s'.index a = s.index a + 1 := RAM.Memory.putIndex_same .. 
    have heval : RAM.Block.Eval (RAM.Memory.AllData P)
        (.straight (List.replicate (k+1) (.incr a a))) s (1+k) t :=
      (RAM.Block.Eval.op_incr s a a hs hsafe).seq hrun
    refine ⟨t, by simpa only [Nat.add_comm] using heval, hd, ?_, ?_⟩
    · rw [ha, ha0]
      omega
    · intro j hj
      exact (hf j hj).trans (RAM.Memory.putIndex_ne _ hj _)

set_option maxHeartbeats 1000000 in
/-- The exact staging block keeps a disjoint byte-for-byte representation
of the election's scalar input. It also preserves the threshold result
stored 32 cells after the end of the original input. -/
theorem stageInputBlock_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (n m : ℕ)
    (hs : s.AllData P) (hn : s.index Address.voters = n) (hm : s.index Address.candidates = m) :
    let len := 1 + m + n*m
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) stageInputBlock s
        ((n+1)*(4*m+6)+137+7*(len-1)) t ∧
      t.index Address.inputEnd = len ∧ t.index Address.stageBase = len + 128 ∧
      t.index Address.stageDestination = len + 128 + len ∧
      t.index Address.voters = n ∧ t.index Address.candidates = m ∧
      (∀ j < len, t.data (len+128+j) = s.data j) ∧
      (∀ j < len, t.data j = s.data j) ∧
      t.data (len+32) = s.data (len+32) ∧
      t.index Address.stageLength = len-1 := by
  let len := 1 + m + n*m
  let base := len + 128
  obtain ⟨s0, e0, hlen, hd0, hf0⟩ := inputLengthBlock_correct P s n m hs hn hm
  let s1 := s0.putData len (s.data 0)
  let s2 := s1.putIndex Address.stageBase len
  have hs0 := e0.safe_end
  have hs1 : s1.AllData P := hs0.putData _ (hs 0)
  have hs2 : s2.AllData P := hs1
  have hstore : (s0.putData (s0.index Address.inputEnd) (s0.data 0)).AllData P := by
    rw [hlen, hd0]
    exact hs1
  have e1 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.store Address.inputEnd 0)) s0 1 s1 := by
    simpa only [hlen, hd0] using RAM.Block.Eval.op_store s0 Address.inputEnd 0 hs0 hstore
  have hcopy : (s1.putIndex Address.stageBase (s1.index Address.inputEnd)).AllData P := hs1
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.addrCopy Address.stageBase Address.inputEnd)) s1 1 s2 := by
    have he : s1.index Address.inputEnd = len := hlen
    simpa only [he] using RAM.Block.Eval.op_addrCopy s1 Address.stageBase Address.inputEnd hs1 hcopy
  obtain ⟨s3, e3, hd3, hbase3, hf3⟩ := incrRepeated_correct P s2 hs2 Address.stageBase 128
  have hSbase3 : s3.index Address.stageBase = base := by
    rw [hbase3, RAM.Memory.putIndex_same]
  have hSlen3 : s3.index Address.inputEnd = len := by
    rw [hf3 _ (by decide), RAM.Memory.putIndex_ne _ (by decide : Address.inputEnd ≠ Address.stageBase)]
    exact hlen
  let s4 := s3.putIndex Address.stageSource 1
  let s5 := s4.putIndex Address.stageDestination (base+1)
  let s6 := s5.putIndex Address.stageLength (len-1)
  have hs3 := e3.safe_end
  have hs4 : s4.AllData P := hs3
  have hs5 : s5.AllData P := hs4
  have hs6 : s6.AllData P := hs5
  have e4 := RAM.Block.Eval.op_addrConst s3 Address.stageSource 1 hs3 hs4
  have hs4base : s4.index Address.stageBase = base := by
    rw [RAM.Memory.putIndex_ne _ (by decide : Address.stageBase ≠ Address.stageSource), hSbase3]
  have e5 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.incr Address.stageDestination Address.stageBase)) s4 1 s5 := by
    have hm : (s4.putIndex Address.stageDestination (s4.index Address.stageBase+1)).AllData P := hs4
    simpa only [hs4base] using RAM.Block.Eval.op_incr s4 _ _ hs4 hm
  have hs5len : s5.index Address.inputEnd = len := by simp [s5, s4, hSlen3]
  have e6 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.decr Address.stageLength Address.inputEnd)) s5 1 s6 := by
    have hm : (s5.putIndex Address.stageLength (s5.index Address.inputEnd-1)).AllData P := hs5
    simpa only [hs5len] using RAM.Block.Eval.op_decr s5 _ _ hs5 hm
  have hsrc : s6.index Address.stageSource = 1 := by simp [s6, s5, s4]
  have hdst : s6.index Address.stageDestination = base+1 := by simp [s6, s5]
  have hlen6 : s6.index Address.inputEnd = len := by simp [s6, hs5len]
  have hbase6 : s6.index Address.stageBase = base := by simp [s6, s5, hs4base]
  have hd6 : s6.data = s1.data := hd3
  have hs6data (j : ℕ) (hj : j ≠ len) : s6.data j = s.data j := by
    rw [hd6, RAM.Memory.putData_ne _ hj, hd0]
  have hs6budget : s6.data len = s.data 0 := by
    rw [hd6, RAM.Memory.putData_same]
  obtain ⟨s7, e7, hcopied, hf7, _, hdst7, _, hi7⟩ :=
    RAM.StrideCopy.block_correct P s6 false Address.stageSource Address.stageDestination
      Address.stageCounter Address.stageLength 0 1 1 (len - 1) hs6 (RAM.Memory.putIndex_same ..)
      (by decide) (by decide) (by simp)
      (by intro j hj; simp [RAM.StrideCopy.address, RAM.StrideCopy.move, hsrc])
      (by intro j hj; simp [RAM.StrideCopy.address, RAM.StrideCopy.move, hdst])
      (by
        intro a j haj hj
        simp only [RAM.StrideCopy.address, RAM.StrideCopy.move, Bool.false_eq_true, ite_false, hdst, hsrc, Nat.one_mul]
        omega)
  have hlen7 : s7.index Address.inputEnd = len :=
    (hi7 _ (by decide) (by decide) (by decide)).trans hlen6
  have hbase7 : s7.index Address.stageBase = base :=
    (hi7 _ (by decide) (by decide) (by decide)).trans hbase6
  have hdst7' : s7.index Address.stageDestination = base + len := by
    simp only [RAM.StrideCopy.address, RAM.StrideCopy.move, Bool.false_eq_true, ite_false, hdst, Nat.one_mul] at hdst7
    have hp : 1 ≤ len := by dsimp [len]; omega
    omega
  have hbudget7 : s7.data len = s.data 0 := by
    rw [hf7 len (by dsimp [len]; omega) (fun j _ => by
      simp only [RAM.StrideCopy.address, RAM.StrideCopy.move, Bool.false_eq_true, ite_false, hdst, Nat.one_mul]
      dsimp [base]; omega), hs6budget]
  let s8 := s7.putData 0 (s.data 0)
  let t := s8.putData base (s.data 0)
  have hs7 := e7.safe_end
  have hs8 : s8.AllData P := hs7.putData _ (hs 0)
  have hload : (s7.putData 0 (s7.data (s7.index Address.inputEnd))).AllData P := by
    rw [hlen7, hbudget7]
    exact hs8
  have e8 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.load 0 Address.inputEnd)) s7 1 s8 := by
    simpa only [hlen7, hbudget7] using RAM.Block.Eval.op_load s7 0 Address.inputEnd hs7 hload
  have hs8base : s8.index Address.stageBase = base := hbase7
  have hs8budget : s8.data 0 = s.data 0 := RAM.Memory.putData_same ..
  have hsafe : (s8.putData (s8.index Address.stageBase) (s8.data 0)).AllData P := by
    rw [hs8base, hs8budget]
    exact hs8.putData _ (hs 0)
  have e9 : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.store Address.stageBase 0)) s8 1 t := by
    simpa only [hs8base, hs8budget] using RAM.Block.Eval.op_store s8 Address.stageBase 0 hs8 hsafe
  have hTdims (a : ℕ) (ha : a = Address.voters ∨ a = Address.candidates) :
      t.index a = s.index a := by
    have h₁ : a ≠ Address.stageSource := by rcases ha with rfl | rfl <;> decide
    have h₂ : a ≠ Address.stageDestination := by rcases ha with rfl | rfl <;> decide
    have h₃ : a ≠ Address.stageCounter := by rcases ha with rfl | rfl <;> decide
    change s7.index a = s.index a
    rw [hi7 a h₁ h₂ h₃]
    rcases ha with rfl | rfl <;>
      simp [s6, s5, s4, hf3, s2, s1, hf0]
  refine ⟨t, ?_, hlen7, hbase7, hdst7',
    (hTdims _ (Or.inl rfl)).trans hn, (hTdims _ (Or.inr rfl)).trans hm, ?_, ?_, ?_, ?_⟩
  · have ev : RAM.Block.Eval (RAM.Memory.AllData P) stageInputBlock s
        ((n+1)*(4*m+6) + ((1+1)+(128+((1+(1+(1+0)))+((len-1)*(1+1+5)+2+(1+(1+0))))))) t :=
      e0.seq ((e1.seq e2).seq (e3.seq
        ((e4.seq (e5.seq (e6.seq (RAM.Block.Eval.skip hs6)))).seq
          (e7.seq (e8.seq (e9.seq (RAM.Block.Eval.skip e9.safe_end)))))))
    have hcost :
        (n+1)*(4*m+6) + ((1+1)+(128+((1+(1+(1+0)))+((len-1)*(1+1+5)+2+(1+(1+0)))))) =
          (n+1)*(4*m+6)+137+7*(len-1) := by ring
    simpa only [hcost] using ev
  · intro j hj
    by_cases hj0 : j = 0
    · subst j
      simpa only [add_zero] using (RAM.Memory.putData_same s8 base (s.data 0))
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hk' : k < len - 1 := by omega
      have h := hcopied k hk'
      simp only [RAM.StrideCopy.address, RAM.StrideCopy.move, Bool.false_eq_true, ite_false, hsrc, hdst, Nat.one_mul] at h
      have h' : s7.data (base+j) = s6.data j := by
        rw [hk]
        simpa only [Nat.succ_eq_add_one, Nat.add_comm k 1, ← Nat.add_assoc] using h
      change t.data (base + j) = _
      rw [RAM.Memory.putData_ne _ (by omega : base+j ≠ base),
        RAM.Memory.putData_ne _ (by dsimp [base]; omega : base+j ≠ 0),
        h', hs6data j (by omega)]
  · intro j hj
    have hne : j ≠ base := by dsimp [base]; omega
    rw [show t.data j = s8.data j from RAM.Memory.putData_ne _ hne _]
    by_cases hj0 : j = 0
    · subst j
      exact hs8budget
    · rw [RAM.Memory.putData_ne _ hj0, hf7 j hj0 (fun k hk => by
        simp only [RAM.StrideCopy.address, RAM.StrideCopy.move, Bool.false_eq_true, ite_false, hdst, Nat.one_mul]
        dsimp [base]; omega)]
      exact hs6data j (by omega)
  · have h₁ : len+32 ≠ base := by dsimp [base]; omega
    have h₂ : len+32 ≠ 0 := by omega
    rw [show t.data (len+32) = s8.data (len+32) from RAM.Memory.putData_ne _ h₁ _,
      RAM.Memory.putData_ne _ h₂, hf7 (len+32) h₂ (fun k hk => by
        simp only [RAM.StrideCopy.address, RAM.StrideCopy.move, Bool.false_eq_true, ite_false, hdst, Nat.one_mul]
        dsimp [base]; omega)]
    exact hs6data (len+32) (by omega)
  · change s7.index Address.stageLength = len-1
    exact (hi7 _ (by decide) (by decide) (by decide)).trans (RAM.Memory.putIndex_same ..)

end AdditamentPB.SearchRAM

namespace AdditamentPB.SearchRAM

/-- Maximum literal stored directly in the address bank. All other address
instructions copy, load, store, decrement, or increment by exactly one. -/
def addressConstant : RAM.Instr → ℕ
  | .addrConst _ value => value
  | _ => 0

theorem instruction_index_growth (i : RAM.Instr) (s t : RAM.State ℚ) (B : ℕ)
    (hs : ∀ a, s.index a ≤ B) (hi : addressConstant i ≤ B)
    (h : RAM.execInstr i s = some t) (a : ℕ) : t.index a ≤ B+1 := by
  have hPut (d x : ℕ) (hx : x ≤ B+1) : (s.putIndex d x).index a ≤ B+1 := by
    by_cases ha : a=d
    · subst a
      simpa [RAM.State.putIndex] using hx
    · simpa [RAM.State.putIndex, Function.update_of_ne ha] using (hs a).trans (Nat.le_succ B)
  have hData (d : ℕ) (x : ℚ) : (s.putData d x).index a ≤ B+1 :=
    (hs a).trans (Nat.le_succ B)
  cases i with
  | «const» dst q => cases h; exact hData _ _
  | copy dst src => cases h; exact hData _ _
  | add dst l r => cases h; exact hData _ _
  | sub dst l r => cases h; exact hData _ _
  | mul dst l r => cases h; exact hData _ _
  | div dst l r =>
    simp only [RAM.execInstr] at h
    split at h
    · contradiction
    · cases h
      exact hData _ _
  | load dst src => cases h; exact hData _ _
  | store dst src => cases h; exact hData _ _
  | addrConst dst x => cases h; exact hPut _ _ (hi.trans (Nat.le_succ B))
  | addrCopy dst src => cases h; exact hPut _ _ ((hs _).trans (Nat.le_succ B))
  | incr dst src => cases h; exact hPut _ _ (Nat.succ_le_succ (hs _))
  | decr dst src => cases h; exact hPut _ _ ((Nat.sub_le _ _).trans ((hs _).trans (Nat.le_succ B)))
  | addrLoad dst src => cases h; exact hPut _ _ ((hs _).trans (Nat.le_succ B))
  | addrStore dst src => cases h; exact hPut _ _ ((hs _).trans (Nat.le_succ B))
  | branchLT l r next otherwise => cases h; exact (hs a).trans (Nat.le_succ B)
  | branchAddrLT l r next otherwise => cases h; exact (hs a).trans (Nat.le_succ B)
  | jump p => cases h; exact (hs a).trans (Nat.le_succ B)
  | halt tag => cases h; exact (hs a).trans (Nat.le_succ B)

/-- Any fixed RAM program has an address-size bound from its instruction
count, independent of its scalar calculations. -/
theorem trace_index_growth (p : RAM.Program) {s : RAM.State ℚ} {k : ℕ}
    {t : Fin (k+1) → RAM.State ℚ} (h : RAM.Trace p s k t) (B : ℕ)
    (hinit : ∀ a, s.index a ≤ B) (hconst : ∀ i ∈ p, addressConstant i ≤ B) :
    ∀ j, ∀ a, (t j).index a ≤ B+j.val := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro a
    rw [h.1]
    simpa using hinit a
  | @succ j ih =>
    intro a
    have hs := h.2 j
    unfold RAM.step at hs
    cases ho : (t j.castSucc).output with
    | some v =>
      simp [ho] at hs
    | none =>
      cases hp : p[(t j.castSucc).pc]? with
      | none => simp [ho, hp] at hs
      | some i =>
        simp only [ho, hp] at hs
        have hi : i ∈ p := List.mem_of_getElem? hp
        have hh : addressConstant i ≤ B+j.val := (hconst i hi).trans (Nat.le_add_right ..)
        exact instruction_index_growth i _ _ (B+j.val) ih hh hs a

end AdditamentPB.SearchRAM

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming

namespace Address

abbrev costBase : ℕ := 80
abbrev utilityBase : ℕ := 81
abbrev selectedBase : ℕ := 82
abbrev amountBase : ℕ := 83
abbrev utilityCount : ℕ := 84
abbrev row : ℕ := 85
abbrev column : ℕ := 86
abbrev costPointer : ℕ := 87
abbrev selectedPointer : ℕ := 88
abbrev utilityPointer : ℕ := 89
abbrev amountPointer : ℕ := 90
abbrev utilityRow : ℕ := 91
abbrev amountRow : ℕ := 92
abbrev utilityTarget : ℕ := 93
abbrev amountTarget : ℕ := 94
abbrev targetCandidate : ℕ := 95
abbrev targetCost : ℕ := 96
abbrev targetSelected : ℕ := 97
abbrev targetOffset : ℕ := 98
abbrev offsetCounter : ℕ := 99
abbrev rowCounter : ℕ := 100
abbrev offerCounter : ℕ := 101
abbrev copyCounter : ℕ := 102
abbrev outerTarget : ℕ := 103
abbrev outerThreshold : ℕ := 104
abbrev scanSelected : ℕ := 105
abbrev scanCost : ℕ := 106

end Address

namespace Scalar

abbrev zero : ℕ := 56
abbrev one : ℕ := 57
abbrev voters : ℕ := 58
abbrev candidates : ℕ := 59
abbrev budget : ℕ := 60
abbrev firstInfeasible : ℕ := 61
abbrev q : ℕ := 62
abbrev delta : ℕ := 63
abbrev phantom : ℕ := 64
abbrev utility : ℕ := 65
abbrev amount : ℕ := 66
abbrev mask : ℕ := 67
abbrev denom : ℕ := 68
abbrev cost : ℕ := 69
abbrev columnCap : ℕ := 70
abbrev paid : ℕ := 71
abbrev favorite : ℕ := 72
abbrev ratio : ℕ := 73
abbrev offer : ℕ := 74
abbrev offerSum : ℕ := 75
abbrev columnSum : ℕ := 76
abbrev capCost : ℕ := 77
abbrev found : ℕ := 78
abbrev targetColumnCap : ℕ := 79
abbrev targetColumnAmount : ℕ := 80
abbrev targetColumnDeficit : ℕ := 81
abbrev targetUtility : ℕ := 82
abbrev targetAmount : ℕ := 83
abbrev increase : ℕ := 84
abbrev available : ℕ := 85
abbrev needed : ℕ := 86
abbrev totalTarget : ℕ := 87
abbrev passFinished : ℕ := 88
abbrev outerFinished : ℕ := 89
abbrev temporary : ℕ := 90
abbrev grid : ℕ := 91
abbrev gridIndex : ℕ := 92
abbrev time : ℕ := 93
abbrev nextTime : ℕ := 94
abbrev halfDelta : ℕ := 95
abbrev negative : ℕ := 96
abbrev prepared : ℕ := 97
abbrev highOffer : ℕ := 98
abbrev selectedCap : ℕ := 99

end Scalar

def moveIndexByRow (ptr : ℕ) : RAM.Block :=
  RAM.seekBlock ptr ptr Address.offsetCounter Address.candidates

def rowTargetPointers : RAM.Block :=
  .seq
    (RAM.seekBlock Address.utilityRow Address.utilityTarget Address.offsetCounter Address.targetOffset)
    (RAM.seekBlock Address.amountRow Address.amountTarget Address.offsetCounter Address.targetOffset)

def forVoters (body : RAM.Block) : RAM.Block :=
  .seq (.straight [.addrCopy Address.utilityRow Address.utilityBase, .addrCopy Address.amountRow Address.amountBase])
    (.forRange Address.row Address.voters
      (.seq body (.seq (moveIndexByRow Address.utilityRow) (moveIndexByRow Address.amountRow))))

def forColumns (body : RAM.Block) : RAM.Block :=
  .seq (.straight [.addrCopy Address.costPointer Address.costBase,
      .addrCopy Address.selectedPointer Address.selectedBase])
    (.forRange Address.column Address.candidates
      (.seq body (.straight [.incr Address.costPointer Address.costPointer,
        .incr Address.selectedPointer Address.selectedPointer])))

def forRowValues (body : RAM.Block) : RAM.Block :=
  .seq (.straight [.addrCopy Address.utilityPointer Address.utilityRow,
      .addrCopy Address.amountPointer Address.amountRow,
      .addrCopy Address.scanSelected Address.selectedBase])
    (.forRange Address.rowCounter Address.candidates
      (.seq body (.straight [.incr Address.utilityPointer Address.utilityPointer,
        .incr Address.amountPointer Address.amountPointer, .incr Address.scanSelected Address.scanSelected])))

/-- Convert the machine dimension registers into rational counts. -/
def dimensionScalars : RAM.Block :=
  .seq (.straight [.const Scalar.zero 0, .const Scalar.one 1,
      .const Scalar.voters 0, .const Scalar.candidates 0])
    (.seq
      (.forRange Address.row Address.voters (.op (.add Scalar.voters Scalar.voters Scalar.one)))
      (.forRange Address.column Address.candidates (.op (.add Scalar.candidates Scalar.candidates Scalar.one))))

def statePointers : RAM.Block :=
  .seq (.straight [.incr Address.costBase Address.stageBase,
      .addrCopy Address.selectedBase Address.stageDestination,
      .addrCopy Address.utilityCount Address.stageLength])
    (.seq (RAM.seekBlock Address.costBase Address.utilityBase Address.offsetCounter Address.candidates)
      (.seq (RAM.seekBlock Address.selectedBase Address.amountBase Address.offsetCounter Address.candidates)
        (.forRange Address.column Address.candidates
          (.op (.decr Address.utilityCount Address.utilityCount)))))

def quotas : RAM.Block :=
  .straight [.load Scalar.budget Address.stageBase,
    .mul Scalar.denom Scalar.budget Scalar.firstInfeasible,
    .div Scalar.temporary Scalar.one Scalar.denom,
    .div Scalar.q Scalar.voters Scalar.firstInfeasible,
    .add Scalar.q Scalar.q Scalar.temporary,
    .mul Scalar.denom Scalar.budget Scalar.candidates,
    .div Scalar.delta Scalar.one Scalar.denom,
    .add Scalar.temporary Scalar.one Scalar.one,
    .div Scalar.halfDelta Scalar.delta Scalar.temporary]

def minimumPositiveUtility : RAM.Block :=
  .seq (.straight [.const Scalar.phantom 1,
      .addrCopy Address.utilityPointer Address.utilityBase])
    (.seq (.forRange Address.row Address.utilityCount
      (.seq (.op (.load Scalar.utility Address.utilityPointer))
        (.seq
          (.branch (.scalarLT Scalar.zero Scalar.utility)
            (.branch (.scalarLT Scalar.utility Scalar.phantom)
              (.op (.copy Scalar.phantom Scalar.utility)) .skip) .skip)
          (.op (.incr Address.utilityPointer Address.utilityPointer)))))
      (.straight [.add Scalar.temporary Scalar.one Scalar.one,
        .div Scalar.phantom Scalar.phantom Scalar.temporary]))

def initializeSelected : RAM.Block :=
  forColumns (.seq (.straight [.load Scalar.cost Address.costPointer,
      .mul Scalar.columnCap Scalar.q Scalar.cost])
    (.branch (.scalarLT Scalar.voters Scalar.columnCap)
      (.op (.store Address.selectedPointer Scalar.zero))
      (.op (.store Address.selectedPointer Scalar.one))))

/-- Initialize masks, the zero amount matrix, the two shifted-rate constants,
and the positive phantom after staging an input with a nonzero threshold. -/
def initializeStateBlock : RAM.Block :=
  .seq dimensionScalars (.seq statePointers (.seq quotas
    (.seq minimumPositiveUtility (.seq initializeSelected
      (RAM.fillBlock Scalar.zero Address.amountBase Address.amountPointer
        Address.copyCounter Address.utilityCount)))))

private def ordinaryRowEntry : RAM.Block :=
  .seq (.op (.load Scalar.mask Address.scanSelected))
    (.branch (.scalarLT Scalar.zero Scalar.mask)
      (.straight [.load Scalar.amount Address.amountPointer, .add Scalar.paid Scalar.paid Scalar.amount])
      (.seq (.op (.load Scalar.utility Address.utilityPointer))
        (.branch (.scalarLT Scalar.favorite Scalar.utility)
          (.op (.copy Scalar.favorite Scalar.utility)) .skip)))

/-- Read the ordinary reserve and row spending and compute the row rate. -/
def ordinaryRowRate : RAM.Block :=
  .seq (.straight [.copy Scalar.favorite Scalar.phantom, .const Scalar.paid 0])
    (.seq (forRowValues ordinaryRowEntry)
      (.straight [.sub Scalar.temporary Scalar.one Scalar.paid,
        .div Scalar.ratio Scalar.temporary Scalar.favorite]))

def ordinaryTargetOffer : RAM.Block :=
  .seq ordinaryRowRate (.seq rowTargetPointers
    (.straight [.load Scalar.targetUtility Address.utilityTarget,
      .mul Scalar.offer Scalar.targetUtility Scalar.ratio]))

/-- Compute the total ordinary offer for the candidate indicated by targetOffset. -/
def ordinaryTargetTotal : RAM.Block :=
  .seq (.op (.const Scalar.offerSum 0))
    (forVoters (.seq ordinaryTargetOffer (.op (.add Scalar.offerSum Scalar.offerSum Scalar.offer))))

def selectedCostBlock : RAM.Block :=
  .seq (.op (.const Scalar.capCost 0))
    (forColumns (.seq (.op (.load Scalar.mask Address.selectedPointer))
      (.branch (.scalarLT Scalar.zero Scalar.mask)
        (.straight [.load Scalar.cost Address.costPointer, .mul Scalar.columnCap Scalar.q Scalar.cost,
          .add Scalar.capCost Scalar.capCost Scalar.columnCap]) .skip)))

def targetColumnTotal : RAM.Block :=
  .seq (.op (.const Scalar.columnSum 0))
    (forVoters (.seq
      (RAM.seekBlock Address.amountRow Address.amountTarget Address.offsetCounter Address.targetOffset)
      (.straight [.load Scalar.amount Address.amountTarget,
        .add Scalar.columnSum Scalar.columnSum Scalar.amount])))

def considerMostDeficit : RAM.Block :=
  .seq (.straight [.addrCopy Address.targetOffset Address.column,
      .load Scalar.cost Address.costPointer, .mul Scalar.columnCap Scalar.q Scalar.cost])
    (.seq targetColumnTotal
      (.seq (.op (.sub Scalar.temporary Scalar.columnCap Scalar.columnSum))
        (.branch (.scalarLT Scalar.targetColumnDeficit Scalar.temporary)
          (.straight [.copy Scalar.targetColumnDeficit Scalar.temporary,
            .copy Scalar.targetColumnCap Scalar.columnCap,
            .copy Scalar.targetColumnAmount Scalar.columnSum,
            .addrCopy Address.targetCandidate Address.column,
            .addrCopy Address.targetSelected Address.selectedPointer]) .skip)))

/-- Find the first selected candidate of maximum deficit. This routine is
used only when total cap exceeds n, so the maximum deficit is positive. -/
def mostDeficitBlock : RAM.Block :=
  .seq (.op (.const Scalar.targetColumnDeficit 0))
    (forColumns (.seq (.op (.load Scalar.mask Address.selectedPointer))
      (.branch (.scalarLT Scalar.zero Scalar.mask) considerMostDeficit .skip)))

def rowClip : RAM.Block :=
  .seq (.straight [.addrCopy ClipRAM.Address.utilityBase Address.utilityRow,
      .addrCopy ClipRAM.Address.payBase Address.amountRow,
      .addrCopy ClipRAM.Address.selectedBase Address.selectedBase])
    ClipRAM.clipBlock

private def rowFavoriteEntry : RAM.Block :=
  .seq (.op (.load Scalar.mask Address.scanSelected))
    (.branch (.scalarLT Scalar.zero Scalar.mask) .skip
      (.seq (.op (.load Scalar.utility Address.utilityPointer))
        (.branch (.scalarLT Scalar.favorite Scalar.utility)
          (.op (.copy Scalar.favorite Scalar.utility)) .skip)))

def rowFavorite : RAM.Block :=
  .seq (.op (.copy Scalar.favorite Scalar.phantom)) (forRowValues rowFavoriteEntry)

private def writeClippedEntry : RAM.Block :=
  .seq (.op (.load Scalar.mask Address.scanSelected))
    (.branch (.scalarLT Scalar.zero Scalar.mask)
      (.seq (.straight [.load Scalar.utility Address.utilityPointer,
          .mul Scalar.temporary Scalar.utility ClipRAM.Scalar.result,
          .load Scalar.amount Address.amountPointer])
        (.branch (.scalarLT Scalar.temporary Scalar.amount)
          (.op (.store Address.amountPointer Scalar.temporary)) .skip))
      (.op (.store Address.amountPointer Scalar.zero)))

def writeClippedAmounts : RAM.Block :=
  forRowValues writeClippedEntry

/-- Clip each row in place. The scanned root is fixed before the row writes. -/
def clipAllRows : RAM.Block :=
  forVoters (.seq rowFavorite
    (.seq (.op (.copy ClipRAM.Scalar.reserve Scalar.favorite))
      (.seq rowClip writeClippedAmounts)))

def recordEquality : RAM.Block :=
  .branch (.scalarLT Scalar.columnCap Scalar.offerSum) .skip
    (.branch (.scalarLT Scalar.offerSum Scalar.columnCap) .skip
      (.straight [.const Scalar.found 1, .addrCopy Address.targetSelected Address.selectedPointer]))

def ordinaryProbe : RAM.Block :=
  .seq (.straight [.addrCopy Address.targetOffset Address.column,
    .load Scalar.cost Address.costPointer, .mul Scalar.columnCap Scalar.q Scalar.cost])
    (.seq ordinaryTargetTotal recordEquality)

def ordinaryCandidate : RAM.Block :=
  .seq (.op (.load Scalar.mask Address.selectedPointer))
    (.branch (.scalarLT Scalar.zero Scalar.found) .skip
      (.branch (.scalarLT Scalar.zero Scalar.mask) .skip ordinaryProbe))

def ordinaryFind : RAM.Block :=
  .seq (.op (.const Scalar.found 0)) (forColumns ordinaryCandidate)

def insertOrdinary : RAM.Block :=
  .seq (forVoters (.seq ordinaryTargetOffer (.op (.store Address.amountTarget Scalar.offer))))
    (.seq (.op (.store Address.targetSelected Scalar.one)) clipAllRows)

namespace Address

abbrev removalOffset : ℕ := 107
abbrev removalSelected : ℕ := 108
abbrev removalUtility : ℕ := 109
abbrev insertionCounter : ℕ := 110
abbrev finalSource : ℕ := 111
abbrev finalDestination : ℕ := 112
abbrev finalCounter : ℕ := 113
abbrev finalLength : ℕ := 114

end Address

namespace Scalar

abbrev preparationGrid : ℕ := 100
abbrev passFuel : ℕ := 101
abbrev passRemaining : ℕ := 102
abbrev outerRemaining : ℕ := 103
abbrev removedUtility : ℕ := 104
abbrev gridTime : ℕ := 105
abbrev inserting : ℕ := 106

end Scalar

def clampZero (x : ℕ) : RAM.Block :=
  .branch (.scalarLT x Scalar.zero) (.op (.const x 0)) .skip

def upperClamp (x y : ℕ) : RAM.Block :=
  .branch (.scalarLT y x) (.op (.copy x y)) .skip

private def runFuels : RAM.Block :=
  .straight [.const Scalar.temporary 4, .mul Scalar.preparationGrid Scalar.temporary Scalar.voters,
    .mul Scalar.preparationGrid Scalar.preparationGrid Scalar.budget,
    .mul Scalar.preparationGrid Scalar.preparationGrid Scalar.candidates,
    .mul Scalar.passFuel Scalar.preparationGrid Scalar.preparationGrid,
    .mul Scalar.passFuel Scalar.passFuel Scalar.candidates,
    .add Scalar.passFuel Scalar.passFuel Scalar.one,
    .const Scalar.temporary 8, .mul Scalar.grid Scalar.temporary Scalar.voters,
    .mul Scalar.grid Scalar.grid Scalar.candidates, .mul Scalar.grid Scalar.grid Scalar.budget,
    .mul Scalar.grid Scalar.grid Scalar.candidates,
    .add Scalar.denom Scalar.candidates Scalar.candidates,
    .add Scalar.denom Scalar.denom Scalar.one,
    .mul Scalar.outerRemaining Scalar.temporary Scalar.voters,
    .mul Scalar.outerRemaining Scalar.outerRemaining Scalar.denom,
    .mul Scalar.outerRemaining Scalar.outerRemaining Scalar.budget,
    .mul Scalar.outerRemaining Scalar.outerRemaining Scalar.candidates,
    .add Scalar.outerRemaining Scalar.outerRemaining Scalar.candidates,
    .add Scalar.outerRemaining Scalar.outerRemaining Scalar.one]

def rowTargetScale : RAM.Block :=
  .seq rowTargetPointers
    (.seq (.op (.load Scalar.targetUtility Address.utilityTarget))
      (.branch (.scalarLT Scalar.zero Scalar.targetUtility)
        (.seq (.straight [.copy ClipRAM.Scalar.reserve Scalar.targetUtility,
            .store Address.targetSelected Scalar.zero])
          (.seq rowClip
            (.straight [.mul Scalar.targetAmount Scalar.targetUtility ClipRAM.Scalar.result,
              .store Address.targetSelected Scalar.one])))
        (.op (.const Scalar.targetAmount 0))))

def withdrawSources : RAM.Block :=
  forRowValues (.seq (.op (.load Scalar.mask Address.scanSelected))
    (.branch (.scalarLT Scalar.zero Scalar.mask)
      (.seq (.straight [.load Scalar.amount Address.amountPointer,
          .load Scalar.utility Address.utilityPointer,
          .mul Scalar.temporary Scalar.utility ClipRAM.Scalar.result,
          .sub Scalar.temporary Scalar.amount Scalar.temporary])
        (.seq (clampZero Scalar.temporary)
          (.seq (upperClamp Scalar.temporary Scalar.needed)
            (.straight [.sub Scalar.needed Scalar.needed Scalar.temporary,
              .sub Scalar.amount Scalar.amount Scalar.temporary,
              .store Address.amountPointer Scalar.amount]))))
      .skip))

def chain (blocks : List RAM.Block) : RAM.Block :=
  blocks.foldr RAM.Block.seq RAM.Block.skip

def transferSupportingVoter : RAM.Block :=
  .seq rowTargetScale
    (.branch (.scalarLT Scalar.zero Scalar.targetUtility)
      (chain [
        ordinaryRowRate,
        .straight [.sub Scalar.available Scalar.one Scalar.paid,
          .load Scalar.amount Address.amountTarget,
          .sub Scalar.increase Scalar.targetAmount Scalar.amount],
        clampZero Scalar.increase,
        .op (.sub Scalar.temporary Scalar.targetColumnCap Scalar.targetColumnAmount),
        clampZero Scalar.temporary,
        upperClamp Scalar.increase Scalar.temporary,
        .straight [.add Scalar.amount Scalar.amount Scalar.increase,
          .store Address.amountTarget Scalar.amount,
          .add Scalar.targetColumnAmount Scalar.targetColumnAmount Scalar.increase,
          .sub Scalar.needed Scalar.increase Scalar.available],
        clampZero Scalar.needed,
        .op (.store Address.targetSelected Scalar.zero),
        withdrawSources,
        .op (.store Address.targetSelected Scalar.one)])
      .skip)

def preparationPass : RAM.Block :=
  .seq mostDeficitBlock
    (.seq (.straight [.addrCopy Address.targetOffset Address.targetCandidate,
        .const Scalar.totalTarget 0, .const Scalar.passFinished 0])
      (.seq (forVoters (.seq rowTargetScale
          (.op (.add Scalar.totalTarget Scalar.totalTarget Scalar.targetAmount))))
        (.seq (.op (.sub Scalar.temporary Scalar.targetColumnCap Scalar.halfDelta))
          (.seq (.branch (.scalarLT Scalar.temporary Scalar.totalTarget) .skip
              (.op (.const Scalar.passFinished 1)))
            (forVoters transferSupportingVoter)))))

/-- Prepare numerical amounts for a deletion using the bounded sequential
transfer passes. -/
def prepareBlock : RAM.Block :=
  .seq (.op (.copy Scalar.passRemaining Scalar.passFuel))
    (.loop (.scalarLT Scalar.zero Scalar.passRemaining)
      (.seq (.op (.sub Scalar.passRemaining Scalar.passRemaining Scalar.one))
        (.seq preparationPass
          (.branch (.scalarLT Scalar.zero Scalar.passFinished)
            (.op (.const Scalar.passRemaining 0)) .skip))))

def gridOffer : RAM.Block :=
  .seq (RAM.seekBlock Address.utilityRow Address.removalUtility Address.offsetCounter Address.removalOffset)
    (.seq (.straight [.load Scalar.removedUtility Address.removalUtility,
        .store Address.removalSelected Scalar.one])
      (.seq rowFavorite
        (.seq (.straight [.store Address.removalSelected Scalar.zero,
            .mul Scalar.temporary Scalar.gridTime Scalar.removedUtility,
            .sub ClipRAM.Scalar.reserve Scalar.favorite Scalar.temporary])
          (.seq (clampZero ClipRAM.Scalar.reserve)
            (.seq (.op (.add ClipRAM.Scalar.reserve ClipRAM.Scalar.reserve Scalar.removedUtility))
              (.seq rowClip
                (.seq rowTargetPointers
                  (.straight [.load Scalar.targetUtility Address.utilityTarget,
                    .mul Scalar.offer Scalar.targetUtility ClipRAM.Scalar.result]))))))))

def gridFindCandidate : RAM.Block :=
  .seq (.straight [.addrCopy Address.targetOffset Address.column,
      .load Scalar.cost Address.costPointer, .mul Scalar.columnCap Scalar.q Scalar.cost,
      .const Scalar.offerSum 0])
    (.seq (forVoters (.seq gridOffer (.op (.add Scalar.offerSum Scalar.offerSum Scalar.offer))))
      (.branch (.scalarLT Scalar.columnCap Scalar.offerSum)
        (.straight [.const Scalar.found 1, .addrCopy Address.targetSelected Address.selectedPointer]) .skip))

def gridFind : RAM.Block :=
  .seq (.straight [.const Scalar.found 0, .copy Scalar.gridTime Scalar.nextTime])
    (forColumns (.seq (.op (.load Scalar.mask Address.selectedPointer))
      (.branch (.scalarLT Scalar.zero Scalar.found) .skip
        (.branch (.scalarLT Scalar.zero Scalar.mask) .skip
          (.branch (.addrLT Address.column Address.removalOffset) gridFindCandidate
            (.branch (.addrLT Address.removalOffset Address.column) gridFindCandidate .skip))))))

def insertOnGrid : RAM.Block :=
  .seq (.op (.copy Scalar.gridTime Scalar.time))
    (.seq (forVoters (.seq gridOffer (.op (.store Address.amountTarget Scalar.offer))))
      (.op (.store Address.targetSelected Scalar.one)))

def gridMoves : RAM.Block :=
  .seq (.op (.const Scalar.inserting 1))
    (.forRange Address.insertionCounter Address.candidates
      (.branch (.scalarLT Scalar.zero Scalar.inserting)
        (.seq gridFind (.branch (.scalarLT Scalar.zero Scalar.found)
          insertOnGrid (.op (.const Scalar.inserting 0)))) .skip))

/-- Carry out every move on the uniform grid and clip the resulting amounts. -/
def removeGridBlock : RAM.Block :=
  .seq (.straight [.addrCopy Address.removalOffset Address.targetCandidate,
      .addrCopy Address.removalSelected Address.targetSelected,
      .addrCopy Address.targetOffset Address.targetCandidate,
      .store Address.removalSelected Scalar.zero,
      .const Scalar.gridIndex 0])
    (.seq (forVoters (.seq rowTargetPointers (.op (.store Address.amountTarget Scalar.zero))))
      (.seq (.loop (.scalarLT Scalar.gridIndex Scalar.grid)
        (.seq (.straight [.div Scalar.time Scalar.gridIndex Scalar.grid,
            .add Scalar.gridIndex Scalar.gridIndex Scalar.one, .div Scalar.nextTime Scalar.gridIndex Scalar.grid])
          gridMoves))
        clipAllRows))

/-- One countdown iteration, including its initial fuel decrement. -/
def searchIterationBlock : RAM.Block :=
  .seq (.op (.sub Scalar.outerRemaining Scalar.outerRemaining Scalar.one))
    (.seq ordinaryFind
      (.branch (.scalarLT Scalar.zero Scalar.found) insertOrdinary
        (.seq selectedCostBlock
          (.branch (.scalarLT Scalar.voters Scalar.capCost)
            (.seq prepareBlock removeGridBlock)
            (.op (.const Scalar.outerRemaining 0))))))

/-- The outer arithmetic search. After a halt condition or the prescribed fuel,
the selected indicators remain in the selected matrix row. -/
def searchLoopBlock : RAM.Block :=
  .seq runFuels (.loop (.scalarLT Scalar.zero Scalar.outerRemaining) searchIterationBlock)

/-- Copy the selected indicators to the public output row, using a separate
final load because the copy uses scalar address zero as scratch. -/
def writeCommitteeBlock : RAM.Block :=
  .seq (.straight [.incr Address.finalSource Address.selectedBase, .addrConst Address.finalDestination 1,
    .decr Address.finalLength Address.candidates])
    (.seq (RAM.StrideCopy.block false Address.finalSource Address.finalDestination Address.finalCounter
      Address.finalLength 0 1 1)
      (.op (.load 0 Address.selectedBase)))

theorem writeCommitteeBlock_correct (P : ℚ → Prop) (mem : RAM.Memory ℚ) (m : ℕ)
    (hs : mem.AllData P) (hm : mem.index Address.candidates = m) (hm0 : 0 < m)
    (hb : m ≤ mem.index Address.selectedBase) :
    ∃ out k, k ≤ 7*m ∧ RAM.Block.Eval (RAM.Memory.AllData P) writeCommitteeBlock mem k out ∧
      ∀ j < m, out.data j = mem.data (mem.index Address.selectedBase+j) := by
  let base := mem.index Address.selectedBase
  let s1 := mem.putIndex Address.finalSource (base+1)
  let s2 := s1.putIndex Address.finalDestination 1
  let s3 := s2.putIndex Address.finalLength (m-1)
  have hs1 : s1.AllData P := hs
  have hs2 : s2.AllData P := hs
  have hs3 : s3.AllData P := hs
  have e1 := RAM.Block.Eval.op_incr mem Address.finalSource Address.selectedBase hs hs1
  have e2 := RAM.Block.Eval.op_addrConst s1 Address.finalDestination 1 hs1 hs2
  have hm2 : s2.index Address.candidates = m := by simp [s2, s1, hm]
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.decr Address.finalLength Address.candidates)) s2 1 s3 := by
    have h := RAM.Block.Eval.op_decr s2 Address.finalLength Address.candidates hs2
      (show (s2.putIndex Address.finalLength (s2.index Address.candidates - 1)).AllData P from hs2)
    simpa only [hm2] using h
  have hsrc : s3.index Address.finalSource = base+1 := by simp [s3, s2, s1]
  have hdst : s3.index Address.finalDestination = 1 := by simp [s3, s2]
  obtain ⟨t, er, hcopy, hframe, _, _, _, hi⟩ :=
    RAM.StrideCopy.block_correct P s3 false Address.finalSource Address.finalDestination
      Address.finalCounter Address.finalLength 0 1 1 (m-1) hs3 (RAM.Memory.putIndex_same ..)
      (by decide) (by decide) (by simp)
      (by intro j hj; simp [RAM.StrideCopy.address, RAM.StrideCopy.move, hsrc])
      (by intro j hj; simp [RAM.StrideCopy.address, RAM.StrideCopy.move, hdst])
      (by
        intro a j haj hj
        simp only [RAM.StrideCopy.address, RAM.StrideCopy.move, Bool.false_eq_true, ite_false,
          hsrc, hdst, Nat.one_mul]
        omega)
  have hbase : t.index Address.selectedBase = base := by
    rw [hi _ (by decide) (by decide) (by decide)]
    simp [s3,s2,s1,base]
  have ht := er.safe_end
  let out := t.putData 0 (t.data (t.index Address.selectedBase))
  have hout : out.AllData P := ht.putData _ (ht _)
  have el := RAM.Block.Eval.op_load t 0 Address.selectedBase ht hout
  refine ⟨out,3+((m-1)*(1+1+5)+2+1),by omega, ?_, ?_⟩
  · exact .seq (.seq e1 (.seq e2 (.seq e3 (.skip hs3)))) (.seq er el)
  · intro j hj
    by_cases hz : j = 0
    · subst j
      rw [RAM.Memory.putData_same, hbase, add_zero]
      exact hframe base (by omega) (fun a ha => by
        simp only [RAM.StrideCopy.address,RAM.StrideCopy.move,Bool.false_eq_true,ite_false,hdst,Nat.one_mul]
        omega)
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have ha : a < m-1 := by omega
      have he := hcopy a ha
      rw [RAM.Memory.putData_ne _ hz]
      simp only [RAM.StrideCopy.address, RAM.StrideCopy.move, Bool.false_eq_true, ite_false,
        hsrc, hdst, Nat.one_mul, Nat.add_assoc] at he
      simpa only [s3,s2,s1,base, RAM.Memory.putIndex_data, Nat.succ_eq_add_one,
        Nat.add_comm a 1] using he

/-- Read the computed threshold from its fixed offset and run the appropriate
branch, returning the committee at scalar addresses 0 through m-1. -/
def afterThresholdBlock : RAM.Block :=
  .seq stageInputBlock
    (.seq (.straight ([.addrCopy Address.outerThreshold Address.inputEnd] ++
      List.replicate 32 (.incr Address.outerThreshold Address.outerThreshold) ++
      [.load Scalar.firstInfeasible Address.outerThreshold, .const Scalar.zero 0]))
    (.branch (.scalarLT Scalar.zero Scalar.firstInfeasible)
      (.seq initializeStateBlock
        (.seq searchLoopBlock writeCommitteeBlock))
      returnAllBlock))

/-- The same fixed instructions serve both the unit-cost and integral-cost cases. -/
def program : RAM.Program :=
  ((RAM.Block.seq ThresholdRAM.thresholdBlock afterThresholdBlock).compile 0) ++ [.halt 0]

/-- Beginning of the immutable copy of the election's input in scalar memory. -/
def stagedInputBase (n m : ℕ) : ℕ := (1 + m + n*m) + 128

/-- The input uses its original row-major order. The selection row and payment
matrix immediately follow the copy of the election. -/
structure EncodedSearchState {n m : ℕ} (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (mem : RAM.Memory ℚ) : Prop where
  voters : mem.index Address.voters = n
  candidates : mem.index Address.candidates = m
  votersScalar : mem.data Scalar.voters = n
  candidatesScalar : mem.data Scalar.candidates = m
  budget : mem.data Scalar.budget = E.budget
  rate : mem.data Scalar.q = q
  gap : mem.data Scalar.delta = δ
  halfGap : mem.data Scalar.halfDelta = δ / 2
  phantom : mem.data Scalar.phantom = E.phantom
  zero : mem.data Scalar.zero = 0
  one : mem.data Scalar.one = 1
  costBase : mem.index Address.costBase = stagedInputBase n m + 1
  utilityBase : mem.index Address.utilityBase = stagedInputBase n m + 1 + m
  selectedBase : mem.index Address.selectedBase = stagedInputBase n m + (1 + m + n*m)
  amountBase : mem.index Address.amountBase = stagedInputBase n m + (1 + m + n*m) + m
  costs : ∀ c : Fin m, mem.data (mem.index Address.costBase + c.val) = E.cost c
  utilities : ∀ (i : Fin n) (c : Fin m),
    mem.data (mem.index Address.utilityBase + i.val*m + c.val) = E.utility i c
  selected : ∀ c : Fin m, mem.data (mem.index Address.selectedBase + c.val) =
    if c ∈ S.selected then 1 else 0
  amounts : ∀ (i : Fin n) (c : Fin m),
    mem.data (mem.index Address.amountBase + i.val*m + c.val) = S.amount i c

private theorem EncodedSearchState.selectedBase_gt {n m : ℕ} {E : RationalElection n m}
    {q δ : ℚ} {S : RationalSearchState n m} {mem : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S mem) : 106 < mem.index Address.selectedBase := by
  rw [h.selectedBase]
  unfold stagedInputBase
  omega

/-- One iteration of the same search recursion, with a Boolean marking
its feasible and fully stable stopping case. -/
def rationalSearchIteration {n m : ℕ} (E : RationalElection n m) (q δ : ℚ)
    (passFuel grid : ℕ) (S : RationalSearchState n m) :
    Option (Bool × RationalSearchState n m) := do
  let c := (List.finRange m).find? fun c =>
    decide (c ∉ S.selected ∧ (∑ i, rationalOffer E S i c) = q * E.cost c)
  match c with
  | some c => some (false, rationalAdd E S c)
  | none =>
    if (∑ c ∈ S.selected, q * E.cost c) ≤ n then some (true,S)
    else
      let (d, prepared) ← rationalPrepare E q δ passFuel S
      some (false, rationalRemoveOnGrid E q d grid prepared)

theorem rationalSearchLoop_iterate {n m : ℕ} (E : RationalElection n m) (q δ : ℚ)
    (passFuel grid fuel : ℕ) (S : RationalSearchState n m) :
    rationalSearchLoop E q δ passFuel grid (fuel+1) S = (do
      let (finished,S') ← rationalSearchIteration E q δ passFuel grid S
      if finished then some S' else rationalSearchLoop E q δ passFuel grid fuel S') := by
  rw [rationalSearchLoop]
  unfold rationalSearchIteration
  dsimp only
  generalize ((List.finRange m).find? fun c =>
    decide (c ∉ S.selected ∧ (∑ i, rationalOffer E S i c) = q * E.cost c)) = choice
  cases choice with
  | some c => rfl
  | none =>
    by_cases h : (∑ c ∈ S.selected, q * (E.cost c : ℚ)) ≤ n
    · simp [h]
    · simp only [ite_eq_right h]
      cases hprep : rationalPrepare E q δ passFuel S with
      | none => simp
      | some p =>
        obtain ⟨d,T⟩ := p
        simp

/-- Evaluate the machine's outer countdown from an audited realization of
each numerical iteration. The exact instruction bound includes the
countdown, loop guard, backward jump, and final false guard. -/
theorem searchCountdown_correct {n m : ℕ} (P : ℚ → Prop) (E : RationalElection n m)
    (q δ : ℚ) (passFuel grid bodyBound : ℕ)
    (hbody : ∀ (fuel : ℕ) (S T : RationalSearchState n m)
      (mem : RAM.Memory ℚ) (finished : Bool),
      EncodedSearchState E q δ S mem → mem.AllData P →
      mem.data Scalar.outerRemaining = ((fuel+1 : ℕ) : ℚ) →
      rationalSearchIteration E q δ passFuel grid S = some (finished,T) →
      ∃ out k, k ≤ bodyBound ∧
        RAM.Block.Eval (RAM.Memory.AllData P) searchIterationBlock mem k out ∧
        EncodedSearchState E q δ T out ∧ out.data Scalar.outerRemaining =
          (if finished then 0 else (fuel : ℚ)))
    (fuel : ℕ) (S T : RationalSearchState n m) (mem : RAM.Memory ℚ)
    (hmem : EncodedSearchState E q δ S mem) (hs : mem.AllData P)
    (hcount : mem.data Scalar.outerRemaining = (fuel : ℚ))
    (hreturned : rationalSearchLoop E q δ passFuel grid fuel S = some T) :
    ∃ out k, k ≤ fuel*(bodyBound+2)+1 ∧
      RAM.Block.Eval (RAM.Memory.AllData P)
        (.loop (.scalarLT Scalar.zero Scalar.outerRemaining) searchIterationBlock) mem k out ∧
      EncodedSearchState E q δ T out := by
  induction fuel generalizing S T mem with
  | zero => simp [rationalSearchLoop] at hreturned
  | succ fuel ih =>
    have htest : (RAM.Cond.scalarLT Scalar.zero Scalar.outerRemaining).test mem = true := by
      simp [RAM.Cond.test,hmem.zero,hcount]
      positivity
    rw [rationalSearchLoop_iterate] at hreturned
    cases hstep : rationalSearchIteration E q δ passFuel grid S with
    | none => simp [hstep] at hreturned
    | some z =>
      obtain ⟨finished,U⟩ := z
      obtain ⟨mid,k,hk,hr,hm,hremaining⟩ := hbody fuel S U mem finished hmem hs hcount hstep
      cases finished with
      | false =>
        have hu : rationalSearchLoop E q δ passFuel grid fuel U = some T := by
          simpa [hstep] using hreturned
        obtain ⟨out,l,hl,hr',hOut⟩ := ih U T mid hm hr.safe_end
          (by simpa only [Bool.false_eq_true, ite_false] using hremaining) hu
        refine ⟨out,1+k+1+l,?_,.loopTrue htest hr hr',hOut⟩
        rw [Nat.succ_mul]
        omega
      | true =>
        have he : U = T := by simpa [hstep] using hreturned
        have hstop : (RAM.Cond.scalarLT Scalar.zero Scalar.outerRemaining).test mid = false := by
          simp [RAM.Cond.test,hm.zero,hremaining]
        refine ⟨mid,1+k+1+1,?_,.loopTrue htest hr (.loopFalse hstop hr.safe_end), he ▸ hm⟩
        rw [Nat.succ_mul]
        omega

/-- The three scan addresses at a column boundary. The base addresses
refer to the state at the start of the row scan. -/
structure RowCursor (start : RAM.Memory ℚ) (m j : ℕ) (s : RAM.Memory ℚ) : Prop where
  width : s.index Address.candidates = m
  column : s.index Address.rowCounter = j
  utility : s.index Address.utilityPointer = start.index Address.utilityRow + j
  amount : s.index Address.amountPointer = start.index Address.amountRow + j
  selected : s.index Address.scanSelected = start.index Address.selectedBase + j

def rowScanStart (s : RAM.Memory ℚ) : RAM.Memory ℚ :=
  (((s.putIndex Address.utilityPointer (s.index Address.utilityRow)).putIndex
    Address.amountPointer (s.index Address.amountRow)).putIndex
      Address.scanSelected (s.index Address.selectedBase)).putIndex Address.rowCounter 0

def rowScanAdvance (s : RAM.Memory ℚ) : RAM.Memory ℚ :=
  (((s.putIndex Address.utilityPointer (s.index Address.utilityPointer+1)).putIndex
    Address.amountPointer (s.index Address.amountPointer+1)).putIndex
      Address.scanSelected (s.index Address.scanSelected+1)).putIndex
        Address.rowCounter (s.index Address.rowCounter+1)

private def rowScanAddresses : List RAM.Instr :=
  [.incr Address.utilityPointer Address.utilityPointer,
    .incr Address.amountPointer Address.amountPointer, .incr Address.scanSelected Address.scanSelected]

private theorem rowScanAdvance_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (hs : s.AllData P) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) (.straight rowScanAddresses) s 3 t ∧
      t.putIndex Address.rowCounter (t.index Address.rowCounter+1) = rowScanAdvance s := by
  let s1 := s.putIndex Address.utilityPointer (s.index Address.utilityPointer+1)
  let s2 := s1.putIndex Address.amountPointer (s.index Address.amountPointer+1)
  let t := s2.putIndex Address.scanSelected (s.index Address.scanSelected+1)
  have h1 : s1.AllData P := hs
  have h2 : s2.AllData P := hs
  have ht : t.AllData P := hs
  have e1 := RAM.Block.Eval.op_incr s Address.utilityPointer Address.utilityPointer hs h1
  have hs1 : s1.index Address.amountPointer = s.index Address.amountPointer := by simp [s1]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.incr Address.amountPointer Address.amountPointer)) s1 1 s2 := by
    simpa only [hs1] using RAM.Block.Eval.op_incr s1 Address.amountPointer Address.amountPointer h1
      (show (s1.putIndex Address.amountPointer (s1.index Address.amountPointer+1)).AllData P from h1)
  have hs2 : s2.index Address.scanSelected = s.index Address.scanSelected := by simp [s2,s1]
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.incr Address.scanSelected Address.scanSelected)) s2 1 t := by
    simpa only [hs2] using RAM.Block.Eval.op_incr s2 Address.scanSelected Address.scanSelected h2
      (show (s2.putIndex Address.scanSelected (s2.index Address.scanSelected+1)).AllData P from h2)
  exact ⟨t, e1.seq (e2.seq (e3.seq (.skip ht))), by
    simp [t,s2,s1,rowScanAdvance]⟩

private theorem RowCursor.advance {s t : RAM.Memory ℚ} {m j : ℕ} (h : RowCursor s m j t) :
    RowCursor s m (j+1) (rowScanAdvance t) := by
  constructor <;> simp [rowScanAdvance,h.width,h.column,h.utility,h.amount,h.selected,Nat.add_assoc]

/-- Run a row callback across the simultaneously scanned utility, amount and
selection arrays. The callback's invariant may include arbitrary data changes. -/
theorem forRowValues_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m B : ℕ)
    (body : RAM.Block) (I : ℕ → RAM.Memory ℚ → Prop)
    (hs : s.AllData P) (hm : s.index Address.candidates = m)
    (hinit : I 0 (rowScanStart s))
    (hstep : ∀ j < m, ∀ t, t.AllData P → RowCursor s m j t → I j t →
      ∃ v k, k ≤ B ∧ RAM.Block.Eval (RAM.Memory.AllData P) body t k v ∧
        RowCursor s m j v ∧ I (j+1) (rowScanAdvance v)) :
    ∃ t k, k ≤ m*(B+6)+5 ∧ RAM.Block.Eval (RAM.Memory.AllData P) (forRowValues body) s k t ∧
      RowCursor s m m t ∧ I m t := by
  let s1 := s.putIndex Address.utilityPointer (s.index Address.utilityRow)
  let s2 := s1.putIndex Address.amountPointer (s.index Address.amountRow)
  let s3 := s2.putIndex Address.scanSelected (s.index Address.selectedBase)
  have h1 : s1.AllData P := hs
  have h2 : s2.AllData P := hs
  have h3 : s3.AllData P := hs
  have e1 := RAM.Block.Eval.op_addrCopy s Address.utilityPointer Address.utilityRow hs h1
  have hs1 : s1.index Address.amountRow = s.index Address.amountRow := by simp [s1]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy Address.amountPointer Address.amountRow)) s1 1 s2 := by
    simpa only [hs1] using RAM.Block.Eval.op_addrCopy s1 Address.amountPointer Address.amountRow h1
      (show (s1.putIndex Address.amountPointer (s1.index Address.amountRow)).AllData P from h1)
  have hs2 : s2.index Address.selectedBase = s.index Address.selectedBase := by simp [s2,s1]
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy Address.scanSelected Address.selectedBase)) s2 1 s3 := by
    simpa only [hs2] using RAM.Block.Eval.op_addrCopy s2 Address.scanSelected Address.selectedBase h2
      (show (s2.putIndex Address.scanSelected (s2.index Address.selectedBase)).AllData P from h2)
  let J (j : ℕ) (t : RAM.Memory ℚ) : Prop := t.AllData P ∧ RowCursor s m j t ∧ I j t
  have hst : J 0 (s3.putIndex Address.rowCounter 0) := by
    refine ⟨h3,?_,hinit⟩
    constructor <;> simp [s3,s2,s1,hm]
  obtain ⟨t,k,hk,he,_,hcursor,hI⟩ := RAM.Block.Eval.forRange_invariant
    (body := .seq body (.straight rowScanAddresses)) Address.rowCounter Address.candidates m (B+3) J
    s3 h3 hst (fun _ _ ⟨hu,hC,_⟩ => ⟨hu,hC.column,hC.width⟩) (by
      intro j hj u ⟨hu,hC,hI⟩
      obtain ⟨v,l,hl,ev,hCv,hIv⟩ := hstep j hj u hu hC hI
      obtain ⟨w,ew,hw⟩ := rowScanAdvance_correct P v ev.safe_end
      refine ⟨w,l+3,by omega,ev.seq ew,ew.safe_end,?_⟩
      rw [hw]
      exact ⟨hCv.advance,hIv⟩)
  change k ≤ m*(B+6)+2 at hk
  refine ⟨t,3+k,by omega,?_,hcursor,hI⟩
  exact .seq (.seq e1 (.seq e2 (.seq e3 (.skip h3)))) he

/-- Cost and selection pointers at an entry of the candidate scan. -/
structure ColumnCursor (start : RAM.Memory ℚ) (m j : ℕ) (s : RAM.Memory ℚ) : Prop where
  width : s.index Address.candidates = m
  column : s.index Address.column = j
  cost : s.index Address.costPointer = start.index Address.costBase + j
  selected : s.index Address.selectedPointer = start.index Address.selectedBase + j

def columnScanStart (s : RAM.Memory ℚ) : RAM.Memory ℚ :=
  ((s.putIndex Address.costPointer (s.index Address.costBase)).putIndex
    Address.selectedPointer (s.index Address.selectedBase)).putIndex Address.column 0

def columnScanAdvance (s : RAM.Memory ℚ) : RAM.Memory ℚ :=
  ((s.putIndex Address.costPointer (s.index Address.costPointer+1)).putIndex
    Address.selectedPointer (s.index Address.selectedPointer+1)).putIndex
      Address.column (s.index Address.column+1)

private def columnScanAddresses : List RAM.Instr :=
  [.incr Address.costPointer Address.costPointer, .incr Address.selectedPointer Address.selectedPointer]

private theorem columnScanAdvance_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (hs : s.AllData P) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) (.straight columnScanAddresses) s 2 t ∧
      t.putIndex Address.column (t.index Address.column+1) = columnScanAdvance s := by
  let s1 := s.putIndex Address.costPointer (s.index Address.costPointer+1)
  let t := s1.putIndex Address.selectedPointer (s.index Address.selectedPointer+1)
  have h1 : s1.AllData P := hs
  have ht : t.AllData P := hs
  have e1 := RAM.Block.Eval.op_incr s Address.costPointer Address.costPointer hs h1
  have hs1 : s1.index Address.selectedPointer = s.index Address.selectedPointer := by simp [s1]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.incr Address.selectedPointer Address.selectedPointer)) s1 1 t := by
    simpa only [hs1] using RAM.Block.Eval.op_incr s1 Address.selectedPointer Address.selectedPointer h1
      (show (s1.putIndex Address.selectedPointer (s1.index Address.selectedPointer+1)).AllData P from h1)
  exact ⟨t, e1.seq (e2.seq (.skip ht)), by simp [t,s1,columnScanAdvance]⟩

private theorem ColumnCursor.advance {s t : RAM.Memory ℚ} {m j : ℕ} (h : ColumnCursor s m j t) :
    ColumnCursor s m (j+1) (columnScanAdvance t) := by
  constructor <;> simp [columnScanAdvance,h.width,h.column,h.cost,h.selected,Nat.add_assoc]

/-- Run a candidate callback with the cost and selection pointers positioned
at the same column on every iteration. -/
theorem forColumns_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m B : ℕ)
    (body : RAM.Block) (I : ℕ → RAM.Memory ℚ → Prop)
    (hs : s.AllData P) (hm : s.index Address.candidates = m)
    (hinit : I 0 (columnScanStart s))
    (hstep : ∀ j < m, ∀ t, t.AllData P → ColumnCursor s m j t → I j t →
      ∃ v k, k ≤ B ∧ RAM.Block.Eval (RAM.Memory.AllData P) body t k v ∧
        ColumnCursor s m j v ∧ I (j+1) (columnScanAdvance v)) :
    ∃ t k, k ≤ m*(B+5)+4 ∧ RAM.Block.Eval (RAM.Memory.AllData P) (forColumns body) s k t ∧
      ColumnCursor s m m t ∧ I m t := by
  let s1 := s.putIndex Address.costPointer (s.index Address.costBase)
  let s2 := s1.putIndex Address.selectedPointer (s.index Address.selectedBase)
  have h1 : s1.AllData P := hs
  have h2 : s2.AllData P := hs
  have e1 := RAM.Block.Eval.op_addrCopy s Address.costPointer Address.costBase hs h1
  have hs1 : s1.index Address.selectedBase = s.index Address.selectedBase := by simp [s1]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy Address.selectedPointer Address.selectedBase)) s1 1 s2 := by
    simpa only [hs1] using RAM.Block.Eval.op_addrCopy s1 Address.selectedPointer Address.selectedBase h1
      (show (s1.putIndex Address.selectedPointer (s1.index Address.selectedBase)).AllData P from h1)
  let J (j : ℕ) (t : RAM.Memory ℚ) : Prop := t.AllData P ∧ ColumnCursor s m j t ∧ I j t
  have hst : J 0 (s2.putIndex Address.column 0) := by
    refine ⟨h2,?_,hinit⟩
    constructor <;> simp [s2,s1,hm]
  obtain ⟨t,k,hk,he,_,hcursor,hI⟩ := RAM.Block.Eval.forRange_invariant
    (body := .seq body (.straight columnScanAddresses)) Address.column Address.candidates m (B+2) J
    s2 h2 hst (fun _ _ ⟨hu,hC,_⟩ => ⟨hu,hC.column,hC.width⟩) (by
      intro j hj u ⟨hu,hC,hI⟩
      obtain ⟨v,l,hl,ev,hCv,hIv⟩ := hstep j hj u hu hC hI
      obtain ⟨w,ew,hw⟩ := columnScanAdvance_correct P v ev.safe_end
      refine ⟨w,l+2,by omega,ev.seq ew,ew.safe_end,?_⟩
      rw [hw]
      exact ⟨hCv.advance,hIv⟩)
  change k ≤ m*(B+5)+2 at hk
  refine ⟨t,2+k,by omega,?_,hcursor,hI⟩
  exact .seq (.seq e1 (.seq e2 (.skip h2))) he

/-- The two matrix row starts and dimensions at a voter boundary. -/
structure VoterCursor (start : RAM.Memory ℚ) (n m i : ℕ) (s : RAM.Memory ℚ) : Prop where
  height : s.index Address.voters = n
  width : s.index Address.candidates = m
  row : s.index Address.row = i
  utility : s.index Address.utilityRow = start.index Address.utilityBase + i*m
  amount : s.index Address.amountRow = start.index Address.amountBase + i*m

def voterScanStart (s : RAM.Memory ℚ) : RAM.Memory ℚ :=
  ((s.putIndex Address.utilityRow (s.index Address.utilityBase)).putIndex
    Address.amountRow (s.index Address.amountBase)).putIndex Address.row 0

/-- A row seek overwrites its internal counter with the row width. -/
def voterScanAdvance (s : RAM.Memory ℚ) (m : ℕ) : RAM.Memory ℚ :=
  (((s.putIndex Address.utilityRow (s.index Address.utilityRow+m)).putIndex
    Address.amountRow (s.index Address.amountRow+m)).putIndex
      Address.offsetCounter m).putIndex Address.row (s.index Address.row+1)

private theorem memory_eq_of {u v : RAM.Memory ℚ}
    (hd : u.data = v.data) (hi : u.index = v.index) : u = v := by
  cases u
  cases v
  simp_all

private theorem voterScanAdvance_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ)
    (hs : s.AllData P) (hm : s.index Address.candidates = m) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P)
      (.seq (moveIndexByRow Address.utilityRow) (moveIndexByRow Address.amountRow)) s
      ((4*m+3)+(4*m+3)) t ∧
      t.putIndex Address.row (t.index Address.row+1) = voterScanAdvance s m := by
  obtain ⟨u,eu,hdataU,_,hutil,hframeU⟩ := RAM.seekBlock_correct P s
    Address.utilityRow Address.utilityRow Address.offsetCounter Address.candidates m
    (by decide) (by decide) (by decide) hm hs
  have hmu := (hframeU Address.candidates (by decide) (by decide)).trans hm
  obtain ⟨t,et,hdataT,hctr,hamount,hframeT⟩ := RAM.seekBlock_correct P u
    Address.amountRow Address.amountRow Address.offsetCounter Address.candidates m
    (by decide) (by decide) (by decide) hmu eu.safe_end
  refine ⟨t,eu.seq et,?_⟩
  have hRow : t.index Address.row = s.index Address.row :=
    (hframeT _ (by decide) (by decide)).trans (hframeU _ (by decide) (by decide))
  have hAmount : t.index Address.amountRow = s.index Address.amountRow+m := by
    rw [hamount,hframeU _ (by decide) (by decide)]
  have hUtility : t.index Address.utilityRow = s.index Address.utilityRow+m :=
    (hframeT _ (by decide) (by decide)).trans hutil
  apply memory_eq_of
  · exact hdataT.trans hdataU
  · funext a
    by_cases hrow : a = Address.row
    · subst a
      simp [voterScanAdvance,hRow]
    by_cases hcounter : a = Address.offsetCounter
    · subst a
      simp [voterScanAdvance,hctr]
    by_cases hpay : a = Address.amountRow
    · subst a
      simp [voterScanAdvance,hAmount]
    by_cases hutil' : a = Address.utilityRow
    · subst a
      simp [voterScanAdvance,hUtility]
    rw [RAM.Memory.putIndex_ne _ hrow, hframeT a hcounter hpay, hframeU a hcounter hutil']
    simp [voterScanAdvance,hrow,hcounter,hpay,hutil']

private theorem VoterCursor.advance {s t : RAM.Memory ℚ} {n m i : ℕ}
    (h : VoterCursor s n m i t) : VoterCursor s n m (i+1) (voterScanAdvance t m) := by
  constructor <;> simp [voterScanAdvance,h.height,h.width,h.row,h.utility,h.amount,
    Nat.add_mul,Nat.add_assoc]

/-- Run a callback on each voter's utility and amount rows, advancing the row
starts with the upstream counted pointer seek. -/
theorem forVoters_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (n m B : ℕ)
    (body : RAM.Block) (I : ℕ → RAM.Memory ℚ → Prop)
    (hs : s.AllData P) (hn : s.index Address.voters = n) (hm : s.index Address.candidates = m)
    (hinit : I 0 (voterScanStart s))
    (hstep : ∀ i < n, ∀ t, t.AllData P → VoterCursor s n m i t → I i t →
      ∃ v k, k ≤ B ∧ RAM.Block.Eval (RAM.Memory.AllData P) body t k v ∧
        VoterCursor s n m i v ∧ I (i+1) (voterScanAdvance v m)) :
    ∃ t k, k ≤ n*(B+8*m+9)+4 ∧ RAM.Block.Eval (RAM.Memory.AllData P) (forVoters body) s k t ∧
      VoterCursor s n m n t ∧ I n t := by
  let s1 := s.putIndex Address.utilityRow (s.index Address.utilityBase)
  let s2 := s1.putIndex Address.amountRow (s.index Address.amountBase)
  have h1 : s1.AllData P := hs
  have h2 : s2.AllData P := hs
  have e1 := RAM.Block.Eval.op_addrCopy s Address.utilityRow Address.utilityBase hs h1
  have hs1 : s1.index Address.amountBase = s.index Address.amountBase := by simp [s1]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy Address.amountRow Address.amountBase)) s1 1 s2 := by
    simpa only [hs1] using RAM.Block.Eval.op_addrCopy s1 Address.amountRow Address.amountBase h1
      (show (s1.putIndex Address.amountRow (s1.index Address.amountBase)).AllData P from h1)
  let J (i : ℕ) (t : RAM.Memory ℚ) : Prop := t.AllData P ∧ VoterCursor s n m i t ∧ I i t
  have hst : J 0 (s2.putIndex Address.row 0) := by
    refine ⟨h2,?_ ,hinit⟩
    constructor <;> simp [s2,s1,hm,hn]
  obtain ⟨t,k,hk,he,_,hcursor,hI⟩ := RAM.Block.Eval.forRange_invariant
    (body := .seq body (.seq (moveIndexByRow Address.utilityRow) (moveIndexByRow Address.amountRow)))
    Address.row Address.voters n (B+(4*m+3)+(4*m+3)) J
    s2 h2 hst (fun _ _ ⟨hu,hC,_⟩ => ⟨hu,hC.row,hC.height⟩) (by
      intro i hi u ⟨hu,hC,hI⟩
      obtain ⟨v,l,hl,ev,hCv,hIv⟩ := hstep i hi u hu hC hI
      obtain ⟨w,ew,hw⟩ := voterScanAdvance_correct P v m ev.safe_end hCv.width
      refine ⟨w,l+((4*m+3)+(4*m+3)),by omega,ev.seq ew,ew.safe_end,?_⟩
      rw [hw]
      exact ⟨hCv.advance,hIv⟩)
  change k ≤ n*(B+(4*m+3)+(4*m+3)+3)+2 at hk
  have hEq : B+(4*m+3)+(4*m+3)+3 = B+8*m+9 := by omega
  rw [hEq] at hk
  refine ⟨t,2+k,by omega,?_,hcursor,hI⟩
  exact .seq (.seq e1 (.seq e2 (.skip h2))) he


/-- The ordinary row scan only uses these scratch scalars. -/
def ordinaryScratch (a : ℕ) : Prop :=
  a = Scalar.mask ∨ a = Scalar.amount ∨ a = Scalar.paid ∨ a = Scalar.utility ∨
    a = Scalar.favorite ∨ a = Scalar.temporary ∨ a = Scalar.ratio

theorem ordinaryRowEntry_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hz : s.data Scalar.zero = 0)
    (hp : 106 < s.index Address.amountPointer) (hu : 106 < s.index Address.utilityPointer)
    (hadd : 0 < s.data (s.index Address.scanSelected) →
      P (s.data Scalar.paid + s.data (s.index Address.amountPointer))) :
    ∃ t k, k ≤ 6 ∧ RAM.Block.Eval (RAM.Memory.AllData P) ordinaryRowEntry s k t ∧
      t.index = s.index ∧
      t.data Scalar.paid =
        (if 0 < s.data (s.index Address.scanSelected) then
          s.data Scalar.paid + s.data (s.index Address.amountPointer) else s.data Scalar.paid) ∧
      t.data Scalar.favorite =
        (if 0 < s.data (s.index Address.scanSelected) then s.data Scalar.favorite
          else max (s.data Scalar.favorite) (s.data (s.index Address.utilityPointer))) ∧
      ∀ a, ¬ ordinaryScratch a → t.data a = s.data a := by
  let mask := s.data (s.index Address.scanSelected)
  let s1 := s.putData Scalar.mask mask
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_load s Scalar.mask Address.scanSelected hs hs1
  have hz1 : s1.data Scalar.zero = 0 := by simp [s1,hz]
  have hm1 : s1.data Scalar.mask = mask := RAM.Memory.putData_same ..
  have hp1 : s1.data Scalar.paid = s.data Scalar.paid := by simp [s1]
  have hf1 : s1.data Scalar.favorite = s.data Scalar.favorite := by simp [s1]
  have hd1 (a : ℕ) (ha : ¬ ordinaryScratch a) : s1.data a = s.data a :=
    RAM.Memory.putData_ne _ (fun h => ha (Or.inl h)) _
  by_cases hm : 0 < mask
  · let p := s.data (s.index Address.amountPointer)
    let s2 := s1.putData Scalar.amount p
    let t := s2.putData Scalar.paid (s.data Scalar.paid+p)
    have hs2 : s2.AllData P := hs1.putData _ (hs _)
    have ht : t.AllData P := hs2.putData _ (hadd hm)
    have hpLoad : s1.data (s1.index Address.amountPointer) = p := by
      exact RAM.Memory.putData_ne _ (by change s.index Address.amountPointer ≠ 67; omega) _
    have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.load Scalar.amount Address.amountPointer)) s1 1 s2 := by
      have h : (s1.putData Scalar.amount (s1.data (s1.index Address.amountPointer))).AllData P := by
        rw [hpLoad]
        exact hs2
      simpa only [hpLoad] using RAM.Block.Eval.op_load s1 _ _ hs1 h
    have hsum : s2.data Scalar.paid + s2.data Scalar.amount = s.data Scalar.paid+p := by
      simp [s2,hp1]
    have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.add Scalar.paid Scalar.paid Scalar.amount)) s2 1 t := by
      have h : (s2.putData Scalar.paid (s2.data Scalar.paid + s2.data Scalar.amount)).AllData P := by
        rw [hsum]
        exact ht
      simpa only [hsum] using RAM.Block.Eval.op_add s2 _ _ _ hs2 h
    have hbranch : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test s1 = true := by
      simp [RAM.Cond.test,hz1,hm1,hm]
    refine ⟨t,5,by decide,e1.seq (.branchTrue hbranch (.seq e2 (.seq e3 (.skip ht)))),
      rfl, ?_, ?_, ?_⟩
    · exact (RAM.Memory.putData_same ..).trans ((ite_eq_left hm).symm)
    · have hm' : 0 < s.data (s.index Address.scanSelected) := hm
      rw [ite_eq_left hm']
      exact (RAM.Memory.putData_ne s2 (by decide : Scalar.favorite ≠ Scalar.paid) _).trans
          ((RAM.Memory.putData_ne s1 (by decide : Scalar.favorite ≠ Scalar.amount) _).trans hf1)
    · intro a ha
      exact (RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr (Or.inl h)))) _).trans
        ((RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inl h))) _).trans (hd1 a ha))
  · have hm' : ¬ 0 < s.data (s.index Address.scanSelected) := hm
    let u := s.data (s.index Address.utilityPointer)
    let s2 := s1.putData Scalar.utility u
    have hs2 : s2.AllData P := hs1.putData _ (hs _)
    have huLoad : s1.data (s1.index Address.utilityPointer) = u := by
      exact RAM.Memory.putData_ne _ (by change s.index Address.utilityPointer ≠ 67; omega) _
    have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.load Scalar.utility Address.utilityPointer)) s1 1 s2 := by
      have h : (s1.putData Scalar.utility (s1.data (s1.index Address.utilityPointer))).AllData P := by
        rw [huLoad]
        exact hs2
      simpa only [huLoad] using RAM.Block.Eval.op_load s1 _ _ hs1 h
    have hbranch : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test s1 = false := by
      simp [RAM.Cond.test,hz1,hm1,hm]
    have hu2 : s2.data Scalar.utility = u := RAM.Memory.putData_same ..
    have hf2 : s2.data Scalar.favorite = s.data Scalar.favorite := by simp [s2,hf1]
    have hp2 : s2.data Scalar.paid = s.data Scalar.paid := by simp [s2,hp1]
    have hd2 (a : ℕ) (ha : ¬ ordinaryScratch a) : s2.data a = s.data a :=
      (RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h))))) _).trans (hd1 a ha)
    by_cases hmax : s.data Scalar.favorite < u
    · let t := s2.putData Scalar.favorite u
      have ht : t.AllData P := hs2.putData _ (hs _)
      have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
          (.op (.copy Scalar.favorite Scalar.utility)) s2 1 t := by
        have h : (s2.putData Scalar.favorite (s2.data Scalar.utility)).AllData P := by
          rw [hu2]
          exact ht
        simpa only [hu2] using RAM.Block.Eval.op_copy s2 _ _ hs2 h
      have hb : (RAM.Cond.scalarLT Scalar.favorite Scalar.utility).test s2 = true := by
        simp [RAM.Cond.test,hf2,hu2,hmax]
      refine ⟨t,6,by decide,e1.seq (.branchFalse hbranch (e2.seq (.branchTrue hb e3))),
        rfl, ?_, ?_, ?_⟩
      · simpa only [ite_eq_right hm',hp2] using
          (RAM.Memory.putData_ne s2 (by decide : Scalar.paid ≠ Scalar.favorite) u)
      · simpa only [ite_eq_right hm',max_eq_right hmax.le,u] using
          (RAM.Memory.putData_same s2 Scalar.favorite u)
      · intro a ha
        exact (RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) _).trans
          (hd2 a ha)
    · have hb : (RAM.Cond.scalarLT Scalar.favorite Scalar.utility).test s2 = false := by
        simp [RAM.Cond.test,hf2,hu2,hmax]
      refine ⟨s2,4,by decide,e1.seq (.branchFalse hbranch (e2.seq (.branchFalse hb (.skip hs2)))),
        rfl, ?_, ?_, hd2⟩
      · simpa only [ite_eq_right hm'] using hp2
      · simpa only [ite_eq_right hm',max_eq_left (le_of_not_gt hmax),u] using hf2

def ordinaryScanIndex (a : ℕ) : Prop :=
  a = Address.utilityPointer ∨ a = Address.amountPointer ∨ a = Address.scanSelected ∨ a = Address.rowCounter

def ordinarySelectedAt (s : RAM.Memory ℚ) (c : ℕ) : Prop :=
  0 < s.data (s.index Address.selectedBase+c)
instance (s : RAM.Memory ℚ) (c : ℕ) : Decidable (ordinarySelectedAt s c) :=
  inferInstanceAs (Decidable (0 < s.data (s.index Address.selectedBase+c)))

def ordinaryPaidPrefix (s : RAM.Memory ℚ) (j : ℕ) : ℚ :=
  ∑ c ∈ Finset.range j, if ordinarySelectedAt s c then s.data (s.index Address.amountRow+c) else 0

def ordinaryFavoritePrefix (s : RAM.Memory ℚ) : ℕ → ℚ
  | 0 => s.data Scalar.phantom
  | j+1 =>
    if ordinarySelectedAt s j then ordinaryFavoritePrefix s j
    else max (ordinaryFavoritePrefix s j) (s.data (s.index Address.utilityRow+j))

private theorem ordinaryFavoritePrefix_pos {s : RAM.Memory ℚ}
    (h : 0 < s.data Scalar.phantom) (j : ℕ) : 0 < ordinaryFavoritePrefix s j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [ordinaryFavoritePrefix]
    split
    · exact ih
    · exact ih.trans_le (le_max_left ..)

private theorem ordinaryScratch_above {a : ℕ} (ha : 106 < a) : ¬ ordinaryScratch a := by
  simp only [ordinaryScratch, Scalar.mask, Scalar.amount, Scalar.paid, Scalar.utility,
    Scalar.favorite, Scalar.temporary, Scalar.ratio]
  omega

private theorem ordinaryScanIndex_eq {a : ℕ} (ha : ¬ ordinaryScanIndex a) :
    a ≠ Address.utilityPointer ∧ a ≠ Address.amountPointer ∧ a ≠ Address.scanSelected ∧
      a ≠ Address.rowCounter := by
  simpa only [ordinaryScanIndex,not_or] using ha

private structure OrdinaryRowAt (s : RAM.Memory ℚ) (j : ℕ) (t : RAM.Memory ℚ) : Prop where
  paid : t.data Scalar.paid = ordinaryPaidPrefix s j
  favorite : t.data Scalar.favorite = ordinaryFavoritePrefix s j
  dataFrame : ∀ a, ¬ ordinaryScratch a → t.data a = s.data a
  indexFrame : ∀ a, ¬ ordinaryScanIndex a → t.index a = s.index a

/-- Read the stored row's paid amount and ordinary reserve. The exact
evaluation supplies the output rate and keeps every matrix entry intact. -/
theorem ordinaryRowRate_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ)
    (hs : s.AllData P) (hm : s.index Address.candidates = m)
    (hz : s.data Scalar.zero = 0) (hone : s.data Scalar.one = 1)
    (hphantom : 0 < s.data Scalar.phantom) (hP0 : P 0)
    (hU : 106 < s.index Address.utilityRow) (hPay : 106 < s.index Address.amountRow)
    (hSelect : 106 < s.index Address.selectedBase)
    (hSums : ∀ j ≤ m, P (ordinaryPaidPrefix s j))
    (hrem : P (1 - ordinaryPaidPrefix s m))
    (hresult : P ((1 - ordinaryPaidPrefix s m) / ordinaryFavoritePrefix s m)) :
    ∃ t k, k ≤ 12*m+9 ∧ RAM.Block.Eval (RAM.Memory.AllData P) ordinaryRowRate s k t ∧
      t.data Scalar.paid = ordinaryPaidPrefix s m ∧
      t.data Scalar.favorite = ordinaryFavoritePrefix s m ∧
      t.data Scalar.ratio = (1 - ordinaryPaidPrefix s m) / ordinaryFavoritePrefix s m ∧
      (∀ a, ¬ ordinaryScratch a → t.data a = s.data a) ∧
      ∀ a, ¬ ordinaryScanIndex a → t.index a = s.index a := by
  let s1 := s.putData Scalar.favorite (s.data Scalar.phantom)
  let s2 := s1.putData Scalar.paid 0
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have hs2 : s2.AllData P := hs1.putData _ hP0
  have e1 := RAM.Block.Eval.op_copy s Scalar.favorite Scalar.phantom hs hs1
  have e2 := RAM.Block.Eval.op_const s1 Scalar.paid 0 hs1 hs2
  let I (j : ℕ) (t : RAM.Memory ℚ) := OrdinaryRowAt s j t
  have hstart : I 0 (rowScanStart s2) := by
    constructor
    · simp [rowScanStart, s2, s1, ordinaryPaidPrefix]
    · simp [rowScanStart, s2, s1, ordinaryFavoritePrefix]
    · intro a ha
      simp only [rowScanStart,s2,s1,RAM.Memory.putIndex_data]
      exact (RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr (Or.inl h)))) _).trans
        (RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) _)
    · intro a ha
      obtain ⟨h1,h2,h3,h4⟩ := ordinaryScanIndex_eq ha
      simp [rowScanStart,s2,s1,h1,h2,h3,h4]
  obtain ⟨w,k,hk,ew,_,hW⟩ := forRowValues_correct P s2 m 6 ordinaryRowEntry I hs2 hm hstart
    (by
      intro j hj u hu hcur hAt
      have hgetU : u.index Address.utilityPointer = s.index Address.utilityRow+j := hcur.utility
      have hgetA : u.index Address.amountPointer = s.index Address.amountRow+j := hcur.amount
      have hgetS : u.index Address.scanSelected = s.index Address.selectedBase+j := hcur.selected
      have huMax : 106 < u.index Address.utilityPointer := by rw [hgetU]; omega
      have hpMax : 106 < u.index Address.amountPointer := by rw [hgetA]; omega
      have hsMax : 106 < u.index Address.scanSelected := by rw [hgetS]; omega
      have hsel : 0 < u.data (u.index Address.scanSelected) ↔ ordinarySelectedAt s j := by
        rw [hAt.dataFrame _ (ordinaryScratch_above hsMax), hgetS]
        rfl
      have hpay : u.data (u.index Address.amountPointer) = s.data (s.index Address.amountRow+j) := by
        rw [hAt.dataFrame _ (ordinaryScratch_above hpMax), hgetA]
      have hutil : u.data (u.index Address.utilityPointer) = s.data (s.index Address.utilityRow+j) := by
        rw [hAt.dataFrame _ (ordinaryScratch_above huMax), hgetU]
      have hz' := (hAt.dataFrame Scalar.zero (by simp [ordinaryScratch])).trans hz
      have hadd : 0 < u.data (u.index Address.scanSelected) →
          P (u.data Scalar.paid + u.data (u.index Address.amountPointer)) := by
        intro h
        have h' := hsel.mp h
        rw [hAt.paid,hpay]
        have hsum := hSums (j+1) hj
        simp only [ordinaryPaidPrefix,Finset.sum_range_succ,ite_eq_left h'] at hsum
        exact hsum
      obtain ⟨v,l,hl,e,hi,hpaid,hfav,hframe⟩ := ordinaryRowEntry_correct P u hu hz' hpMax huMax hadd
      refine ⟨v,l,hl,e,?_,?_⟩
      · exact ⟨hi.symm ▸ hcur.width, hi.symm ▸ hcur.column, hi.symm ▸ hcur.utility,
          hi.symm ▸ hcur.amount, hi.symm ▸ hcur.selected⟩
      · constructor
        · change v.data Scalar.paid = _
          rw [hpaid]
          by_cases h : ordinarySelectedAt s j
          · simp [hsel.mpr h,h,ordinaryPaidPrefix,Finset.sum_range_succ,hAt.paid,hpay]
          · simp [show ¬ 0 < u.data (u.index Address.scanSelected) from mt hsel.mp h,
              h,ordinaryPaidPrefix,Finset.sum_range_succ,hAt.paid]
        · change v.data Scalar.favorite = _
          rw [hfav]
          simp only [ordinaryFavoritePrefix,hsel,hAt.favorite,hutil]
        · intro a ha
          exact (hframe a ha).trans (hAt.dataFrame a ha)
        · intro a ha
          obtain ⟨h1,h2,h3,h4⟩ := ordinaryScanIndex_eq ha
          simp only [rowScanAdvance, RAM.Memory.putIndex_ne _ h4, RAM.Memory.putIndex_ne _ h3,
            RAM.Memory.putIndex_ne _ h2, RAM.Memory.putIndex_ne _ h1, hi, hAt.indexFrame a ha])
  have hone' := (hW.dataFrame Scalar.one (by simp [ordinaryScratch])).trans hone
  let w1 := w.putData Scalar.temporary (1-ordinaryPaidPrefix s m)
  let t := w1.putData Scalar.ratio ((1-ordinaryPaidPrefix s m) / ordinaryFavoritePrefix s m)
  have hw := ew.safe_end
  have hw1 : w1.AllData P := hw.putData _ hrem
  have ht : t.AllData P := hw1.putData _ hresult
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.sub Scalar.temporary Scalar.one Scalar.paid)) w 1 w1 := by
    have h : (w.putData Scalar.temporary (w.data Scalar.one-w.data Scalar.paid)).AllData P := by
      rw [hone',hW.paid]
      exact hw1
    simpa only [hone',hW.paid] using RAM.Block.Eval.op_sub w _ _ _ hw h
  have hr1 : w1.data Scalar.temporary = 1-ordinaryPaidPrefix s m := RAM.Memory.putData_same ..
  have hf1 : w1.data Scalar.favorite = ordinaryFavoritePrefix s m := by simp [w1,hW.favorite]
  have e4 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.div Scalar.ratio Scalar.temporary Scalar.favorite)) w1 1 t := by
    have h : (w1.putData Scalar.ratio (w1.data Scalar.temporary/w1.data Scalar.favorite)).AllData P := by
      rw [hr1,hf1]
      exact ht
    have hne : w1.data Scalar.favorite ≠ 0 := hf1.symm ▸ (ordinaryFavoritePrefix_pos hphantom m).ne'
    simpa only [hr1,hf1] using RAM.Block.Eval.op_div w1 _ _ _ hne hw1 h
  change k ≤ m*12+5 at hk
  rw [Nat.mul_comm m 12] at hk
  refine ⟨t,2+(k+2),by omega,?_,?_,?_, RAM.Memory.putData_same ..,?_,?_⟩
  · exact .seq (.seq e1 (.seq e2 (.skip hs2))) (.seq ew (.seq e3 (.seq e4 (.skip ht))))
  · simp [t,w1,hW.paid]
  · simp [t,w1,hW.favorite]
  · intro a ha
    simp only [t, w1, RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr h))))))), RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl h))))))) ]
    exact hW.dataFrame a ha
  · intro a ha
    exact hW.indexFrame a ha


/-- The clipping subroutine uses disjoint address and scalar registers. -/
def rowClipMemory (s : RAM.Memory ℚ) : RAM.Memory ℚ :=
  ((s.putIndex ClipRAM.Address.utilityBase (s.index Address.utilityRow)).putIndex
    ClipRAM.Address.payBase (s.index Address.amountRow)).putIndex
      ClipRAM.Address.selectedBase (s.index Address.selectedBase)

private theorem rowClipMemory_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (hs : s.AllData P) :
    RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.addrCopy ClipRAM.Address.utilityBase Address.utilityRow,
        .addrCopy ClipRAM.Address.payBase Address.amountRow,
        .addrCopy ClipRAM.Address.selectedBase Address.selectedBase]) s 3 (rowClipMemory s) := by
  let s1 := s.putIndex ClipRAM.Address.utilityBase (s.index Address.utilityRow)
  let s2 := s1.putIndex ClipRAM.Address.payBase (s.index Address.amountRow)
  have hs1 : s1.AllData P := hs
  have hs2 : s2.AllData P := hs
  have ht : (rowClipMemory s).AllData P := hs
  have e1 := RAM.Block.Eval.op_addrCopy s ClipRAM.Address.utilityBase Address.utilityRow hs hs1
  have ha : s1.index Address.amountRow = s.index Address.amountRow := by simp [s1]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy ClipRAM.Address.payBase Address.amountRow)) s1 1 s2 := by
    simpa only [ha] using RAM.Block.Eval.op_addrCopy s1 ClipRAM.Address.payBase Address.amountRow hs1
      (show (s1.putIndex ClipRAM.Address.payBase (s1.index Address.amountRow)).AllData P from hs1)
  have hc : s2.index Address.selectedBase = s.index Address.selectedBase := by simp [s2,s1]
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy ClipRAM.Address.selectedBase Address.selectedBase)) s2 1 (rowClipMemory s) := by
    change RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy ClipRAM.Address.selectedBase Address.selectedBase)) s2 1
      (s2.putIndex ClipRAM.Address.selectedBase (s.index Address.selectedBase))
    simpa only [hc] using RAM.Block.Eval.op_addrCopy s2 ClipRAM.Address.selectedBase Address.selectedBase hs2
      (show (s2.putIndex ClipRAM.Address.selectedBase (s2.index Address.selectedBase)).AllData P from hs2)
  exact e1.seq (e2.seq (e3.seq (.skip ht)))

private theorem EncodedSearchState.readOnlyClip {n m : ℕ} {E : RationalElection n m}
    {q δ : ℚ} {S : RationalSearchState n m} {s t : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S s)
    (hd : ∀ a, 55 < a → t.data a = s.data a)
    (hi : ∀ a, a < 40 ∨ 50 < a → t.index a = s.index a) :
    EncodedSearchState E q δ S t := by
  have hbaseC : 55 < s.index Address.costBase := by rw [h.costBase]; unfold stagedInputBase; omega
  have hbaseU : 55 < s.index Address.utilityBase := by rw [h.utilityBase]; unfold stagedInputBase; omega
  have hbaseS : 55 < s.index Address.selectedBase := by rw [h.selectedBase]; unfold stagedInputBase; omega
  have hbaseP : 55 < s.index Address.amountBase := by rw [h.amountBase]; unfold stagedInputBase; omega
  refine ⟨(hi _ (Or.inl (by decide))).trans h.voters,
    (hi _ (Or.inl (by decide))).trans h.candidates,
    (hd _ (by decide)).trans h.votersScalar, (hd _ (by decide)).trans h.candidatesScalar,
    (hd _ (by decide)).trans h.budget, (hd _ (by decide)).trans h.rate,
    (hd _ (by decide)).trans h.gap, (hd _ (by decide)).trans h.halfGap,
    (hd _ (by decide)).trans h.phantom, (hd _ (by decide)).trans h.zero,
    (hd _ (by decide)).trans h.one, (hi _ (Or.inr (by decide))).trans h.costBase,
    (hi _ (Or.inr (by decide))).trans h.utilityBase, (hi _ (Or.inr (by decide))).trans h.selectedBase,
    (hi _ (Or.inr (by decide))).trans h.amountBase, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hi _ (Or.inr (by decide : 50 < Address.costBase)),hd _ (by omega)]
    exact h.costs c
  · intro i c
    rw [hi _ (Or.inr (by decide : 50 < Address.utilityBase)),hd _ (by omega)]
    exact h.utilities i c
  · intro c
    rw [hi _ (Or.inr (by decide : 50 < Address.selectedBase)),hd _ (by omega)]
    exact h.selected c
  · intro i c
    rw [hi _ (Or.inr (by decide : 50 < Address.amountBase)),hd _ (by omega)]
    exact h.amounts i c

/-- Read the current voter row, solve the clipping equation, and preserve
the full encoded election and search state. -/
theorem rowClip_correct {n m : ℕ} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ) (i : Fin n)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hu : s.index Address.utilityRow = s.index Address.utilityBase+i.val*m)
    (hp : s.index Address.amountRow = s.index Address.amountBase+i.val*m)
    (ht : 0 < s.data ClipRAM.Scalar.reserve)
    (hA : ClipRAM.ClipArithmetic P (rowClipMemory s) m) :
    ∃ t k, k ≤ m*(16*m+23)+15 ∧ RAM.Block.Eval (RAM.Memory.AllData P) rowClip s k t ∧
      t.data ClipRAM.Scalar.result =
        rationalClipScanRate S.selected (E.utility i) (S.amount i) (s.data ClipRAM.Scalar.reserve) ∧
      EncodedSearchState E q δ S t ∧
      (∀ a, 55 < a → t.data a = s.data a) ∧
      ∀ a, a < 40 ∨ 50 < a → t.index a = s.index a := by
  let z := rowClipMemory s
  have hbaseU : 55 < s.index Address.utilityBase := by rw [hS.utilityBase]; unfold stagedInputBase; omega
  have hbaseS : 55 < s.index Address.selectedBase := by rw [hS.selectedBase]; unfold stagedInputBase; omega
  have hbaseP : 55 < s.index Address.amountBase := by rw [hS.amountBase]; unfold stagedInputBase; omega
  have hzu : z.index ClipRAM.Address.utilityBase = s.index Address.utilityRow := by simp [z,rowClipMemory]
  have hzp : z.index ClipRAM.Address.payBase = s.index Address.amountRow := by simp [z,rowClipMemory]
  have hzs : z.index ClipRAM.Address.selectedBase = s.index Address.selectedBase := by simp [z,rowClipMemory]
  have hm : z.index ClipRAM.Address.count = m := by simpa [z,rowClipMemory] using hS.candidates
  have hrow : ClipRAM.EncodedRow z S.selected (E.utility i) (S.amount i) := by
    constructor
    · intro c
      unfold ClipRAM.rowUtility
      rw [hzu,hu]
      exact hS.utilities i c
    · intro c
      unfold ClipRAM.rowPayment
      rw [hzp,hp]
      exact hS.amounts i c
    · intro c
      unfold ClipRAM.rowSelected
      rw [hzs,show z.data = s.data from rfl,hS.selected]
      by_cases h : c ∈ S.selected <;> simp [h]
  have ez := rowClipMemory_correct P s hs
  obtain ⟨t,k,hk,ev,hr,hd,hi⟩ := ClipRAM.clipBlock_correct P z m hs hm
    (by rw [hzu,hu]; omega) (by rw [hzp,hp]; omega) (by rw [hzs]; exact hbaseS) ht hA
  have hData (a : ℕ) (ha : 55 < a) : t.data a = s.data a := hd a ha
  have hIndex (a : ℕ) (ha : a < 40 ∨ 50 < a) : t.index a = s.index a := by
    rw [hi a (ha.imp (fun h => by omega) id)]
    exact (RAM.Memory.putIndex_ne _ (by change a ≠ 42; omega) _).trans
      ((RAM.Memory.putIndex_ne _ (by change a ≠ 41; omega) _).trans
        (RAM.Memory.putIndex_ne _ (by change a ≠ 40; omega) _))
  exact ⟨t,3+k,by omega,.seq ez ev,hr.trans (hrow.rate (E.utility_nonneg i)),
    hS.readOnlyClip hData hIndex,hData,hIndex⟩

/-- Position the payment and utility pointers at the target column of a voter row. -/
theorem rowTargetPointers_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (target : ℕ)
    (hs : s.AllData P) (hTarget : s.index Address.targetOffset = target) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) rowTargetPointers s (8*target+6) t ∧
      t.index Address.utilityTarget = s.index Address.utilityRow + target ∧
      t.index Address.amountTarget = s.index Address.amountRow + target ∧ t.data = s.data ∧
      ∀ a, a ≠ Address.utilityTarget → a ≠ Address.amountTarget → a ≠ Address.offsetCounter →
        t.index a = s.index a := by
  obtain ⟨v,ev,hV,_,hu,hFrameV⟩ := RAM.seekBlock_correct P s
    Address.utilityRow Address.utilityTarget Address.offsetCounter Address.targetOffset target
    (by decide) (by decide) (by decide) hTarget hs
  have hv := (hFrameV _ (by decide) (by decide)).trans hTarget
  obtain ⟨t,et,hT,_,hp,hFrameT⟩ := RAM.seekBlock_correct P v
    Address.amountRow Address.amountTarget Address.offsetCounter Address.targetOffset target
    (by decide) (by decide) (by decide) hv ev.safe_end
  have hsteps : (4*target+3)+(4*target+3) = 8*target+6 := by omega
  refine ⟨t, ?_, (hFrameT _ (by decide) (by decide)).trans hu, ?_, hT.trans hV, ?_⟩
  · rw [← hsteps]
    exact ev.seq et
  · rw [hp,hFrameV _ (by decide) (by decide)]
  · intro a hU hA hC
    exact (hFrameT a hC hA).trans (hFrameV a hC hU)


private theorem finRange_foldl_val {α : Type} (F : α → ℕ → α) (a : α) (m : ℕ) :
    (List.finRange m).foldl (fun x c => F x c.val) a =
      (List.range m).foldl F a := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.finRange_succ_last,List.range_succ,List.foldl_map,ih]

private theorem foldl_congr_on {α β : Type} (xs : List α) (F G : β → α → β)
    (h : ∀ x ∈ xs, ∀ t, F t x = G t x) (a : β) :
    xs.foldl F a = xs.foldl G a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    apply ih
    intro y hy t
    exact h y (List.mem_cons_of_mem _ hy) t

theorem EncodedSearchState.ordinaryPaid {n m : ℕ} {E : RationalElection n m}
    {q δ : ℚ} {S : RationalSearchState n m} {s : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S s) (i : Fin n)
    (hp : s.index Address.amountRow = s.index Address.amountBase+i.val*m) :
    ordinaryPaidPrefix s m = ∑ c ∈ S.selected, S.amount i c := by
  unfold ordinaryPaidPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  have hterm (c : Fin m) : ordinarySelectedAt s c.val ↔ c ∈ S.selected := by
    unfold ordinarySelectedAt
    rw [h.selected]
    by_cases hc : c ∈ S.selected <;> simp [hc]
  simp only [hterm,hp,h.amounts]
  rw [← Finset.sum_filter]
  congr 1
  ext c
  simp

theorem EncodedSearchState.ordinaryFavorite {n m : ℕ} {E : RationalElection n m}
    {q δ : ℚ} {S : RationalSearchState n m} {s : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S s) (i : Fin n)
    (hu : s.index Address.utilityRow = s.index Address.utilityBase+i.val*m) :
    ordinaryFavoritePrefix s m = E.reserveSize S.selected i := by
  let step (x : ℚ) (c : ℕ) :=
    if ordinarySelectedAt s c then x else max x (s.data (s.index Address.utilityRow+c))
  have hfold (j : ℕ) : ordinaryFavoritePrefix s j = (List.range j).foldl step (s.data Scalar.phantom) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [ordinaryFavoritePrefix,List.range_succ,List.foldl_append,← ih]
      rfl
  rw [hfold,← finRange_foldl_val,h.phantom]
  unfold RationalElection.reserveSize
  apply foldl_congr_on
  intro c _ x
  have hterm : ordinarySelectedAt s c.val ↔ c ∈ S.selected := by
    unfold ordinarySelectedAt
    rw [h.selected]
    by_cases hc : c ∈ S.selected <;> simp [hc]
  simp [step,hterm,hu,h.utilities]

private theorem ordinaryUnspentRate_ne_zero {n m : ℕ} (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) : 0 < E.reserveSize S.selected i := by
  exact_mod_cast ((rationalPhantom_isPhantom E).1.trans_le
    (show (E.phantom : ℝ) ≤ (E.reserveSize S.selected i : ℝ) by
      rw [rationalReserve_eq]
      exact le_max_right _ _))

/-- Compute the ordinary offer of one voter to the target column. -/
theorem ordinaryTargetOffer_correct {n m : ℕ} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (i : Fin n) (c : Fin m) (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hu : s.index Address.utilityRow = s.index Address.utilityBase+i.val*m)
    (hp : s.index Address.amountRow = s.index Address.amountBase+i.val*m)
    (hc : s.index Address.targetOffset = c.val)
    (hP0 : P 0) (hSums : ∀ j ≤ m, P (ordinaryPaidPrefix s j))
    (hrem : P (rationalUnspent S i)) (hdiv : P (rationalUnspent S i / E.reserveSize S.selected i))
    (hof : P (rationalOffer E S i c)) :
    ∃ t k, k ≤ 20*m+17 ∧ RAM.Block.Eval (RAM.Memory.AllData P) ordinaryTargetOffer s k t ∧
      t.data Scalar.offer = rationalOffer E S i c ∧
      t.index Address.amountTarget = s.index Address.amountBase+i.val*m+c.val ∧
      (∀ a, ¬ ordinaryScratch a → a ≠ Scalar.targetUtility → a ≠ Scalar.offer →
        t.data a = s.data a) ∧
      ∀ a, ¬ ordinaryScanIndex a → a ≠ Address.utilityTarget → a ≠ Address.amountTarget →
        a ≠ Address.offsetCounter → t.index a = s.index a := by
  have hp' : 106 < s.index Address.amountRow := by rw [hp,hS.amountBase]; unfold stagedInputBase; omega
  have hu' : 106 < s.index Address.utilityRow := by rw [hu,hS.utilityBase]; unfold stagedInputBase; omega
  have hsel' : 106 < s.index Address.selectedBase := hS.selectedBase_gt
  have hph : 0 < s.data Scalar.phantom := by
    rw [hS.phantom]
    exact_mod_cast (rationalPhantom_isPhantom E).1
  have hpaid := hS.ordinaryPaid i hp
  have hfav := hS.ordinaryFavorite i hu
  have hz : P (1 - ordinaryPaidPrefix s m) := by
    rw [hpaid]
    exact hrem
  have hh : P ((1 - ordinaryPaidPrefix s m) / ordinaryFavoritePrefix s m) := by
    rw [hpaid,hfav]
    exact hdiv
  obtain ⟨w,k,hk,ew,_,_,hwr,hwD,hwI⟩ := ordinaryRowRate_correct P s m hs hS.candidates
    hS.zero hS.one hph hP0 hu' hp' hsel' hSums hz hh
  have hwC : w.index Address.targetOffset = c.val := by
    rw [hwI _ (by simp [ordinaryScanIndex]), hc]
  obtain ⟨v,ev,hvU,hvA,hvD,hvI⟩ := rowTargetPointers_correct P w c.val ew.safe_end hwC
  have hRawU : v.index Address.utilityTarget = s.index Address.utilityBase+i.val*m+c.val := by
    rw [hvU,hwI _ (by simp [ordinaryScanIndex]),hu]
  have hRawA : v.index Address.amountTarget = s.index Address.amountBase+i.val*m+c.val := by
    rw [hvA,hwI _ (by simp [ordinaryScanIndex]),hp]
  have hvU' : 106 < v.index Address.utilityTarget := by
    rw [hvU, hwI _ (by simp [ordinaryScanIndex])]
    omega
  have hUtility : v.data (v.index Address.utilityTarget) = E.utility i c := by
    rw [hvD,hwD _ (ordinaryScratch_above hvU'),hRawU]
    exact hS.utilities i c
  have hRate : v.data Scalar.ratio = rationalUnspent S i / E.reserveSize S.selected i := by
    rw [hvD,hwr,hpaid,hfav]
    rfl
  let v1 := v.putData Scalar.targetUtility (v.data (v.index Address.utilityTarget))
  let t := v1.putData Scalar.offer (rationalOffer E S i c)
  have hv := ev.safe_end
  have hv1 : v1.AllData P := hv.putData _ (hv _)
  have ht : t.AllData P := hv1.putData _ hof
  have e1 := RAM.Block.Eval.op_load v Scalar.targetUtility Address.utilityTarget hv hv1
  have hprod : v1.data Scalar.targetUtility * v1.data Scalar.ratio = rationalOffer E S i c := by
    rw [RAM.Memory.putData_same, hUtility,
      RAM.Memory.putData_ne _ (by decide : Scalar.ratio ≠ Scalar.targetUtility), hRate]
    simp only [rationalOffer,mul_div_assoc]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.offer Scalar.targetUtility Scalar.ratio)) v1 1 t := by
    have h : (v1.putData Scalar.offer (v1.data Scalar.targetUtility*v1.data Scalar.ratio)).AllData P := by
      rw [hprod]
      exact ht
    simpa only [hprod] using RAM.Block.Eval.op_mul v1 _ _ _ hv1 h
  have hCm : c.val < m := c.isLt
  refine ⟨t,k+(8*c.val+6+2),by omega,?_,RAM.Memory.putData_same ..,hRawA,?_,?_⟩
  · exact ew.seq (ev.seq (e1.seq (e2.seq (.skip ht))))
  · intro a ha hU hO
    simp only [t,v1,RAM.Memory.putData_ne _ hO,RAM.Memory.putData_ne _ hU,hvD,hwD a ha]
  · intro a ha hU hP hOff
    exact (hvI a hU hP hOff).trans (hwI a ha)

/-- The scalar registers reserved for the main-loop input and matrix data. -/
def encodedScalars (a : ℕ) : Prop :=
  a ∈ ([Scalar.zero,Scalar.one,Scalar.voters,Scalar.candidates,Scalar.budget,
    Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] : List ℕ) ∨ 106 < a

/-- The address registers reserved for the main-loop input. -/
def encodedPointers (a : ℕ) : Prop :=
  a ∈ ([Address.voters,Address.candidates,Address.costBase,Address.utilityBase,
    Address.selectedBase,Address.amountBase] : List ℕ)

theorem EncodedSearchState.frame {n m : ℕ} {E : RationalElection n m}
    {q δ : ℚ} {S : RationalSearchState n m} {s t : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S s)
    (hd : ∀ a, encodedScalars a → t.data a = s.data a)
    (hi : ∀ a, encodedPointers a → t.index a = s.index a) :
    EncodedSearchState E q δ S t := by
  have hbaseC : 106 < s.index Address.costBase := by rw [h.costBase]; unfold stagedInputBase; omega
  have hbaseU : 106 < s.index Address.utilityBase := by rw [h.utilityBase]; unfold stagedInputBase; omega
  have hbaseS := h.selectedBase_gt
  have hbaseP : 106 < s.index Address.amountBase := by rw [h.amountBase]; unfold stagedInputBase; omega
  refine ⟨(hi _ (by simp [encodedPointers])).trans h.voters,
    (hi _ (by simp [encodedPointers])).trans h.candidates,
    (hd _ (by simp [encodedScalars])).trans h.votersScalar,
    (hd _ (by simp [encodedScalars])).trans h.candidatesScalar,
    (hd _ (by simp [encodedScalars])).trans h.budget, (hd _ (by simp [encodedScalars])).trans h.rate,
    (hd _ (by simp [encodedScalars])).trans h.gap, (hd _ (by simp [encodedScalars])).trans h.halfGap,
    (hd _ (by simp [encodedScalars])).trans h.phantom, (hd _ (by simp [encodedScalars])).trans h.zero,
    (hd _ (by simp [encodedScalars])).trans h.one, (hi _ (by simp [encodedPointers])).trans h.costBase,
    (hi _ (by simp [encodedPointers])).trans h.utilityBase,
    (hi _ (by simp [encodedPointers])).trans h.selectedBase,
    (hi _ (by simp [encodedPointers])).trans h.amountBase, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hi Address.costBase (by simp [encodedPointers]),hd _ (Or.inr (by omega))]
    exact h.costs c
  · intro i c
    rw [hi Address.utilityBase (by simp [encodedPointers]),hd _ (Or.inr (by omega))]
    exact h.utilities i c
  · intro c
    rw [hi Address.selectedBase (by simp [encodedPointers]),hd _ (Or.inr (by omega))]
    exact h.selected c
  · intro i c
    rw [hi Address.amountBase (by simp [encodedPointers]),hd _ (Or.inr (by omega))]
    exact h.amounts i c

/-- The ordinary payment partial sum with its physical array addresses erased. -/
def ordinaryPaidPrefixOf {n m : ℕ} (S : RationalSearchState n m) (i : Fin n) (j : ℕ) : ℚ :=
  ∑ d ∈ Finset.range j, if h : d < m then
    (if ⟨d,h⟩ ∈ S.selected then S.amount i ⟨d,h⟩ else 0) else 0

theorem EncodedSearchState.ordinaryPaid_prefix {n m : ℕ} {E : RationalElection n m}
    {q δ : ℚ} {S : RationalSearchState n m} {s : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S s) (i : Fin n)
    (hp : s.index Address.amountRow = s.index Address.amountBase+i.val*m) (j : ℕ)
    (hj : j ≤ m) : ordinaryPaidPrefix s j = ordinaryPaidPrefixOf S i j := by
  unfold ordinaryPaidPrefix ordinaryPaidPrefixOf
  apply Finset.sum_congr rfl
  intro d hd
  have hm : d < m := lt_of_lt_of_le (Finset.mem_range.mp hd) hj
  let c : Fin m := ⟨d,hm⟩
  have hs := h.selected c
  have hq := h.amounts i c
  change s.data (s.index Address.selectedBase+d) = _ at hs
  change s.data (s.index Address.amountBase+i.val*m+d) = _ at hq
  rw [dif_pos hm, hp, hq]
  have hcond : ordinarySelectedAt s d ↔ c ∈ S.selected := by
    unfold ordinarySelectedAt
    rw [hs]
    by_cases hc : c ∈ S.selected <;> simp [hc]
  simp only [hcond]
  rfl

private theorem mem_sum_ge (xs : List ℕ) {a : ℕ} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have h' := ih h
      simp only [List.sum_cons]
      omega

/-- The fixed program's address literals contribute only a constant to the
width bound; the execution can grow an index by at most one per instruction. -/
theorem program_trace_address_bits {n m : ℕ} (E : RationalElection n m) (steps size C d : ℕ)
    (tr : Fin (steps+1) → RAM.State ℚ) (htrace : RAM.Trace program E.ramStart steps tr)
    (hsize : n+m ≤ size) (hsteps : steps ≤ RAM.polyBound C d size) :
    ∀ j a, ((tr j).index a).log2 ≤
      RAM.polyBound ((program.map addressConstant).sum + C + 1) (max d 1) size := by
  let A := (program.map addressConstant).sum
  have hi (a : ℕ) : E.ramStart.index a ≤ n+m+A := by
    cases a with
    | zero =>
      change n ≤ n+m+A
      omega
    | succ a =>
      cases a with
      | zero =>
        change m ≤ n+m+A
        omega
      | succ a =>
        change 0 ≤ n+m+A
        omega
  have hc : ∀ i ∈ program, addressConstant i ≤ n+m+A := by
    intro i h
    have h' : addressConstant i ≤ A :=
      mem_sum_ge _ (List.mem_map_of_mem h)
    omega
  have hg := trace_index_growth program htrace (n+m+A) hi hc
  have hpow (e : ℕ) (he : e ≤ max d 1) : (size+1)^e ≤ (size+1)^(max d 1) :=
    Nat.pow_le_pow_right (by omega) he
  let K := (size+1)^(max d 1)
  have hK : size+1 ≤ K := by simpa only [pow_one] using hpow 1 (le_max_right d 1)
  have hC : steps ≤ C*K :=
    hsteps.trans (Nat.mul_le_mul_left C (hpow d (le_max_left d 1)))
  have hA : A ≤ A*K := by
    have hK1 : 1 ≤ K := by omega
    simpa only [mul_one] using Nat.mul_le_mul_left A hK1
  intro j a
  have hj : j.val ≤ steps := Nat.le_of_lt_succ j.isLt
  have hfinal : n+m+A+j.val ≤ (A+C+1)*K := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  exact (Nat.log2_le_self _).trans ((hg j a).trans hfinal)

/-- Exact values written by the fuel-initialization instructions. -/
def runFuelValues (n m b : ℕ) : List ℕ :=
  [4,
    4 * n,
    (4 * n) * b,
    ((4 * n) * b) * m,
    (((4 * n) * b) * m) * (((4 * n) * b) * m),
    ((((4 * n) * b) * m) * (((4 * n) * b) * m)) * m,
    (((((4 * n) * b) * m) * (((4 * n) * b) * m)) * m) + 1,
    8,
    8 * n,
    (8 * n) * m,
    ((8 * n) * m) * b,
    (((8 * n) * m) * b) * m,
    m + m,
    (m + m) + 1,
    8 * n,
    (8 * n) * ((m + m) + 1),
    ((8 * n) * ((m + m) + 1)) * b,
    (((8 * n) * ((m + m) + 1)) * b) * m,
    ((((8 * n) * ((m + m) + 1)) * b) * m) + m,
    (((((8 * n) * ((m + m) + 1)) * b) * m) + m) + 1]

set_option maxHeartbeats 2000000 in
/-- Initialize the exact pass, grid and outer fuels using only the integer
arithmetic already present in the fixed RAM program. -/
theorem runFuels_correct {n m : ℕ} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hS : EncodedSearchState E q δ S s)
    (hSafe : ∀ k ∈ runFuelValues n m E.budget, P (k : ℚ)) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) runFuels s 20 t ∧
      EncodedSearchState E q δ S t ∧
      t.data Scalar.passFuel = ((1 + (4*n*E.budget*m)^2*m : ℕ) : ℚ) ∧
      t.data Scalar.grid = ((8*n*m*E.budget*m : ℕ) : ℚ) ∧
      t.data Scalar.outerRemaining = ((1+8*n*(2*m+1)*E.budget*m+m : ℕ) : ℚ) := by
  let b := E.budget
  let s1 := s.putData Scalar.temporary ((4 : ℕ) : ℚ)
  have h1 : s1.AllData P := hs.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have e1 := RAM.Block.Eval.op_const s Scalar.temporary 4 hs h1
  let s2 := s1.putData Scalar.preparationGrid ((4 * n : ℕ) : ℚ)
  have h2 : s2.AllData P := h1.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val2 : s1.data Scalar.temporary * s1.data Scalar.voters = ((4 * n : ℕ) : ℚ) := by
    simp [s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.preparationGrid Scalar.temporary Scalar.voters)) s1 1 s2 := by
    have h : (s1.putData Scalar.preparationGrid (s1.data Scalar.temporary * s1.data Scalar.voters)).AllData P := by
      rw [val2]
      exact h2
    simpa only [val2] using RAM.Block.Eval.op_mul s1 _ _ _ h1 h
  let s3 := s2.putData Scalar.preparationGrid (((4 * n) * b : ℕ) : ℚ)
  have h3 : s3.AllData P := h2.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val3 : s2.data Scalar.preparationGrid * s2.data Scalar.budget = (((4 * n) * b : ℕ) : ℚ) := by
    simp [s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.preparationGrid Scalar.preparationGrid Scalar.budget)) s2 1 s3 := by
    have h : (s2.putData Scalar.preparationGrid (s2.data Scalar.preparationGrid * s2.data Scalar.budget)).AllData P := by
      rw [val3]
      exact h3
    simpa only [val3] using RAM.Block.Eval.op_mul s2 _ _ _ h2 h
  let s4 := s3.putData Scalar.preparationGrid ((((4 * n) * b) * m : ℕ) : ℚ)
  have h4 : s4.AllData P := h3.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val4 : s3.data Scalar.preparationGrid * s3.data Scalar.candidates = ((((4 * n) * b) * m : ℕ) : ℚ) := by
    simp [s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e4 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.preparationGrid Scalar.preparationGrid Scalar.candidates)) s3 1 s4 := by
    have h : (s3.putData Scalar.preparationGrid (s3.data Scalar.preparationGrid * s3.data Scalar.candidates)).AllData P := by
      rw [val4]
      exact h4
    simpa only [val4] using RAM.Block.Eval.op_mul s3 _ _ _ h3 h
  let s5 := s4.putData Scalar.passFuel (((((4 * n) * b) * m) * (((4 * n) * b) * m) : ℕ) : ℚ)
  have h5 : s5.AllData P := h4.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val5 : s4.data Scalar.preparationGrid * s4.data Scalar.preparationGrid = (((((4 * n) * b) * m) * (((4 * n) * b) * m) : ℕ) : ℚ) := by
    simp [s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e5 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.passFuel Scalar.preparationGrid Scalar.preparationGrid)) s4 1 s5 := by
    have h : (s4.putData Scalar.passFuel (s4.data Scalar.preparationGrid * s4.data Scalar.preparationGrid)).AllData P := by
      rw [val5]
      exact h5
    simpa only [val5] using RAM.Block.Eval.op_mul s4 _ _ _ h4 h
  let s6 := s5.putData Scalar.passFuel ((((((4 * n) * b) * m) * (((4 * n) * b) * m)) * m : ℕ) : ℚ)
  have h6 : s6.AllData P := h5.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val6 : s5.data Scalar.passFuel * s5.data Scalar.candidates = ((((((4 * n) * b) * m) * (((4 * n) * b) * m)) * m : ℕ) : ℚ) := by
    simp [s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e6 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.passFuel Scalar.passFuel Scalar.candidates)) s5 1 s6 := by
    have h : (s5.putData Scalar.passFuel (s5.data Scalar.passFuel * s5.data Scalar.candidates)).AllData P := by
      rw [val6]
      exact h6
    simpa only [val6] using RAM.Block.Eval.op_mul s5 _ _ _ h5 h
  let s7 := s6.putData Scalar.passFuel (((((((4 * n) * b) * m) * (((4 * n) * b) * m)) * m) + 1 : ℕ) : ℚ)
  have h7 : s7.AllData P := h6.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val7 : s6.data Scalar.passFuel + s6.data Scalar.one = (((((((4 * n) * b) * m) * (((4 * n) * b) * m)) * m) + 1 : ℕ) : ℚ) := by
    simp [s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e7 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.add Scalar.passFuel Scalar.passFuel Scalar.one)) s6 1 s7 := by
    have h : (s6.putData Scalar.passFuel (s6.data Scalar.passFuel + s6.data Scalar.one)).AllData P := by
      rw [val7]
      exact h7
    simpa only [val7] using RAM.Block.Eval.op_add s6 _ _ _ h6 h
  let s8 := s7.putData Scalar.temporary ((8 : ℕ) : ℚ)
  have h8 : s8.AllData P := h7.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have e8 := RAM.Block.Eval.op_const s7 Scalar.temporary 8 h7 h8
  let s9 := s8.putData Scalar.grid ((8 * n : ℕ) : ℚ)
  have h9 : s9.AllData P := h8.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val9 : s8.data Scalar.temporary * s8.data Scalar.voters = ((8 * n : ℕ) : ℚ) := by
    simp [s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e9 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.grid Scalar.temporary Scalar.voters)) s8 1 s9 := by
    have h : (s8.putData Scalar.grid (s8.data Scalar.temporary * s8.data Scalar.voters)).AllData P := by
      rw [val9]
      exact h9
    simpa only [val9] using RAM.Block.Eval.op_mul s8 _ _ _ h8 h
  let s10 := s9.putData Scalar.grid (((8 * n) * m : ℕ) : ℚ)
  have h10 : s10.AllData P := h9.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val10 : s9.data Scalar.grid * s9.data Scalar.candidates = (((8 * n) * m : ℕ) : ℚ) := by
    simp [s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e10 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.grid Scalar.grid Scalar.candidates)) s9 1 s10 := by
    have h : (s9.putData Scalar.grid (s9.data Scalar.grid * s9.data Scalar.candidates)).AllData P := by
      rw [val10]
      exact h10
    simpa only [val10] using RAM.Block.Eval.op_mul s9 _ _ _ h9 h
  let s11 := s10.putData Scalar.grid ((((8 * n) * m) * b : ℕ) : ℚ)
  have h11 : s11.AllData P := h10.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val11 : s10.data Scalar.grid * s10.data Scalar.budget = ((((8 * n) * m) * b : ℕ) : ℚ) := by
    simp [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e11 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.grid Scalar.grid Scalar.budget)) s10 1 s11 := by
    have h : (s10.putData Scalar.grid (s10.data Scalar.grid * s10.data Scalar.budget)).AllData P := by
      rw [val11]
      exact h11
    simpa only [val11] using RAM.Block.Eval.op_mul s10 _ _ _ h10 h
  let s12 := s11.putData Scalar.grid (((((8 * n) * m) * b) * m : ℕ) : ℚ)
  have h12 : s12.AllData P := h11.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val12 : s11.data Scalar.grid * s11.data Scalar.candidates = (((((8 * n) * m) * b) * m : ℕ) : ℚ) := by
    simp [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e12 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.grid Scalar.grid Scalar.candidates)) s11 1 s12 := by
    have h : (s11.putData Scalar.grid (s11.data Scalar.grid * s11.data Scalar.candidates)).AllData P := by
      rw [val12]
      exact h12
    simpa only [val12] using RAM.Block.Eval.op_mul s11 _ _ _ h11 h
  let s13 := s12.putData Scalar.denom ((m + m : ℕ) : ℚ)
  have h13 : s13.AllData P := h12.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val13 : s12.data Scalar.candidates + s12.data Scalar.candidates = ((m + m : ℕ) : ℚ) := by
    simp [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e13 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.add Scalar.denom Scalar.candidates Scalar.candidates)) s12 1 s13 := by
    have h : (s12.putData Scalar.denom (s12.data Scalar.candidates + s12.data Scalar.candidates)).AllData P := by
      rw [val13]
      exact h13
    simpa only [val13] using RAM.Block.Eval.op_add s12 _ _ _ h12 h
  let s14 := s13.putData Scalar.denom (((m + m) + 1 : ℕ) : ℚ)
  have h14 : s14.AllData P := h13.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val14 : s13.data Scalar.denom + s13.data Scalar.one = (((m + m) + 1 : ℕ) : ℚ) := by
    simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e14 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.add Scalar.denom Scalar.denom Scalar.one)) s13 1 s14 := by
    have h : (s13.putData Scalar.denom (s13.data Scalar.denom + s13.data Scalar.one)).AllData P := by
      rw [val14]
      exact h14
    simpa only [val14] using RAM.Block.Eval.op_add s13 _ _ _ h13 h
  let s15 := s14.putData Scalar.outerRemaining ((8 * n : ℕ) : ℚ)
  have h15 : s15.AllData P := h14.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val15 : s14.data Scalar.temporary * s14.data Scalar.voters = ((8 * n : ℕ) : ℚ) := by
    simp [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e15 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.outerRemaining Scalar.temporary Scalar.voters)) s14 1 s15 := by
    have h : (s14.putData Scalar.outerRemaining (s14.data Scalar.temporary * s14.data Scalar.voters)).AllData P := by
      rw [val15]
      exact h15
    simpa only [val15] using RAM.Block.Eval.op_mul s14 _ _ _ h14 h
  let s16 := s15.putData Scalar.outerRemaining (((8 * n) * ((m + m) + 1) : ℕ) : ℚ)
  have h16 : s16.AllData P := h15.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val16 : s15.data Scalar.outerRemaining * s15.data Scalar.denom = (((8 * n) * ((m + m) + 1) : ℕ) : ℚ) := by
    simp [s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e16 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.outerRemaining Scalar.outerRemaining Scalar.denom)) s15 1 s16 := by
    have h : (s15.putData Scalar.outerRemaining (s15.data Scalar.outerRemaining * s15.data Scalar.denom)).AllData P := by
      rw [val16]
      exact h16
    simpa only [val16] using RAM.Block.Eval.op_mul s15 _ _ _ h15 h
  let s17 := s16.putData Scalar.outerRemaining ((((8 * n) * ((m + m) + 1)) * b : ℕ) : ℚ)
  have h17 : s17.AllData P := h16.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val17 : s16.data Scalar.outerRemaining * s16.data Scalar.budget = ((((8 * n) * ((m + m) + 1)) * b : ℕ) : ℚ) := by
    simp [s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e17 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.outerRemaining Scalar.outerRemaining Scalar.budget)) s16 1 s17 := by
    have h : (s16.putData Scalar.outerRemaining (s16.data Scalar.outerRemaining * s16.data Scalar.budget)).AllData P := by
      rw [val17]
      exact h17
    simpa only [val17] using RAM.Block.Eval.op_mul s16 _ _ _ h16 h
  let s18 := s17.putData Scalar.outerRemaining (((((8 * n) * ((m + m) + 1)) * b) * m : ℕ) : ℚ)
  have h18 : s18.AllData P := h17.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val18 : s17.data Scalar.outerRemaining * s17.data Scalar.candidates = (((((8 * n) * ((m + m) + 1)) * b) * m : ℕ) : ℚ) := by
    simp [s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e18 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.outerRemaining Scalar.outerRemaining Scalar.candidates)) s17 1 s18 := by
    have h : (s17.putData Scalar.outerRemaining (s17.data Scalar.outerRemaining * s17.data Scalar.candidates)).AllData P := by
      rw [val18]
      exact h18
    simpa only [val18] using RAM.Block.Eval.op_mul s17 _ _ _ h17 h
  let s19 := s18.putData Scalar.outerRemaining ((((((8 * n) * ((m + m) + 1)) * b) * m) + m : ℕ) : ℚ)
  have h19 : s19.AllData P := h18.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val19 : s18.data Scalar.outerRemaining + s18.data Scalar.candidates = ((((((8 * n) * ((m + m) + 1)) * b) * m) + m : ℕ) : ℚ) := by
    simp [s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e19 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.add Scalar.outerRemaining Scalar.outerRemaining Scalar.candidates)) s18 1 s19 := by
    have h : (s18.putData Scalar.outerRemaining (s18.data Scalar.outerRemaining + s18.data Scalar.candidates)).AllData P := by
      rw [val19]
      exact h19
    simpa only [val19] using RAM.Block.Eval.op_add s18 _ _ _ h18 h
  let s20 := s19.putData Scalar.outerRemaining (((((((8 * n) * ((m + m) + 1)) * b) * m) + m) + 1 : ℕ) : ℚ)
  have h20 : s20.AllData P := h19.putData _ (hSafe _ (by simp [runFuelValues, b]))
  have val20 : s19.data Scalar.outerRemaining + s19.data Scalar.one = (((((((8 * n) * ((m + m) + 1)) * b) * m) + m) + 1 : ℕ) : ℚ) := by
    simp [s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1, b,hS.votersScalar,hS.candidatesScalar,hS.budget,hS.one,Nat.cast_mul,Nat.cast_add]
  have e20 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.add Scalar.outerRemaining Scalar.outerRemaining Scalar.one)) s19 1 s20 := by
    have h : (s19.putData Scalar.outerRemaining (s19.data Scalar.outerRemaining + s19.data Scalar.one)).AllData P := by
      rw [val20]
      exact h20
    simpa only [val20] using RAM.Block.Eval.op_add s19 _ _ _ h19 h
  have hFrame (a : ℕ) (ha : a ≠ Scalar.temporary ∧ a ≠ Scalar.preparationGrid ∧
      a ≠ Scalar.passFuel ∧ a ≠ Scalar.grid ∧ a ≠ Scalar.denom ∧ a ≠ Scalar.outerRemaining) :
      s20.data a = s.data a := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ha
    simp [s20,s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,h1,h2,h3,h4,h5,h6]
  have hAbove (a : ℕ) (ha : 106 < a) : s20.data a = s.data a := hFrame a
    ⟨by change a ≠ 90; omega, by change a ≠ 100; omega, by change a ≠ 101; omega,
      by change a ≠ 91; omega, by change a ≠ 68; omega, by change a ≠ 103; omega⟩
  have hC : 106 < s.index Address.costBase := by rw [hS.costBase]; unfold stagedInputBase; omega
  have hU : 106 < s.index Address.utilityBase := by rw [hS.utilityBase]; unfold stagedInputBase; omega
  have hW : 106 < s.index Address.selectedBase := hS.selectedBase_gt
  have hP : 106 < s.index Address.amountBase := by rw [hS.amountBase]; unfold stagedInputBase; omega
  have hOut : EncodedSearchState E q δ S s20 := by
    refine ⟨hS.voters, hS.candidates, (hFrame _ (by decide)).trans hS.votersScalar,
      (hFrame _ (by decide)).trans hS.candidatesScalar, (hFrame _ (by decide)).trans hS.budget,
      (hFrame _ (by decide)).trans hS.rate, (hFrame _ (by decide)).trans hS.gap,
      (hFrame _ (by decide)).trans hS.halfGap, (hFrame _ (by decide)).trans hS.phantom,
      (hFrame _ (by decide)).trans hS.zero, (hFrame _ (by decide)).trans hS.one,
      hS.costBase,hS.utilityBase,hS.selectedBase,hS.amountBase,?_,?_,?_,?_⟩
    · intro c
      change s20.data (s.index Address.costBase+c.val) = _
      exact (hAbove _ (by omega)).trans (hS.costs c)
    · intro i c
      change s20.data (s.index Address.utilityBase+i.val*m+c.val) = _
      exact (hAbove _ (by omega)).trans (hS.utilities i c)
    · intro c
      change s20.data (s.index Address.selectedBase+c.val) = _
      exact (hAbove _ (by omega)).trans (hS.selected c)
    · intro i c
      change s20.data (s.index Address.amountBase+i.val*m+c.val) = _
      exact (hAbove _ (by omega)).trans (hS.amounts i c)
  refine ⟨s20,(e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq (e19.seq (e20.seq (RAM.Block.Eval.skip h20))))))))))))))))))))),hOut,?_,?_,?_⟩
  all_goals
    simp [s20,s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,b]
    <;> push_cast
    <;> ring

def ordinaryOfferPrefix {n m : ℕ} (E : RationalElection n m) (S : RationalSearchState n m)
    (c : Fin m) (j : ℕ) : ℚ :=
  ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j), rationalOffer E S i c

private theorem ordinaryOfferPrefix_succ {n m : ℕ} (E : RationalElection n m)
    (S : RationalSearchState n m) (c : Fin m) {j : ℕ} (hj : j < n) :
    ordinaryOfferPrefix E S c (j+1) =
      ordinaryOfferPrefix E S c j + rationalOffer E S (⟨j,hj⟩ : Fin n) c := by
  let d : Fin n := ⟨j,hj⟩
  let T := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j)
  have hd : d ∉ T := by simp [d,T]
  have he : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j+1) = insert d T := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,T]
    have hI : i = d ↔ i.val = j := Fin.ext_iff
    rw [hI]
    omega
  unfold ordinaryOfferPrefix
  rw [he,Finset.sum_insert hd,add_comm]

def ordinaryTotalScratch (a : ℕ) : Prop :=
  ordinaryScratch a ∨ a = Scalar.targetUtility ∨ a = Scalar.offer ∨ a = Scalar.offerSum

def ordinaryTotalIndex (a : ℕ) : Prop :=
  ordinaryScanIndex a ∨ a = Address.utilityTarget ∨ a = Address.amountTarget ∨
    a = Address.offsetCounter ∨ a = Address.utilityRow ∨ a = Address.amountRow ∨ a = Address.row

private theorem encodedScalars_ordinaryTotal {a : ℕ} (h : encodedScalars a) :
    ¬ ordinaryTotalScratch a := by
  rcases h with hm | hlt
  · simp [encodedScalars,ordinaryTotalScratch,ordinaryScratch] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [ordinaryTotalScratch,ordinaryScratch, Scalar.mask,Scalar.amount,Scalar.paid,
      Scalar.utility,Scalar.favorite,Scalar.temporary,Scalar.ratio,Scalar.targetUtility,
      Scalar.offer,Scalar.offerSum]
    omega

private theorem encodedPointers_ordinaryTotal {a : ℕ} (h : encodedPointers a) :
    ¬ ordinaryTotalIndex a := by
  simp [encodedPointers,ordinaryTotalIndex,ordinaryScanIndex] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Sum every voter's ordinary offer for the chosen candidate. The scratch
frame also preserves the enclosing candidate scan and the eligibility cap. -/
theorem ordinaryTargetTotal_correct {n m : ℕ} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (c : Fin m) (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hc : s.index Address.targetOffset = c.val) (h0 : P 0)
    (hPaid : ∀ (i : Fin n) j, j ≤ m → P (ordinaryPaidPrefixOf S i j))
    (hOffer : ∀ i : Fin n, P (rationalUnspent S i) ∧
      P (rationalUnspent S i / E.reserveSize S.selected i) ∧ P (rationalOffer E S i c))
    (hTotal : ∀ j ≤ n, P (ordinaryOfferPrefix E S c j)) :
    ∃ t k, k ≤ n*(28*m+27)+5 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) ordinaryTargetTotal s k t ∧
      t.data Scalar.offerSum = (∑ i, rationalOffer E S i c) ∧
      EncodedSearchState E q δ S t ∧
      (∀ a, ¬ ordinaryTotalScratch a → t.data a = s.data a) ∧
      ∀ a, ¬ ordinaryTotalIndex a → t.index a = s.index a := by
  let s1 := s.putData Scalar.offerSum 0
  have hs1 : s1.AllData P := hs.putData _ h0
  have e1 := RAM.Block.Eval.op_const s Scalar.offerSum 0 hs hs1
  let I (j : ℕ) (t : RAM.Memory ℚ) :=
    (t.data Scalar.offerSum = ordinaryOfferPrefix E S c j) ∧
      (∀ a, ¬ ordinaryTotalScratch a → t.data a = s.data a) ∧
      ∀ a, ¬ ordinaryTotalIndex a → t.index a = s.index a
  have hI0 : I 0 (voterScanStart s1) := by
    refine ⟨?_,?_,?_⟩
    · simp [voterScanStart,s1,ordinaryOfferPrefix]
    · intro a ha
      exact RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr (Or.inr h)))) _
    · intro a ha
      have hN : a ≠ Address.utilityRow ∧ a ≠ Address.amountRow ∧ a ≠ Address.row :=
        ⟨fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))⟩
      simp [voterScanStart,s1,hN.1,hN.2.1,hN.2.2]
  obtain ⟨t,k,hk,et,_,hI⟩ := forVoters_correct P s1 n m (20*m+18)
    (.seq ordinaryTargetOffer (.op (.add Scalar.offerSum Scalar.offerSum Scalar.offer))) I
    hs1 hS.voters hS.candidates hI0 (by
      intro j hj u hu hC hI
      obtain ⟨hSum,hData,hIndex⟩ := hI
      let i : Fin n := ⟨j,hj⟩
      have hSu : EncodedSearchState E q δ S u := hS.frame
        (fun a ha => hData a (encodedScalars_ordinaryTotal ha))
        (fun a ha => hIndex a (encodedPointers_ordinaryTotal ha))
      have huRow : u.index Address.utilityRow = u.index Address.utilityBase+i.val*m := by
        rw [hC.utility,hIndex _ (by simp [ordinaryTotalIndex,ordinaryScanIndex])]
        rfl
      have hpRow : u.index Address.amountRow = u.index Address.amountBase+i.val*m := by
        rw [hC.amount,hIndex _ (by simp [ordinaryTotalIndex,ordinaryScanIndex])]
        rfl
      have hTarget := (hIndex Address.targetOffset (by simp [ordinaryTotalIndex,ordinaryScanIndex])).trans hc
      obtain ⟨v,l,hl,ev,hv,_,hvD,hvI⟩ := ordinaryTargetOffer_correct P u i c hSu hu huRow hpRow hTarget h0
        (fun r hr => (hSu.ordinaryPaid_prefix i hpRow r hr) ▸ hPaid i r hr)
        (hOffer i).1 (hOffer i).2.1 (hOffer i).2.2
      have hSumV : v.data Scalar.offerSum = u.data Scalar.offerSum :=
        hvD _ (by simp [ordinaryScratch]) (by decide) (by decide)
      let w := v.putData Scalar.offerSum (v.data Scalar.offerSum + v.data Scalar.offer)
      have hw : w.AllData P := ev.safe_end.putData _ (by
        rw [hSumV,hSum,hv,← ordinaryOfferPrefix_succ E S c hj]
        exact hTotal (j+1) hj)
      have ea := RAM.Block.Eval.op_add v Scalar.offerSum Scalar.offerSum Scalar.offer ev.safe_end hw
      have hvIdx (a : ℕ) (ha : ¬ ordinaryTotalIndex a) : v.index a = u.index a :=
        hvI a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h)))
          (fun h => ha (Or.inr (Or.inr (Or.inl h))))
          (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have hvRow (a : ℕ) (ha : a = Address.row ∨ a = Address.amountRow ∨ a = Address.utilityRow) :
          v.index a = u.index a := by
        rcases ha with rfl | rfl | rfl <;> exact hvI _ (by simp [ordinaryScanIndex])
          (by decide) (by decide) (by decide)
      refine ⟨w,l+1,by omega,ev.seq ea,?_,?_⟩
      · exact ⟨(hvIdx _ (by simp [ordinaryTotalIndex,ordinaryScanIndex])).trans hC.height,
          (hvIdx _ (by simp [ordinaryTotalIndex,ordinaryScanIndex])).trans hC.width,
          (hvRow _ (Or.inl rfl)).trans hC.row,
          (hvRow _ (Or.inr (Or.inr rfl))).trans hC.utility,
          (hvRow _ (Or.inr (Or.inl rfl))).trans hC.amount⟩
      · refine ⟨?_,?_,?_⟩
        · change w.data Scalar.offerSum = _
          rw [RAM.Memory.putData_same,hSumV,hSum,hv,ordinaryOfferPrefix_succ E S c hj]
        · intro a ha
          change w.data a = _
          exact (RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr (Or.inr h)))) _).trans
            ((hvD a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h)))
              (fun h => ha (Or.inr (Or.inr (Or.inl h))))).trans (hData a ha))
        · intro a ha
          unfold voterScanAdvance
          have hR : a ≠ Address.row := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          have hOffset : a ≠ Address.offsetCounter := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have hA : a ≠ Address.amountRow := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          have hU : a ≠ Address.utilityRow := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          simp only [RAM.Memory.putIndex_ne _ hR, RAM.Memory.putIndex_ne _ hOffset,
            RAM.Memory.putIndex_ne _ hA, RAM.Memory.putIndex_ne _ hU]
          exact (hvIdx a ha).trans (hIndex a ha))
  obtain ⟨hSum,hData,hIndex⟩ := hI
  have hK : 20*m+18+8*m+9 = 28*m+27 := by omega
  rw [hK] at hk
  refine ⟨t,1+k,by omega,e1.seq et,?_,hS.frame
    (fun a ha => hData a (encodedScalars_ordinaryTotal ha))
    (fun a ha => hIndex a (encodedPointers_ordinaryTotal ha)),hData,hIndex⟩
  have hfilter : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < n) = Finset.univ := by
    ext i
    simp [i.isLt]
  simpa only [ordinaryOfferPrefix,hfilter] using hSum

def favoriteScratch (a : ℕ) : Prop :=
  a = Scalar.mask ∨ a = Scalar.utility ∨ a = Scalar.favorite

private theorem rowFavoriteEntry_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hz : s.data Scalar.zero = 0)
    (hu : 106 < s.index Address.utilityPointer) :
    ∃ t k, k ≤ 6 ∧ RAM.Block.Eval (RAM.Memory.AllData P) rowFavoriteEntry s k t ∧
      t.index = s.index ∧ t.data Scalar.favorite =
        (if 0 < s.data (s.index Address.scanSelected) then s.data Scalar.favorite
          else max (s.data Scalar.favorite) (s.data (s.index Address.utilityPointer))) ∧
      ∀ a, ¬ favoriteScratch a → t.data a = s.data a := by
  let s1 := s.putData Scalar.mask (s.data (s.index Address.scanSelected))
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_load s Scalar.mask Address.scanSelected hs hs1
  have hz1 : s1.data Scalar.zero = 0 := by simp [s1,hz]
  have hm1 : s1.data Scalar.mask = s.data (s.index Address.scanSelected) := RAM.Memory.putData_same ..
  have hf1 : s1.data Scalar.favorite = s.data Scalar.favorite := by simp [s1]
  have hd1 (a : ℕ) (ha : ¬ favoriteScratch a) : s1.data a = s.data a :=
    RAM.Memory.putData_ne _ (fun h => ha (Or.inl h)) _
  by_cases hm : 0 < s.data (s.index Address.scanSelected)
  · have hb : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test s1 = true := by
      simp [RAM.Cond.test,hz1,hm1,hm]
    exact ⟨s1,3,by decide,e1.seq (.branchTrue hb (.skip hs1)),rfl,by rw [ite_eq_left hm,hf1],hd1⟩
  · let u := s.data (s.index Address.utilityPointer)
    let s2 := s1.putData Scalar.utility u
    have hs2 : s2.AllData P := hs1.putData _ (hs _)
    have huLoad : s1.data (s1.index Address.utilityPointer) = u :=
      RAM.Memory.putData_ne _ (by change s.index Address.utilityPointer ≠ 67; omega) _
    have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.load Scalar.utility Address.utilityPointer)) s1 1 s2 := by
      have h : (s1.putData Scalar.utility (s1.data (s1.index Address.utilityPointer))).AllData P := by
        rw [huLoad]
        exact hs2
      simpa only [huLoad] using RAM.Block.Eval.op_load s1 _ _ hs1 h
    have hb : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test s1 = false := by
      simp [RAM.Cond.test,hz1,hm1,hm]
    have hu2 : s2.data Scalar.utility = u := RAM.Memory.putData_same ..
    have hf2 : s2.data Scalar.favorite = s.data Scalar.favorite := by simp [s2,hf1]
    have hd2 (a : ℕ) (ha : ¬ favoriteScratch a) : s2.data a = s.data a :=
      (RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inl h))) _).trans (hd1 a ha)
    by_cases hmax : s.data Scalar.favorite < u
    · let t := s2.putData Scalar.favorite u
      have ht : t.AllData P := hs2.putData _ (hs _)
      have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
          (.op (.copy Scalar.favorite Scalar.utility)) s2 1 t := by
        have h : (s2.putData Scalar.favorite (s2.data Scalar.utility)).AllData P := by
          rw [hu2]
          exact ht
        simpa only [hu2] using RAM.Block.Eval.op_copy s2 _ _ hs2 h
      have hx : (RAM.Cond.scalarLT Scalar.favorite Scalar.utility).test s2 = true := by
        simp [RAM.Cond.test,hf2,hu2,hmax]
      refine ⟨t,6,by decide,e1.seq (.branchFalse hb (e2.seq (.branchTrue hx e3))), rfl,?_,?_⟩
      · rw [ite_eq_right hm]
        exact (RAM.Memory.putData_same s2 Scalar.favorite u).trans ((max_eq_right hmax.le).symm)
      · intro a ha
        exact (RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr h))) _).trans (hd2 a ha)
    · have hx : (RAM.Cond.scalarLT Scalar.favorite Scalar.utility).test s2 = false := by
        simp [RAM.Cond.test,hf2,hu2,hmax]
      refine ⟨s2,4,by decide,e1.seq (.branchFalse hb (e2.seq (.branchFalse hx (.skip hs2)))),
        rfl, ?_, hd2⟩
      rw [ite_eq_right hm,max_eq_left (le_of_not_gt hmax)]
      exact hf2

private theorem encodedScalar_favorite {a : ℕ} (h : encodedScalars a) : ¬ favoriteScratch a := by
  rcases h with hm | hlt
  · simp [encodedScalars] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [favoriteScratch]
  · simp only [favoriteScratch,Scalar.mask,Scalar.utility,Scalar.favorite]
    omega

private theorem encodedPointer_favorite {a : ℕ} (h : encodedPointers a) : ¬ ordinaryScanIndex a := by
  simp [encodedPointers] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ordinaryScanIndex]

/-- Compute the actual favorite-or-phantom reserve without changing the
chosen or payment rows. -/
theorem rowFavorite_correct {n m : ℕ} {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ) (i : Fin n)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hu : s.index Address.utilityRow = s.index Address.utilityBase+i.val*m) :
    ∃ t k, k ≤ 12*m+6 ∧ RAM.Block.Eval (RAM.Memory.AllData P) rowFavorite s k t ∧
      t.data Scalar.favorite = E.reserveSize S.selected i ∧ EncodedSearchState E q δ S t ∧
      (∀ a, ¬ favoriteScratch a → t.data a = s.data a) ∧
      ∀ a, ¬ ordinaryScanIndex a → t.index a = s.index a := by
  let s1 := s.putData Scalar.favorite (s.data Scalar.phantom)
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_copy s Scalar.favorite Scalar.phantom hs hs1
  let I (j : ℕ) (t : RAM.Memory ℚ) :=
    t.data Scalar.favorite = ordinaryFavoritePrefix s j ∧
      (∀ a, ¬ favoriteScratch a → t.data a = s.data a) ∧
      ∀ a, ¬ ordinaryScanIndex a → t.index a = s.index a
  have hI : I 0 (rowScanStart s1) := by
    refine ⟨?_,?_ ,?_⟩
    · simp [rowScanStart,s1,ordinaryFavoritePrefix]
    · intro a ha
      exact RAM.Memory.putData_ne _ (fun h => ha (Or.inr (Or.inr h))) _
    · intro a ha
      obtain ⟨h1,h2,h3,h4⟩ := ordinaryScanIndex_eq ha
      simp [rowScanStart,s1,h1,h2,h3,h4]
  have huBase : 106 < s.index Address.utilityRow := by rw [hu,hS.utilityBase]; unfold stagedInputBase; omega
  have hsBase := hS.selectedBase_gt
  obtain ⟨t,k,hk,et,_,hFav,hData,hIndex⟩ :=
    forRowValues_correct P s1 m 6 rowFavoriteEntry I hs1 hS.candidates hI (by
      intro j hj w hw hCur hW
      obtain ⟨hF,hD,hI⟩ := hW
      have hCurU : w.index Address.utilityPointer = s.index Address.utilityRow+j := hCur.utility
      have hCurS : w.index Address.scanSelected = s.index Address.selectedBase+j := hCur.selected
      have hHiU : 106 < w.index Address.utilityPointer := by rw [hCurU]; omega
      have hHiS : 106 < w.index Address.scanSelected := by rw [hCurS]; omega
      have hAbove (a : ℕ) (ha : 106 < a) : ¬ favoriteScratch a := encodedScalar_favorite (Or.inr ha)
      have hSelect : 0 < w.data (w.index Address.scanSelected) ↔ ordinarySelectedAt s j := by
        rw [hD _ (hAbove _ hHiS),hCurS]
        rfl
      have hUtil : w.data (w.index Address.utilityPointer) = s.data (s.index Address.utilityRow+j) := by
        rw [hD _ (hAbove _ hHiU),hCurU]
      obtain ⟨v,l,hl,ev,hVI,hFav',hVD⟩ := rowFavoriteEntry_correct P w hw
        ((hD _ (by simp [favoriteScratch])).trans hS.zero) hHiU
      refine ⟨v,l,hl,ev,?_,?_⟩
      · exact ⟨hVI.symm ▸ hCur.width,hVI.symm ▸ hCur.column,hVI.symm ▸ hCur.utility,
          hVI.symm ▸ hCur.amount,hVI.symm ▸ hCur.selected⟩
      · refine ⟨?_,?_,?_⟩
        · change v.data Scalar.favorite = _
          simp only [hFav',ordinaryFavoritePrefix,hSelect,hUtil,hF]
        · intro a ha
          exact (hVD a ha).trans (hD a ha)
        · intro a ha
          obtain ⟨h1,h2,h3,h4⟩ := ordinaryScanIndex_eq ha
          simp only [rowScanAdvance,RAM.Memory.putIndex_ne _ h4,RAM.Memory.putIndex_ne _ h3,
            RAM.Memory.putIndex_ne _ h2,RAM.Memory.putIndex_ne _ h1,hVI,hI a ha])
  change k ≤ m*12+5 at hk
  rw [Nat.mul_comm m 12] at hk
  exact ⟨t,1+k,by omega,e1.seq et,hFav.trans (hS.ordinaryFavorite i hu),
    hS.frame (fun a ha => hData a (encodedScalar_favorite ha))
      (fun a ha => hIndex a (encodedPointer_favorite ha)),hData,hIndex⟩

def clipWriteScratch (a : ℕ) : Prop :=
  a = Scalar.mask ∨ a = Scalar.utility ∨ a = Scalar.temporary ∨ a = Scalar.amount

theorem writeClippedEntry_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hz : s.data Scalar.zero = 0)
    (ha : 106 < s.index Address.amountPointer) (hu : 106 < s.index Address.utilityPointer)
    (hprod : 0 < s.data (s.index Address.scanSelected) →
      P (s.data (s.index Address.utilityPointer)*s.data ClipRAM.Scalar.result)) :
    ∃ t k, k ≤ 9 ∧ RAM.Block.Eval (RAM.Memory.AllData P) writeClippedEntry s k t ∧
      t.index = s.index ∧ t.data (s.index Address.amountPointer) =
        (if 0 < s.data (s.index Address.scanSelected) then
          min (s.data (s.index Address.amountPointer))
            (s.data (s.index Address.utilityPointer)*s.data ClipRAM.Scalar.result)
          else 0) ∧
      ∀ a, a ≠ s.index Address.amountPointer → ¬ clipWriteScratch a → t.data a = s.data a := by
  let s1 := s.putData Scalar.mask (s.data (s.index Address.scanSelected))
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_load s Scalar.mask Address.scanSelected hs hs1
  have hz1 : s1.data Scalar.zero = 0 := by simp [s1,hz]
  have hm1 : s1.data Scalar.mask = s.data (s.index Address.scanSelected) := RAM.Memory.putData_same ..
  have hd1 (a : ℕ) (h : ¬ clipWriteScratch a) : s1.data a = s.data a :=
    RAM.Memory.putData_ne _ (fun h' => h (Or.inl h')) _
  by_cases hm : 0 < s.data (s.index Address.scanSelected)
  · let u := s.data (s.index Address.utilityPointer)
    let p := s.data (s.index Address.amountPointer)
    let r := s.data ClipRAM.Scalar.result
    let s2 := s1.putData Scalar.utility u
    let s3 := s2.putData Scalar.temporary (u*r)
    let s4 := s3.putData Scalar.amount p
    have hs2 : s2.AllData P := hs1.putData _ (hs _)
    have hs3 : s3.AllData P := hs2.putData _ (hprod hm)
    have hs4 : s4.AllData P := hs3.putData _ (hs _)
    have huLoad : s1.data (s1.index Address.utilityPointer) = u :=
      RAM.Memory.putData_ne _ (by change s.index Address.utilityPointer ≠ 67; omega) _
    have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.load Scalar.utility Address.utilityPointer)) s1 1 s2 := by
      have h : (s1.putData Scalar.utility (s1.data (s1.index Address.utilityPointer))).AllData P := by
        rw [huLoad]
        exact hs2
      simpa only [huLoad] using RAM.Block.Eval.op_load s1 _ _ hs1 h
    have hpMul : s2.data Scalar.utility * s2.data ClipRAM.Scalar.result = u*r := by
      simp [s2,s1,r]
    have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.mul Scalar.temporary Scalar.utility ClipRAM.Scalar.result)) s2 1 s3 := by
      have h : (s2.putData Scalar.temporary
          (s2.data Scalar.utility * s2.data ClipRAM.Scalar.result)).AllData P := by
        rw [hpMul]
        exact hs3
      simpa only [hpMul] using RAM.Block.Eval.op_mul s2 _ _ _ hs2 h
    have haLoad : s3.data (s3.index Address.amountPointer) = p := by
      change s3.data (s.index Address.amountPointer) = _
      rw [RAM.Memory.putData_ne _ (by change s.index Address.amountPointer ≠ 90; omega),
        RAM.Memory.putData_ne _ (by change s.index Address.amountPointer ≠ 65; omega),
        RAM.Memory.putData_ne _ (by change s.index Address.amountPointer ≠ 67; omega)]
    have e4 : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.load Scalar.amount Address.amountPointer)) s3 1 s4 := by
      have h : (s3.putData Scalar.amount (s3.data (s3.index Address.amountPointer))).AllData P := by
        rw [haLoad]
        exact hs4
      simpa only [haLoad] using RAM.Block.Eval.op_load s3 _ _ hs3 h
    have hprod4 : s4.data Scalar.temporary = u*r := by simp [s4,s3]
    have hamt4 : s4.data Scalar.amount = p := RAM.Memory.putData_same ..
    have hread : s4.data (s.index Address.amountPointer) = p := by
      rw [RAM.Memory.putData_ne _ (by change s.index Address.amountPointer ≠ 66; omega)]
      exact haLoad
    have hd4 (a : ℕ) (h : ¬ clipWriteScratch a) : s4.data a = s.data a := by
      rw [RAM.Memory.putData_ne _ (fun h' => h (Or.inr (Or.inr (Or.inr h')))),
        RAM.Memory.putData_ne _ (fun h' => h (Or.inr (Or.inr (Or.inl h')))),
        RAM.Memory.putData_ne _ (fun h' => h (Or.inr (Or.inl h'))), hd1 a h]
    have hb : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test s1 = true := by
      simp [RAM.Cond.test,hz1,hm1,hm]
    have ee := e2.seq (e3.seq (e4.seq (.skip hs4)))
    by_cases hl : u*r < p
    · let t := s4.putData (s.index Address.amountPointer) (u*r)
      have ht : t.AllData P := hs4.putData _ (hprod hm)
      have es : RAM.Block.Eval (RAM.Memory.AllData P)
          (.op (.store Address.amountPointer Scalar.temporary)) s4 1 t := by
        have hsafe : (s4.putData (s4.index Address.amountPointer)
            (s4.data Scalar.temporary)).AllData P := by rw [hprod4]; exact ht
        change RAM.Block.Eval (RAM.Memory.AllData P)
          (.op (.store Address.amountPointer Scalar.temporary)) s4 1
          (s4.putData (s4.index Address.amountPointer) (u*r))
        simpa only [hprod4] using RAM.Block.Eval.op_store s4 _ _ hs4 hsafe
      have hx : (RAM.Cond.scalarLT Scalar.temporary Scalar.amount).test s4 = true := by
        simp [RAM.Cond.test,hprod4,hamt4,hl]
      refine ⟨t,9,by decide,e1.seq (.branchTrue hb (ee.seq (.branchTrue hx es))),rfl,?_,?_⟩
      · rw [RAM.Memory.putData_same,ite_eq_left hm]
        exact (min_eq_right hl.le).symm
      · intro a h h'
        exact (RAM.Memory.putData_ne _ h _).trans (hd4 a h')
    · have hx : (RAM.Cond.scalarLT Scalar.temporary Scalar.amount).test s4 = false := by
        simp [RAM.Cond.test,hprod4,hamt4,hl]
      refine ⟨s4,7,by decide,e1.seq (.branchTrue hb (ee.seq (.branchFalse hx (.skip hs4)))),rfl,?_,?_⟩
      · rw [hread,ite_eq_left hm]
        exact (min_eq_left (le_of_not_gt hl)).symm
      · exact fun a _ h' => hd4 a h'
  · let t := s1.putData (s.index Address.amountPointer) 0
    have ht : t.AllData P := hs1.putData _ (hz.symm ▸ hs Scalar.zero)
    have es : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.store Address.amountPointer Scalar.zero)) s1 1 t := by
      have hsafe : (s1.putData (s1.index Address.amountPointer) (s1.data Scalar.zero)).AllData P := by
        rw [hz1]
        exact ht
      change RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.store Address.amountPointer Scalar.zero)) s1 1
        (s1.putData (s1.index Address.amountPointer) 0)
      simpa only [hz1] using RAM.Block.Eval.op_store s1 _ _ hs1 hsafe
    have hb : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test s1 = false := by
      simp [RAM.Cond.test,hz1,hm1,hm]
    refine ⟨t,3,by decide,e1.seq (.branchFalse hb es),rfl,?_,?_⟩
    · rw [RAM.Memory.putData_same,ite_eq_right hm]
    · intro a h h'
      exact (RAM.Memory.putData_ne _ h _).trans (hd1 a h')

/-- The natural countdowns initialized by the fixed search block. -/
def kernelPassFuel (n m b : ℕ) : ℕ := 1 + (4*n*b*m)^2*m

def kernelGrid (n m b : ℕ) : ℕ := 8*n*m*b*m

def kernelOuterFuel (n m b : ℕ) : ℕ := 1+8*n*(2*m+1)*b*m+m

theorem rationalSearchLoop_returns_of_threshold {n m : ℕ} (E : RationalElection n m)
    (bp : ℕ) (hbp : (BudgetThreshold.compute E.budget E.costList).ret = some bp) :
    let q := shiftedRate n E.budget bp
    let δ : ℚ := 1 / ((E.budget : ℚ)*m)
    ∃ T, rationalSearchLoop E q δ (kernelPassFuel n m E.budget) (kernelGrid n m E.budget)
      (kernelOuterFuel n m E.budget) (initialSearchState E q) = some T ∧
      rationalSearch E = some T.selected := by
  let q := shiftedRate n E.budget bp
  let δ : ℚ := 1 / ((E.budget : ℚ)*m)
  have hnf : ¬ E.costList.sum ≤ E.budget := by
    intro he
    have hz := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).mpr he
    rw [hbp] at hz
    contradiction
  obtain ⟨W,hW,_,_⟩ := rationalSearch_correct E
  have hfuel : 1+4*n*m*(4*n*E.budget*m)*E.budget*m = kernelPassFuel n m E.budget := by
    unfold kernelPassFuel
    ring
  have hR := hW
  rw [rationalSearch, ite_eq_right hnf, hbp] at hR
  change (do
    let S ← rationalSearchLoop E q δ (1+4*n*m*(4*n*E.budget*m)*E.budget*m)
      (kernelGrid n m E.budget) (kernelOuterFuel n m E.budget) (initialSearchState E q)
    pure S.selected) = some W at hR
  rw [hfuel] at hR
  let result := rationalSearchLoop E q δ (kernelPassFuel n m E.budget) (kernelGrid n m E.budget)
    (kernelOuterFuel n m E.budget) (initialSearchState E q)
  change (result >>= fun S => some S.selected) = some W at hR
  cases he : result with
  | none => simp [he] at hR
  | some T =>
    have hT : T.selected = W := by simpa [he] using hR
    exact ⟨T,he,hW.trans (congrArg some hT.symm)⟩

/-- Conditional outer-loop composition with a state invariant supplied by the
numeric move proofs. The invariant can track precise bounds at each step. -/
theorem searchCountdown_invariant {n m : ℕ} (P : ℚ → Prop) (E : RationalElection n m)
    (q δ : ℚ) (passFuel grid bodyBound : ℕ)
    (I : ℕ → RationalSearchState n m → RAM.Memory ℚ → Prop)
    (hbody : ∀ (fuel : ℕ) (S T : RationalSearchState n m)
      (mem : RAM.Memory ℚ) (finished : Bool),
      EncodedSearchState E q δ S mem → mem.AllData P →
      mem.data Scalar.outerRemaining = ((fuel+1 : ℕ) : ℚ) →
      I (fuel+1) S mem →
      rationalSearchIteration E q δ passFuel grid S = some (finished,T) →
      ∃ out k, k ≤ bodyBound ∧
        RAM.Block.Eval (RAM.Memory.AllData P) searchIterationBlock mem k out ∧
        EncodedSearchState E q δ T out ∧
        out.data Scalar.outerRemaining = (if finished then 0 else (fuel : ℚ)) ∧
        (finished = false → I fuel T out))
    (fuel : ℕ) (S T : RationalSearchState n m) (mem : RAM.Memory ℚ)
    (hmem : EncodedSearchState E q δ S mem) (hs : mem.AllData P)
    (hcount : mem.data Scalar.outerRemaining = (fuel : ℚ)) (hI : I fuel S mem)
    (hreturned : rationalSearchLoop E q δ passFuel grid fuel S = some T) :
    ∃ out k, k ≤ fuel*(bodyBound+2)+1 ∧
      RAM.Block.Eval (RAM.Memory.AllData P)
        (.loop (.scalarLT Scalar.zero Scalar.outerRemaining) searchIterationBlock) mem k out ∧
      EncodedSearchState E q δ T out := by
  induction fuel generalizing S T mem with
  | zero => simp [rationalSearchLoop] at hreturned
  | succ fuel ih =>
    have htest : (RAM.Cond.scalarLT Scalar.zero Scalar.outerRemaining).test mem = true := by
      simp [RAM.Cond.test,hmem.zero,hcount]
      positivity
    rw [rationalSearchLoop_iterate] at hreturned
    cases hstep : rationalSearchIteration E q δ passFuel grid S with
    | none => simp [hstep] at hreturned
    | some z =>
      obtain ⟨finished,U⟩ := z
      obtain ⟨mid,k,hk,hr,hm,hremaining,hNext⟩ :=
        hbody fuel S U mem finished hmem hs hcount hI hstep
      cases finished with
      | false =>
        have hu : rationalSearchLoop E q δ passFuel grid fuel U = some T := by
          simpa [hstep] using hreturned
        obtain ⟨out,l,hl,hr',hOut⟩ := ih U T mid hm hr.safe_end
          (by simpa only [Bool.false_eq_true, ite_false] using hremaining) (hNext rfl) hu
        exact ⟨out,1+k+1+l,by rw [Nat.succ_mul]; omega,.loopTrue htest hr hr',hOut⟩
      | true =>
        have he : U = T := by simpa [hstep] using hreturned
        have hstop : (RAM.Cond.scalarLT Scalar.zero Scalar.outerRemaining).test mid = false := by
          simp [RAM.Cond.test,hm.zero,hremaining]
        refine ⟨mid,1+k+1+1,?_,.loopTrue htest hr (.loopFalse hstop hr.safe_end), he ▸ hm⟩
        rw [Nat.succ_mul]
        omega

end AdditamentPB.SearchRAM
