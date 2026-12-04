import Voting.Ordinal.Opposition
import Condorcet.Theorem

/-! The finite ordinal obstruction used for the lower bound at budget 34. -/

set_option autoImplicit false

namespace AdditamentPB.Ordinal

open scoped BigOperators

noncomputable section

/-- Convert finite strict ascending score lists into the workbench's ranking format. -/
def profileOfElectionLift (e : ElectionLift.Election)
    (he : ∀ v, Function.Injective (e.rank v)) :
    Profile (Fintype.card e.V) (Fintype.card e.C) :=
  fun i => rankingOfAscendingScores
    (fun c => e.rank ((Fintype.equivFin e.V).symm i) ((Fintype.equivFin e.C).symm c))
    ((he _).comp (Fintype.equivFin e.C).symm.injective)

theorem jointSupport_eq_opposition (e : ElectionLift.Election)
    (he : ∀ v, Function.Injective (e.rank v))
    (H : Finset (Fin (Fintype.card e.C))) (c : Fin (Fintype.card e.C)) :
    ElectionLift.jointSupport e ((Fintype.equivFin e.C).symm c)
      (H.map (Fintype.equivFin e.C).symm.toEmbedding).toList =
    (((opposition (profileOfElectionLift e he) H c).card : ℕ) : ℝ) / (Fintype.card e.V : ℝ) := by
  classical
  let ev := (Fintype.equivFin e.V).symm
  let ec := (Fintype.equivFin e.C).symm
  let P := profileOfElectionLift e he
  have comparable (i : Fin (Fintype.card e.V)) (a : Fin (Fintype.card e.C)) :
      MetricDistortion.prefers (P i) c a ↔ e.rank (ev i) (ec c) < e.rank (ev i) (ec a) :=
    rankingOfAscendingScores_prefers_iff _ _ c a
  have hsupport (i : Fin (Fintype.card e.V)) :
      (∀ a ∈ (H.map ec.toEmbedding).toList, e.rank (ev i) (ec c) < e.rank (ev i) a) ↔
        i ∈ opposition P H c := by
    rw [mem_opposition_iff]
    constructor
    · intro h a ha
      exact (comparable i a).mpr (h _ (Finset.mem_toList.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩)))
    · intro h a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_toList.mp ha)
      exact (comparable i b).mp (h b hb)
  unfold ElectionLift.jointSupport ElectionLift.mean
  congr 1
  rw [← Equiv.sum_comp ev]
  calc
    (∑ i : Fin (Fintype.card e.V),
        ElectionLift.ind (∀ a ∈ (H.map ec.toEmbedding).toList,
          e.rank (ev i) (ec c) < e.rank (ev i) a)) =
      ∑ i : Fin (Fintype.card e.V), if i ∈ opposition P H c then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [ElectionLift.ind, hsupport]
    _ = ((opposition P H c).card : ℝ) := by simp

end

theorem budget34_profile_of_condorcet
    (hHexagon : ∃ e : ElectionLift.Election,
      (∀ v, Function.Injective (e.rank v)) ∧ 34 < Fintype.card e.C ∧
      ∀ H : Finset e.C, H.card = 34 → ∃ c ∉ H,
        (2059275 / 1000000 : ℝ) / 35 < ElectionLift.jointSupport e c H.toList) :
    ∃ (n m : ℕ) (P : Profile n m), 0 < n ∧ 34 < m ∧
      ∀ H : Finset (Fin m), H.card = 34 → ∃ c ∉ H,
        (2059275 / 1000000 : ℝ) / 35 * (n : ℝ) < ((opposition P H c).card : ℝ) := by
  classical
  obtain ⟨e, he, hc, hout⟩ := hHexagon
  let ec := Fintype.equivFin e.C
  let P := profileOfElectionLift e he
  have hn : 0 < Fintype.card e.V := Fintype.card_pos
  refine ⟨Fintype.card e.V, Fintype.card e.C, P, hn, hc, fun H hH => ?_⟩
  let H' := H.map ec.symm.toEmbedding
  obtain ⟨c, hcH, hsupport⟩ := hout H' (by simpa [H'] using hH)
  refine ⟨ec c, fun hmem => hcH (Finset.mem_map.mpr ⟨ec c, hmem, ec.symm_apply_apply c⟩), ?_⟩
  have h := jointSupport_eq_opposition e he H (ec c)
  rw [ec.symm_apply_apply c] at h
  rw [h] at hsupport
  exact (lt_div_iff₀ (by exact_mod_cast hn)).mp hsupport

theorem budget34_obstruction_of_profile
    (hProfile : ∃ (n m : ℕ) (P : Profile n m), 0 < n ∧ 34 < m ∧
      ∀ H : Finset (Fin m), H.card = 34 → ∃ c ∉ H,
        (2059275 / 1000000 : ℝ) / 35 * (n : ℝ) < ((opposition P H c).card : ℝ)) :
    ∃ (n m : ℕ) (P : Profile n m), 0 < n ∧ 34 < m ∧
      ∀ H : Finset (Fin m), H.card = 34 → ¬ Undominated P ((2 : ℝ) / 34) H := by
  obtain ⟨n, m, P, hn, hm, hH⟩ := hProfile
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨n, m, P, hn, hm, fun H hcard hU => ?_⟩
  obtain ⟨c, hc, hStrong⟩ := hH H hcard
  have hWeaker := hU.2 c hc
  have hnum : (2 : ℝ) / 34 < (2059275 / 1000000 : ℝ) / 35 := by norm_num
  have hcontr := (mul_lt_mul_of_pos_right hnum hn₀).trans hStrong
  exact (not_lt_of_ge hcontr.le) hWeaker

theorem budget34_profile_of_pair_opposition (hz : ElectionLift.z ≤ ElectionLift.A 2) :
    ∃ (n m : ℕ) (P : Profile n m), 0 < n ∧ 34 < m ∧
      ∀ H : Finset (Fin m), H.card = 34 → ∃ c ∉ H,
        (2059275 / 1000000 : ℝ) / 35 * (n : ℝ) < ((opposition P H c).card : ℝ) := by
  have hTransfer := ElectionLift.general_transfer 34 (by decide)
  have hNum : (2059275 / 1000000 : ℝ) / 35 < 3 * ElectionLift.z / ((34 : ℝ) + 1) := by
    norm_num [ElectionLift.z]
  have hMid : 3 * ElectionLift.z / ((34 : ℝ) + 1) ≤
      3 * ElectionLift.A 2 / ((34 : ℝ) + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (by norm_num)
  have hAbove : (2059275 / 1000000 : ℝ) / 35 < ElectionLift.A 34 :=
    hNum.trans_le (hMid.trans (by simpa only [Nat.cast_ofNat] using hTransfer))
  obtain ⟨q, hq₀, hq⟩ := exists_between hAbove
  obtain ⟨e, he, hC, hblocks⟩ := ElectionLift.finite_witness_below hq
  apply budget34_profile_of_condorcet
  refine ⟨e, he, hC, fun H hH => ?_⟩
  obtain ⟨c, hc, hSupport⟩ := hblocks H hH
  exact ⟨c, hc, hq₀.trans_le hSupport⟩

/-- A strict ranking profile with strong outsider support against every 34-set. -/
theorem exists_budget34_profile :
    ∃ (n m : ℕ) (P : Profile n m), 0 < n ∧ 34 < m ∧
      ∀ H : Finset (Fin m), H.card = 34 → ∃ c ∉ H,
        (2059275 / 1000000 : ℝ) / 35 * (n : ℝ) < ((opposition P H c).card : ℝ) := by
  exact budget34_profile_of_pair_opposition ElectionLift.z_le_pair

theorem exists_budget34_obstruction :
    ∃ (n m : ℕ) (P : Profile n m), 0 < n ∧ 34 < m ∧
      ∀ H : Finset (Fin m), H.card = 34 → ¬ Undominated P ((2 : ℝ) / 34) H := by
  exact budget34_obstruction_of_profile exists_budget34_profile

end AdditamentPB.Ordinal
