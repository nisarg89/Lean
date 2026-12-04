import Voting.ParticipatoryBudgeting.Model

/-! Blocking deviations, additament core membership, and personalized prices. -/

set_option autoImplicit false

namespace AdditamentPB
namespace Election

open scoped BigOperators
open Finset

noncomputable section

variable {n m : ℕ} (E : Election n m)

def blocks (W : Finset (Fin m)) (D : Deviation n m) (allowance : Fin n → ℝ)
    (α : ℝ) : Prop :=
  ∀ i, 0 < D.y i →
    E.value i W * D.y i < E.deviationValue W D i ∧
      α * (E.value i W + allowance i) * D.y i ≤ E.deviationValue W D i

def blocksCommittee (W : Finset (Fin m)) (S : Finset (Fin n)) (T : Finset (Fin m))
    (allowance : Fin n → ℝ) (α : ℝ) : Prop :=
  ∀ i ∈ S, E.value i W < E.value i T ∧ α * (E.value i W + allowance i) ≤ E.value i T

def core (q : Quota) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ S T, E.affordableCommittee q S T → ¬ E.blocksCommittee W S T (fun _ => 0) 1

def coreUpToOne (q : Quota) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ S T, E.affordableCommittee q S T → ¬ E.blocksCommittee W S T (fun _ => 1) 1

def additamentCore (q : Quota) (α : ℝ) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ S T, E.affordableCommittee q S T →
      ¬ E.blocksCommittee W S T (fun i => E.favorite i W) α

def additamentCorePlus (q : Quota) (α : ℝ) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ D, E.affordable q D → ¬ E.blocks W D (fun i => E.favorite i W) α

def justifiedCore (q : Quota) (α : ℝ) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ S T, E.affordableCommittee q S T →
      ¬ E.blocksCommittee W S T (fun i => E.favoriteIn i W T) α

def approvalCorePlus (q : Quota) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧
    ∀ D, E.affordable q D → ¬ E.blocks W D (fun _ => 1) 1

def bgpAffordable (q : Quota) (k : ℕ) (D : Deviation n m) : Prop :=
  match q with
  | .hare => (n : ℝ) / (k : ℝ) * (∑ c, D.z c) ≤ ∑ i, D.y i
  | .droop => (n : ℝ) / ((k : ℝ) + 1) * (∑ c, D.z c) < ∑ i, D.y i

/-- The BGP fractional assignment constraints, including the unit upper bounds. -/
def bgpAssignment (k : ℕ) (W : Finset (Fin m)) (q : Quota) : Prop :=
  ∃ (D : Deviation n m) (x : Fin n → Fin m → ℝ),
    bgpAffordable q k D ∧
    (∀ i, D.y i ≤ 1) ∧ (∀ c, D.z c ≤ 1) ∧
    (∀ i c, 0 ≤ x i c ∧ x i c ≤ 1) ∧
    (∀ i, ∀ c ∈ E.approvalSet i, x i c ≤ D.z c) ∧
    (∀ i, ∀ c ∈ E.approvalSet i ∩ W, x i c ≤ D.y i) ∧
    ∀ i, (∑ c ∈ E.approvalSet i, x i c) =
      (((E.approvalSet i ∩ W).card : ℝ) + 1) * D.y i

/-- Approval core+ in BGP's assignment formulation, with the specified quota. -/
def bgpCorePlus (q : Quota) (k : ℕ) (W : Finset (Fin m)) : Prop :=
  W.card ≤ k ∧ ¬ E.bgpAssignment k W q

theorem bgpAssignment_iff (k : ℕ) (W : Finset (Fin m)) (q : Quota) :
    E.bgpAssignment k W q ↔
      ∃ D : Deviation n m, bgpAffordable q k D ∧
        ∀ i, (((E.approvalSet i ∩ W).card : ℝ) + 1) * D.y i ≤
          (∑ c ∈ E.approvalSet i \ W, D.z c) +
          ∑ c ∈ E.approvalSet i ∩ W, min (D.y i) (D.z c) := by
  classical
  let cap (D : Deviation n m) (i : Fin n) (c : Fin m) :=
    if c ∈ W then min (D.y i) (D.z c) else D.z c
  let need (D : Deviation n m) (i : Fin n) :=
    (((E.approvalSet i ∩ W).card : ℝ) + 1) * D.y i
  have splitCap (D : Deviation n m) (i : Fin n) :
      (∑ c ∈ E.approvalSet i, cap D i c) =
        (∑ c ∈ E.approvalSet i \ W, D.z c) +
          ∑ c ∈ E.approvalSet i ∩ W, min (D.y i) (D.z c) := by
    rw [← Finset.sum_inter_add_sum_sdiff (E.approvalSet i) W, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun c hc =>
        ite_eq_right (Finset.mem_sdiff.mp hc).2
    · exact Finset.sum_congr rfl fun c hc =>
        ite_eq_left (Finset.mem_inter.mp hc).2
  constructor
  · rintro ⟨D, x, hq, _hy, _hz, _hx, hxz, hxy, hsum⟩
    refine ⟨D, hq, fun i => ?_⟩
    rw [← splitCap, ← hsum]
    apply Finset.sum_le_sum
    intro c hc
    by_cases hw : c ∈ W
    · simpa only [cap, ite_eq_left hw] using
        le_min (hxy i c (Finset.mem_inter.mpr ⟨hc, hw⟩)) (hxz i c hc)
    · simpa only [cap, ite_eq_right hw] using hxz i c hc
  · rintro ⟨D, hq, h⟩
    let t := 1 + (∑ i, D.y i) + ∑ c, D.z c
    have hy₀ : 0 ≤ ∑ i, D.y i := Finset.sum_nonneg fun i _ => D.y_nonneg i
    have hz₀ : 0 ≤ ∑ c, D.z c := Finset.sum_nonneg fun c _ => D.z_nonneg c
    have ht : 0 < t := by dsimp [t]; linarith
    let F : Deviation n m :=
      ⟨fun i => D.y i / t, fun c => D.z c / t,
        fun i => div_nonneg (D.y_nonneg i) ht.le,
        fun c => div_nonneg (D.z_nonneg c) ht.le,
        by obtain ⟨i, hi⟩ := D.participant; exact ⟨i, div_pos hi ht⟩⟩
    have hFy (i : Fin n) : F.y i ≤ 1 := by
      have hyi := Finset.single_le_sum (fun j _ => D.y_nonneg j) (Finset.mem_univ i)
      apply (div_le_iff₀ ht).mpr
      dsimp [t]
      linarith
    have hFz (c : Fin m) : F.z c ≤ 1 := by
      have hzc := Finset.single_le_sum (fun a _ => D.z_nonneg a) (Finset.mem_univ c)
      apply (div_le_iff₀ ht).mpr
      dsimp [t]
      linarith
    have hFq : bgpAffordable q k F := by
      cases q <;> dsimp [bgpAffordable, F] at hq ⊢
      · simpa only [← Finset.sum_div, mul_div_assoc] using (div_le_div_iff_of_pos_right ht).mpr hq
      · simpa only [← Finset.sum_div, mul_div_assoc] using (div_lt_div_iff_of_pos_right ht).mpr hq
    let available (i : Fin n) := ∑ c ∈ E.approvalSet i, cap F i c
    have hneed (i : Fin n) : need F i ≤ available i := by
      change need F i ≤ ∑ c ∈ E.approvalSet i, cap F i c
      rw [splitCap]
      dsimp [F, need]
      simp only [min_div_div_right ht.le, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
      exact (div_le_div_iff_of_pos_right ht).mpr (h i)
    have hneed₀ (i : Fin n) : 0 ≤ need F i :=
      mul_nonneg (by positivity) (F.y_nonneg i)
    have hcap₀ (i : Fin n) (c : Fin m) : 0 ≤ cap F i c := by
      dsimp [cap]
      split
      · exact le_min (F.y_nonneg i) (F.z_nonneg c)
      · exact F.z_nonneg c
    have hcapz (i : Fin n) (c : Fin m) : cap F i c ≤ F.z c := by
      dsimp [cap]
      split
      · exact min_le_right _ _
      · exact le_rfl
    let ratio (i : Fin n) := need F i / available i
    have hr₀ (i : Fin n) : 0 ≤ ratio i :=
      div_nonneg (hneed₀ i) ((hneed₀ i).trans (hneed i))
    have hr₁ (i : Fin n) : ratio i ≤ 1 := by
      have hav := (hneed₀ i).trans (hneed i)
      rcases hav.eq_or_lt with he | hp
      · simp [ratio, ← he]
      · exact (div_le_iff₀ hp).mpr (by simpa using hneed i)
    let x (i : Fin n) (c : Fin m) := ratio i * cap F i c
    have hxcap (i : Fin n) (c : Fin m) : x i c ≤ cap F i c := by
      exact mul_le_of_le_one_left (hcap₀ i c) (hr₁ i)
    refine ⟨F, x, hFq, hFy, hFz, fun i c => ⟨mul_nonneg (hr₀ i) (hcap₀ i c),
      (hxcap i c).trans ((hcapz i c).trans (hFz c))⟩,
      fun i c _ => (hxcap i c).trans (hcapz i c), fun i c hc => ?_, fun i => ?_⟩
    · exact (hxcap i c).trans (by simpa [cap, (Finset.mem_inter.mp hc).2] using
        (min_le_left (F.y i) (F.z c)))
    · change (∑ c ∈ E.approvalSet i, ratio i * cap F i c) = need F i
      rw [← Finset.mul_sum]
      change (need F i / available i) * available i = need F i
      by_cases hz : available i = 0
      · have hn : need F i = 0 := le_antisymm (hz ▸ hneed i) (hneed₀ i)
        simp [hz, hn]
      · exact div_mul_cancel₀ _ hz


def lindahl1 (α : ℝ) (W : Finset (Fin m)) : Prop :=
  E.feasible W ∧ ∃ price : Fin n → Fin m → ℝ,
    (∀ i c, 0 ≤ price i c) ∧
    (∀ i, ∑ c ∈ W, price i c ≤ 1) ∧
    (∀ c ∈ W, ∑ i, price i c = E.rate .droop * E.cost c) ∧
    (∀ c ∉ W, ∑ i, price i c ≤ E.rate .droop * E.cost c) ∧
    ∀ i T, E.value i W < E.value i T →
      α * (E.value i W + E.favoriteIn i W T) ≤ E.value i T →
        1 < ∑ c ∈ T, price i c

theorem blocks_ofCommittee_iff (W T : Finset (Fin m)) {S : Finset (Fin n)}
    (hS : S.Nonempty) (allowance : Fin n → ℝ) (α : ℝ) :
    E.blocks W (Deviation.ofCommittee hS T) allowance α ↔
      E.blocksCommittee W S T allowance α := by
  constructor
  · intro h i hi
    have hy : (Deviation.ofCommittee hS T).y i = 1 := by simp [Deviation.ofCommittee, hi]
    simpa only [hy, mul_one, E.deviationValue_ofCommittee W T hS hi] using
      h i (by simp [hy])
  · intro h i hi
    have hmem : i ∈ S := by
      by_contra hc
      simp [Deviation.ofCommittee, hc] at hi
    have hy : (Deviation.ofCommittee hS T).y i = 1 := by simp [Deviation.ofCommittee, hmem]
    simpa only [hy, mul_one, E.deviationValue_ofCommittee W T hS hmem] using h i hmem

theorem additamentCore_of_plus {q : Quota} {α : ℝ} {W : Finset (Fin m)}
    (h : E.additamentCorePlus q α W) : E.additamentCore q α W := by
  refine ⟨h.1, fun S T hq hb => ?_⟩
  let D := Deviation.ofCommittee hq.1 T
  exact h.2 D ((E.affordable_ofCommittee_iff q hq.1 T).mpr hq)
    ((E.blocks_ofCommittee_iff W T hq.1 _ α).mpr hb)

/-- Lemma 1(a). -/
theorem coreUpToOne_of_additamentCore {q : Quota} {W : Finset (Fin m)}
    (h : E.additamentCore q 1 W) : E.coreUpToOne q W := by
  refine ⟨h.1, fun S T hq hb => h.2 S T hq ?_⟩
  intro i hi
  have hf : E.favorite i W ≤ 1 := E.favoriteIn_le_one i W Finset.univ
  obtain ⟨hs, hw⟩ := hb i hi
  refine ⟨hs, ?_⟩
  simp only [one_mul] at hw ⊢
  linarith

theorem value_eq_approval_count (ha : E.approval) (i : Fin n) (W : Finset (Fin m)) :
    E.value i W = ((E.approvalSet i ∩ W).card : ℝ) := by
  classical
  have hrow (c : Fin m) : E.utility i c = if c ∈ E.approvalSet i then 1 else 0 := by
    rcases ha i c with h | h <;> simp [Election.approvalSet, h]
  change (∑ c ∈ W, E.utility i c) = _
  simp_rw [hrow]
  rw [Finset.sum_boole]
  have he : W.filter (fun c => c ∈ E.approvalSet i) = E.approvalSet i ∩ W := by
    ext c
    simp [and_comm]
  rw [he]

theorem deviationValue_eq_approval_sums (ha : E.approval) (i : Fin n)
    (W : Finset (Fin m)) (D : Deviation n m) :
    E.deviationValue W D i =
      (∑ c ∈ E.approvalSet i \ W, D.z c) +
      ∑ c ∈ E.approvalSet i ∩ W, min (D.y i) (D.z c) := by
  classical
  let f (c : Fin m) := if c ∈ W then min (D.y i) (D.z c) else D.z c
  change (∑ c, f c * E.utility i c) = _
  have hrow (c : Fin m) : f c * E.utility i c = if c ∈ E.approvalSet i then f c else 0 := by
    rcases ha i c with h | h <;> simp [Election.approvalSet, h]
  simp_rw [hrow]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun c => c ∈ E.approvalSet i) = E.approvalSet i := by
    ext c
    simp
  rw [hfilter, ← Finset.sum_inter_add_sum_sdiff (E.approvalSet i) W, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun c hc => ite_eq_right (Finset.mem_sdiff.mp hc).2
  · exact Finset.sum_congr rfl fun c hc => ite_eq_left (Finset.mem_inter.mp hc).2

/-- Lemma 1(b) for whole-committee deviations. -/
theorem approval_integral_cores (ha : E.approval) (q : Quota) (W : Finset (Fin m)) :
    (E.additamentCore q 1 W ↔ E.coreUpToOne q W) ∧
      (E.coreUpToOne q W ↔ E.core q W) := by
  have hone {S : Finset (Fin n)} {T : Finset (Fin m)}
      (h : E.blocksCommittee W S T (fun _ => 0) 1) :
      E.blocksCommittee W S T (fun _ => 1) 1 := by
    intro i hi
    have hlt := (h i hi).1
    have hcard : (E.approvalSet i ∩ W).card < (E.approvalSet i ∩ T).card := by
      rw [E.value_eq_approval_count ha, E.value_eq_approval_count ha] at hlt
      exact_mod_cast hlt
    refine ⟨(h i hi).1, ?_⟩
    simp only [one_mul, E.value_eq_approval_count ha]
    exact_mod_cast Nat.succ_le_of_lt hcard
  have hzero {S : Finset (Fin n)} {T : Finset (Fin m)} {allowance : Fin n → ℝ}
      (h : E.blocksCommittee W S T allowance 1) :
      E.blocksCommittee W S T (fun _ => 0) 1 := by
    intro i hi
    exact ⟨(h i hi).1, by simpa using (h i hi).1.le⟩
  have hfav {S : Finset (Fin n)} {T : Finset (Fin m)}
      (h : E.blocksCommittee W S T (fun _ => 1) 1) :
      E.blocksCommittee W S T (fun i => E.favorite i W) 1 := by
    intro i hi
    refine ⟨(h i hi).1, ?_⟩
    have hf : E.favorite i W ≤ 1 := E.favoriteIn_le_one i W Finset.univ
    have hw := (h i hi).2
    simp only [one_mul] at hw ⊢
    linarith
  constructor
  · constructor
    · intro h
      exact ⟨h.1, fun S T hq hb => h.2 S T hq (hfav hb)⟩
    · intro h
      exact ⟨h.1, fun S T hq hb => h.2 S T hq (hone (hzero hb))⟩
  · constructor
    · intro h
      exact ⟨h.1, fun S T hq hb => h.2 S T hq (hone hb)⟩
    · intro h
      exact ⟨h.1, fun S T hq hb => h.2 S T hq (hzero hb)⟩

/-- Lemma 1(b) for fractional deviations. -/
theorem approval_plus_iff (ha : E.approval) (q : Quota) (W : Finset (Fin m)) :
    E.additamentCorePlus q 1 W ↔ E.approvalCorePlus q W := by
  have htail (D : Deviation n m) (i : Fin n)
      (hstrict : E.value i W * D.y i < E.deviationValue W D i) :
      E.favorite i W = 1 := by
    have hex : (E.approvalSet i \ W).Nonempty := by
      by_contra hnone
      have hempty := Finset.not_nonempty_iff_eq_empty.mp hnone
      rw [E.deviationValue_eq_approval_sums ha, hempty, Finset.sum_empty, zero_add,
        E.value_eq_approval_count ha] at hstrict
      apply not_lt_of_ge _ hstrict
      calc
        _ ≤ ∑ _c ∈ E.approvalSet i ∩ W, D.y i :=
          Finset.sum_le_sum fun c _ => min_le_left _ _
        _ = _ := by simp
    obtain ⟨c, hc⟩ := hex
    have hval : E.utility i c = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
    apply le_antisymm (E.favoriteIn_le_one i W Finset.univ)
    rw [← hval]
    exact E.utility_le_favoriteIn i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hc).2⟩)
  have hb (D : Deviation n m) :
      E.blocks W D (fun i => E.favorite i W) 1 ↔ E.blocks W D (fun _ => 1) 1 := by
    constructor <;> intro h i hi
    · have hi' := h i hi
      simpa [htail D i hi'.1] using hi'
    · have hi' := h i hi
      simpa [htail D i hi'.1] using hi'
  exact and_congr_right fun _ => forall_congr' fun D => imp_congr_right fun _ => not_congr (hb D)

/-- Lemma 1(c). -/
theorem approvalCorePlus_iff_bgpCorePlus (ha : E.approval) (hu : E.unitCosts)
    {k : ℕ} (hb : E.budget = (k : ℝ)) (hkm : k < m) (q : Quota) (W : Finset (Fin m)) :
    E.approvalCorePlus q W ↔ E.bgpCorePlus q k W := by
  have hfeasible : E.feasible W ↔ W.card ≤ k := by
    unfold feasible
    rw [E.costOf_eq_card hu, hb]
    exact Nat.cast_le
  have hq (D : Deviation n m) : E.affordable q D ↔ bgpAffordable q k D := by
    have hc : E.deviationCost D = ∑ c, D.z c := by
      simp [deviationCost, show ∀ c, E.cost c = 1 from hu]
    cases q with
    | hare => simp [affordable, rate, bgpAffordable, hb, hc]
    | droop => simp [affordable, rate, bgpAffordable, E.leastInfeasibleCost_eq_succ hu hb hkm, hc]
  have hblocks (D : Deviation n m) :
      E.blocks W D (fun _ => 1) 1 ↔
        ∀ i, (((E.approvalSet i ∩ W).card : ℝ) + 1) * D.y i ≤
          (∑ c ∈ E.approvalSet i \ W, D.z c) +
            ∑ c ∈ E.approvalSet i ∩ W, min (D.y i) (D.z c) := by
    simp only [blocks, one_mul, E.value_eq_approval_count ha, E.deviationValue_eq_approval_sums ha]
    constructor
    · intro h i
      by_cases hi : 0 < D.y i
      · exact (h i hi).2
      · have hy : D.y i = 0 := le_antisymm (le_of_not_gt hi) (D.y_nonneg i)
        simp only [hy, mul_zero, min_eq_left (D.z_nonneg _), Finset.sum_const_zero, add_zero]
        exact Finset.sum_nonneg fun c _ => D.z_nonneg c
    · intro h i hi
      refine ⟨?_, h i⟩
      exact (mul_lt_mul_of_pos_right (lt_add_one _) hi).trans_le (h i)
  rw [approvalCorePlus, bgpCorePlus, hfeasible, E.bgpAssignment_iff]
  simp only [not_exists, not_and, ← hq, ← hblocks]

/-- Lemma 1(d). -/
theorem justifiedCore_of_lindahl1 {α : ℝ} {W : Finset (Fin m)}
    (h : E.lindahl1 α W) (q : Quota) : E.justifiedCore q α W := by
  obtain ⟨hW, price, hp, _hbudget, hselected, houtside, hlarge⟩ := h
  refine ⟨hW, fun S T ha hb => ?_⟩
  have hDroop : E.affordableCommittee .droop S T := by
    cases q with
    | hare => exact E.affordableCommittee_droop_of_hare ha
    | droop => exact ha
  have hlower : (S.card : ℝ) < ∑ i ∈ S, ∑ c ∈ T, price i c := by
    simpa using Finset.sum_lt_sum_of_nonempty hDroop.1
      (fun i hi => hlarge i T (hb i hi).1 (hb i hi).2)
  have hupper : (∑ i ∈ S, ∑ c ∈ T, price i c) ≤ E.rate .droop * E.costOf T := by
    rw [Finset.sum_comm, costOf, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    have hall : (∑ i ∈ S, price i c) ≤ ∑ i, price i c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hp i c
    by_cases hc : c ∈ W
    · exact hall.trans_eq (hselected c hc)
    · exact hall.trans (houtside c hc)
  exact (not_lt_of_ge (hlower.le.trans hupper)) hDroop.2

end

end Election

open scoped BigOperators
open Finset

noncomputable section

/-- Equality at the Droop quota would allow a singleton objection against every feasible committee. -/
theorem droop_equality_example :
    ∃ E : Election 2 2, E.unitCosts ∧ E.approval ∧ E.budget = 1 ∧
      ∀ W, E.feasible W → ∃ S T, S.Nonempty ∧
        E.rate .droop * E.costOf T = (S.card : ℝ) ∧
        E.blocksCommittee W S T (fun i => E.favorite i W) 1 := by
  classical
  let E : Election 2 2 :=
    ⟨by decide, by decide, fun _ => 1, fun _ => zero_lt_one, 1, zero_lt_one,
      fun i c => if c = i then 1 else 0,
      fun _ _ => by split <;> norm_num,
      fun _ _ => by split <;> norm_num,
      fun i => ⟨i, by simp⟩⟩
  have hu : E.unitCosts := fun _ => rfl
  have ha : E.approval := fun _ _ => by dsimp [E]; split <;> simp
  have hplus : E.leastInfeasibleCost = ((1 + 1 : ℕ) : ℝ) :=
    E.leastInfeasibleCost_eq_succ (k := 1) hu (by norm_num [E]) (by decide)
  have hrate : E.rate .droop = 1 := by norm_num [Election.rate, hplus]
  refine ⟨E, hu, ha, rfl, fun W hW => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 2, c ∉ W := by
    by_contra hn
    push Not at hn
    have he := Finset.eq_univ_of_forall hn
    have hwcost : E.costOf W ≤ 1 := hW
    rw [he, E.costOf_eq_card hu] at hwcost
    norm_num at hwcost
  refine ⟨{c}, {c}, Finset.singleton_nonempty _, ?_, ?_⟩
  · simp [hrate, E.costOf_eq_card hu]
  · intro i hi
    have hiEq := Finset.mem_singleton.mp hi
    subst i
    have hzero : E.value c W = 0 := by
      change (∑ d ∈ W, E.utility c d) = 0
      exact Finset.sum_eq_zero (fun d hd => by
        have hd' : d ≠ c := fun h => hc (h ▸ hd)
        simp [E, hd'])
    have hone : E.value c {c} = 1 := by simp [Election.value, FairDivision.additiveValue, E]
    have hf : E.favorite c W ≤ 1 := E.favoriteIn_le_one c W Finset.univ
    simp [hzero, hone, hf]

/-- Example 1 distinguishes weak additament comparisons from strict improvement. -/
theorem strict_preference_example :
    ∃ (E : Election 1 2) (c d : Fin 2), c ≠ d ∧ E.unitCosts ∧ E.approval ∧ E.budget = 1 ∧
      (∀ q, E.core q {c} ∧ E.coreUpToOne q {c} ∧ E.additamentCorePlus q 1 {c} ∧
        ¬ E.additamentCore q 1 {d} ∧ ¬ E.coreUpToOne q {d}) ∧
      (∀ W, E.feasible W →
        E.affordableCommittee .hare Finset.univ {c} ∧
        ∀ i, E.value i {c} = E.value i W + E.favorite i W) ∧
      ∀ i T, E.value i T ≤ E.value i {d} + E.favorite i {d} := by
  classical
  let c : Fin 2 := 0
  let d : Fin 2 := 1
  have hcd : c ≠ d := by decide
  let E : Election 1 2 :=
    ⟨by decide, by decide, fun _ => 1, fun _ => zero_lt_one, 1, zero_lt_one,
      fun _ x => if x = c then 1 else 0,
      fun _ _ => by split <;> norm_num,
      fun _ _ => by split <;> norm_num,
      fun _ => ⟨c, by simp⟩⟩
  have hu : E.unitCosts := fun _ => rfl
  have ha : E.approval := fun _ _ => by dsimp [E]; split <;> simp
  have hval (i : Fin 1) (W : Finset (Fin 2)) :
      E.value i W = (if c ∈ W then 1 else 0) := by
    simp [Election.value, FairDivision.additiveValue, E]
  have hfav (i : Fin 1) (W : Finset (Fin 2)) :
      E.favorite i W = (if c ∈ W then 0 else 1) := by
    by_cases hc : c ∈ W
    · simp only [hc, ite_true]
      apply le_antisymm _ (E.favoriteIn_nonneg i W Finset.univ)
      apply E.favoriteIn_le_of_forall i le_rfl
      intro x hx
      have hxc : x ≠ c := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hc)
      simp [E, hxc]
    · simp only [hc, ite_false]
      apply le_antisymm (E.favoriteIn_le_one i W Finset.univ)
      have h := E.utility_le_favoriteIn i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)
      simpa [E, Election.favorite] using h
  have hfeas : E.feasible {c} := by simp [Election.feasible, E.costOf_eq_card hu, E]
  have hOne (i : Fin 1) : E.value i {c} = 1 := by simp [hval]
  have hZero (i : Fin 1) : E.value i {d} = 0 := by simp [hval, hcd]
  have hfOne (i : Fin 1) : E.favorite i {d} = 1 := by simp [hfav, hcd]
  have hAll (i : Fin 1) (T : Finset (Fin 2)) : E.value i T ≤ 1 := by
    rw [hval]
    split <;> norm_num
  have hAffordable : E.affordableCommittee .hare Finset.univ {c} := by
    refine ⟨Finset.univ_nonempty_iff.mpr ⟨0⟩, ?_⟩
    change ((1 : ℕ) : ℝ) / E.budget * E.costOf {c} ≤ ((Finset.univ : Finset (Fin 1)).card : ℝ)
    simp [E.costOf_eq_card hu, E]
  have hAffordableQ (q : Quota) : E.affordableCommittee q Finset.univ {c} := by
    cases q with
    | hare => exact hAffordable
    | droop => exact E.affordableCommittee_droop_of_hare hAffordable
  have hNoIntegral (q : Quota) (θ : Fin 1 → ℝ) (S : Finset (Fin 1)) (T : Finset (Fin 2))
      (hST : E.affordableCommittee q S T) :
      ¬ E.blocksCommittee {c} S T θ 1 := by
    intro hb
    obtain ⟨i, hi⟩ := hST.1
    exact (not_lt_of_ge ((hAll i T).trans_eq (hOne i).symm)) (hb i hi).1
  have hNoFractional (D : Deviation 1 2) :
      ¬ E.blocks {c} D (fun i => E.favorite i {c}) 1 := by
    intro hb
    obtain ⟨i, hi⟩ := D.participant
    have hstrict := (hb i hi).1
    have hD : E.deviationValue {c} D i = min (D.y i) (D.z c) := by
      simp [Election.deviationValue, FairDivision.fractionalValue, E, c]
    rw [hD, hOne, one_mul] at hstrict
    exact (not_lt_of_ge (min_le_left _ _)) hstrict
  have hBlocked (θ : Fin 1 → ℝ) (hθ : ∀ i, θ i = 1) :
      E.blocksCommittee {d} Finset.univ {c} θ 1 := by
    intro i _
    simp [hOne, hZero, hθ]
  refine ⟨E, c, d, hcd, hu, ha, rfl, ?_, ?_, ?_⟩
  · intro q
    exact ⟨⟨hfeas, hNoIntegral q _⟩, ⟨hfeas, hNoIntegral q _⟩,
      ⟨hfeas, fun D _ => hNoFractional D⟩,
      fun h => h.2 _ _ (hAffordableQ q) (hBlocked _ hfOne),
      fun h => h.2 _ _ (hAffordableQ q) (hBlocked _ fun _ => rfl)⟩
  · intro W _
    refine ⟨hAffordable, fun i => ?_⟩
    rw [hOne, hval, hfav]
    split <;> norm_num
  · intro i T
    simpa [hZero, hfOne] using hAll i T

end

end AdditamentPB
