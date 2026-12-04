import Voting.ParticipatoryBudgeting.Core
import Voting.Ordinal.Opposition

/-! The reduction from ordinal opposition to disjoint justified objections. -/

set_option autoImplicit false

namespace AdditamentPB
namespace Ordinal

open Finset
open scoped BigOperators

noncomputable section

variable {n m r k : ℕ}

/-- The original candidate associated with a copy. -/
def original (x : Fin (m * r)) : Fin m := (finProdFinEquiv.symm x : Fin m × Fin r).1

/-- The `r` distinct copies of one candidate. -/
def copies (c : Fin m) : Finset (Fin (m * r)) :=
  Finset.univ.image (fun j : Fin r => finProdFinEquiv (c, j))

/-- Candidates represented by a committee of copies. -/
def represented (W : Finset (Fin (m * r))) : Finset (Fin m) :=
  W.image original

/-- A copy election with utility one at each voter's top-ranked original candidate. -/
def copyElection (P : Profile n m) (hn : 0 < n) (hm : 0 < m)
    (hr : 0 < r) (hk : 0 < k) {L : ℝ} (hL : 1 < L) : Election n (m * r) where
  voters_pos := hn
  candidates_pos := Nat.mul_pos hm hr
  cost := fun _ => 1
  cost_pos := fun _ => zero_lt_one
  budget := (k : ℝ)
  budget_pos := by exact_mod_cast hk
  utility := fun i x => (1 / L) ^ rankDistance P i (original x)
  utility_nonneg := fun _ _ => pow_nonneg (by positivity) _
  utility_le_one := fun _ _ => pow_le_one₀ (by positivity)
    ((div_le_iff₀ (zero_lt_one.trans hL)).mpr (by simpa using hL.le))
  utility_attains_one := by
    intro i
    obtain ⟨c, hc⟩ := exists_rankDistance_zero P hm i
    refine ⟨finProdFinEquiv (c, ⟨0, hr⟩), ?_⟩
    simp [original, hc]

theorem mem_copies_iff (c : Fin m) (x : Fin (m * r)) :
    x ∈ (copies c : Finset (Fin (m * r))) ↔ original x = c := by
  unfold copies
  constructor
  · rintro hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simp [original]
  · intro hx
    let p := finProdFinEquiv.symm x
    have hp : p.1 = c := hx
    apply Finset.mem_image.mpr
    refine ⟨p.2, Finset.mem_univ _, ?_⟩
    rw [← hp]
    exact finProdFinEquiv.apply_symm_apply x

theorem copies_card (c : Fin m) : (copies c : Finset (Fin (m * r))).card = r := by
  have hinj : Function.Injective (fun j : Fin r => finProdFinEquiv (c, j)) := by
    intro a b hab
    exact congrArg Prod.snd (finProdFinEquiv.injective hab)
  simp [copies, Finset.card_image_of_injective _ hinj]

theorem copies_disjoint {W : Finset (Fin (m * r))} {c : Fin m}
    (hc : c ∉ represented W) : Disjoint W (copies c) := by
  apply Finset.disjoint_left.mpr
  intro x hx ht
  exact hc (Finset.mem_image.mpr ⟨x, hx, (mem_copies_iff c x).mp ht⟩)

/-- Lemma 22, using only affordable proposals consisting of all copies of an outsider. -/
theorem copy_reduction (P : Profile n m) (hn : 0 < n) (hm : 0 < m)
    (hr : 2 ≤ r) (hrk : r ≤ k) (hk : 0 < k) {α L : ℝ}
    (hα₁ : 1 ≤ α) (hαr : α < (r : ℝ)) (hL : 1 < L)
    (hLarge : α * (k : ℝ) / ((r : ℝ) - α) < L)
    (q : Quota) (W : Finset (Fin (m * r))) :
    let E := copyElection P hn hm (by omega : 0 < r) hk hL
    E.feasible W →
      (∀ S c, c ∉ represented W → E.affordableCommittee q S (copies c) →
        ¬ E.blocksCommittee W S (copies c) (fun i => E.favoriteIn i W (copies c)) α) →
      (represented W).Nonempty ∧ (represented W).card ≤ k ∧
        ∀ c ∉ represented W,
          ¬ E.affordableCommittee q (opposition P (represented W) c) (copies c) := by
  dsimp only
  intro hW hNoBlock
  let E := copyElection P hn hm (by omega : 0 < r) hk hL
  have hunit : E.unitCosts := fun _ => rfl
  have hcardW : W.card ≤ k := by
    have h : E.costOf W ≤ (k : ℝ) := hW
    rw [E.costOf_eq_card hunit] at h
    exact_mod_cast h
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hbase : 0 < 1 / L := div_pos zero_lt_one hL₀
  have hbase₁ : 1 / L ≤ 1 := (div_le_iff₀ hL₀).mpr (by simpa using hL.le)
  have hthreshold : α * ((k : ℝ) / L + 1) < (r : ℝ) := by
    have h := (div_lt_iff₀ (sub_pos.mpr hαr)).mp hLarge
    calc
      α * ((k : ℝ) / L + 1) = (α * (k : ℝ) + α * L) / L := by
        field_simp
      _ < r := (div_lt_iff₀ hL₀).mpr (by linarith)
  have unaffordable (c : Fin m) (hc : c ∉ represented W) :
      ¬ E.affordableCommittee q (opposition P (represented W) c) (copies c) := by
    intro hAff
    apply hNoBlock (opposition P (represented W) c) c hc hAff
    intro i hi
    let v : ℝ := (1 / L) ^ rankDistance P i c
    have hv : 0 < v := pow_pos hbase _
    have hcopy_eq (x : Fin (m * r)) (hx : x ∈ copies c) :
        E.utility i x = v := by
      change (1 / L) ^ rankDistance P i (original x) = v
      rw [(mem_copies_iff c x).mp hx]
    have hW_bound (x : Fin (m * r)) (hx : x ∈ W) :
        E.utility i x ≤ v / L := by
      have hmem : original x ∈ represented W := Finset.mem_image_of_mem original hx
      have hp : MetricDistortion.prefers (P i) c (original x) :=
        (mem_opposition_iff P _ c i).mp hi _ hmem
      have hlt := rankDistance_lt_of_prefers P hp
      change (1 / L) ^ rankDistance P i (original x) ≤ v / L
      calc
        _ ≤ (1 / L) ^ (rankDistance P i c + 1) :=
          pow_right_anti₀ hbase.le hbase₁ (Nat.succ_le_of_lt hlt)
        _ = _ := by rw [pow_succ, ← div_eq_mul_one_div]
    have hsumW : E.value i W ≤ ((k : ℝ) / L) * v := by
      change (∑ x ∈ W, E.utility i x) ≤ _
      calc
        _ ≤ ∑ _x ∈ W, v / L := Finset.sum_le_sum hW_bound
        _ = (W.card : ℝ) * (v / L) := by simp
        _ ≤ (k : ℝ) * (v / L) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardW) (div_nonneg hv.le hL₀.le)
        _ = _ := by ring
    have hsumT : E.value i (copies c) = (r : ℝ) * v := by
      change (∑ x ∈ copies c, E.utility i x) = _
      calc
        _ = ∑ _x ∈ (copies c : Finset (Fin (m * r))), v :=
          Finset.sum_congr rfl hcopy_eq
        _ = _ := by simp [copies_card]
    have hfav : E.favoriteIn i W (copies c) ≤ v :=
      E.favoriteIn_le_of_forall i hv.le fun x hx => (hcopy_eq x (Finset.mem_sdiff.mp hx).1).le
    have hstrong : α * (E.value i W + E.favoriteIn i W (copies c)) <
        E.value i (copies c) := by
      rw [hsumT]
      calc
        _ ≤ α * ((((k : ℝ) / L) + 1) * v) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hα₁)
          linarith
        _ = (α * (((k : ℝ) / L) + 1)) * v := by ring
        _ < _ := mul_lt_mul_of_pos_right hthreshold hv
    have hnonneg := (E.value_nonneg i W).trans
      (le_add_of_nonneg_right (E.favoriteIn_nonneg i W (copies c)))
    have hminor : E.value i W ≤ α * (E.value i W + E.favoriteIn i W (copies c)) :=
      (le_add_of_nonneg_right (E.favoriteIn_nonneg i W (copies c))).trans
        (le_mul_of_one_le_left hnonneg hα₁)
    exact ⟨hminor.trans_lt hstrong, hstrong.le⟩
  refine ⟨?_, Finset.card_image_le.trans hcardW, unaffordable⟩
  by_contra he
  have hH : represented W = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
  let c : Fin m := ⟨0, hm⟩
  have hc : c ∉ represented W := by simp [hH]
  have ha : E.affordableCommittee .hare Finset.univ (copies c) := by
    refine ⟨Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩, ?_⟩
    change (n : ℝ) / (k : ℝ) * E.costOf (copies c) ≤ (Finset.univ.card : ℝ)
    rw [E.costOf_eq_card hunit, copies_card, Finset.card_univ, Fintype.card_fin]
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
    have hdiv : (n : ℝ) / (k : ℝ) * (k : ℝ) = (n : ℝ) := div_mul_cancel₀ _ hk₀.ne'
    calc
      _ ≤ (n : ℝ) / (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hrk) (div_nonneg (Nat.cast_nonneg n) hk₀.le)
      _ = _ := hdiv
  apply unaffordable c hc
  rw [hH, opposition_empty]
  cases q with
  | hare => exact ha
  | droop => exact E.affordableCommittee_droop_of_hare ha

/-- Theorem 3, with unit costs, budget 34, and disjoint blocking proposals at both quotas. -/
theorem lower_bound_of_budget34_obstruction {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α < 2)
    (hobstruction : ∃ (n m : ℕ) (P : Profile n m), 0 < n ∧ 34 < m ∧
      ∀ H : Finset (Fin m), H.card = 34 → ¬ Undominated P ((2 : ℝ) / 34) H) :
    ∃ (n m : ℕ) (E : Election n m), E.unitCosts ∧ E.budget = 34 ∧
      ∀ W, E.feasible W → ∃ S T, Disjoint W T ∧
        E.affordableCommittee .hare S T ∧ E.affordableCommittee .droop S T ∧
        E.blocksCommittee W S T (fun i => E.favoriteIn i W T) α := by
  obtain ⟨n, m, P, hn, hm, hObstruct⟩ := hobstruction
  let L := max 1 (α * 34 / (2 - α)) + 1
  have hL : 1 < L := by dsimp [L]; linarith [le_max_left (1 : ℝ) (α * 34 / (2 - α))]
  have hLarge : α * 34 / (2 - α) < L := by
    dsimp [L]
    linarith [le_max_right (1 : ℝ) (α * 34 / (2 - α))]
  have hm₀ : 0 < m := by omega
  have h₂ : 0 < 2 := by decide
  have h34 : 0 < 34 := by decide
  let E := copyElection (r := 2) (k := 34) P hn hm₀ h₂ h34 hL
  have hprice : E.unitCosts := fun _ => rfl
  refine ⟨n, m * 2, E, hprice, by norm_num [E, copyElection], fun W hW => ?_⟩
  by_contra hnone
  have hNoCopies (S : Finset (Fin n)) (c : Fin m) (hc : c ∉ represented W)
      (haff : E.affordableCommittee .hare S (copies c)) :
      ¬ E.blocksCommittee W S (copies c) (fun i => E.favoriteIn i W (copies c)) α := by
    intro hb
    exact hnone ⟨S, copies c, copies_disjoint hc, haff, E.affordableCommittee_droop_of_hare haff, hb⟩
  obtain ⟨hne, hcard, hout⟩ := copy_reduction (r := 2) (k := 34) P hn hm₀
    (by decide) (by decide) h34 hα₁ (by exact_mod_cast hα₂) hL
    (by exact_mod_cast hLarge) .hare W hW hNoCopies
  have hU : Undominated P ((2 : ℝ) / 34) (represented W) := by
    refine ⟨hne, fun c hc => lt_of_not_ge fun hge => hout c hc ?_⟩
    let S := opposition P (represented W) c
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
    have hS : 0 < (S.card : ℝ) := (mul_pos (by norm_num) hn₀).trans_le hge
    refine ⟨Finset.card_pos.mp (by exact_mod_cast hS), ?_⟩
    change (n : ℝ) / 34 * E.costOf (copies c) ≤ (S.card : ℝ)
    rw [E.costOf_eq_card hprice, copies_card]
    push_cast
    linarith
  obtain ⟨H, hsub, hH⟩ := exists_extension_card hcard hm.le
  exact hObstruct H hH (hU.mono hsub)

/-- Theorem 4, using one factor for all unit-cost additive elections. -/
theorem exists_four_over_k_undominated {α : ℝ} (hα₁ : 1 ≤ α) (hα₄ : α < 4)
    (hcore : ∀ (n m : ℕ) (E : Election n m), E.unitCosts → ∃ W, E.justifiedCore .hare α W)
    {n m k : ℕ} (P : Profile n m) (hn : 0 < n) (hk : 0 < k) (hkm : k ≤ m) :
    ∃ H : Finset (Fin m), H.card = k ∧ Undominated P ((4 : ℝ) / (k : ℝ)) H := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  by_cases hsmall : k < 4
  · apply exists_undominated_of_one_lt P hn hk hkm
    apply (lt_div_iff₀ hk₀).mpr
    rw [one_mul]
    exact_mod_cast hsmall
  have hrk : 4 ≤ k := le_of_not_gt hsmall
  have hm : 0 < m := hk.trans_le hkm
  let L := max 1 (α * (k : ℝ) / (4 - α)) + 1
  have hL : 1 < L := by dsimp [L]; linarith [le_max_left (1 : ℝ) (α * (k : ℝ) / (4 - α))]
  have hLarge : α * (k : ℝ) / (4 - α) < L := by
    dsimp [L]
    linarith [le_max_right (1 : ℝ) (α * (k : ℝ) / (4 - α))]
  let E := copyElection (r := 4) P hn hm (by decide) hk hL
  have hunit : E.unitCosts := fun _ => rfl
  obtain ⟨W, hW⟩ := hcore n (m * 4) E hunit
  obtain ⟨hne, hcard, hout⟩ := copy_reduction (r := 4) P hn hm
    (by decide) hrk hk hα₁ (by exact_mod_cast hα₄) hL
    (by exact_mod_cast hLarge) .hare W hW.1 (fun S c _ haff => hW.2 S (copies c) haff)
  have hU : Undominated P ((4 : ℝ) / (k : ℝ)) (represented W) := by
    refine ⟨hne, fun c hc => lt_of_not_ge fun hge => hout c hc ?_⟩
    let S := opposition P (represented W) c
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
    have hS : 0 < (S.card : ℝ) := (mul_pos (div_pos (by norm_num) hk₀) hn₀).trans_le hge
    refine ⟨Finset.card_pos.mp (by exact_mod_cast hS), ?_⟩
    change (n : ℝ) / (k : ℝ) * E.costOf (copies c) ≤ (S.card : ℝ)
    rw [E.costOf_eq_card hunit, copies_card]
    have he : (n : ℝ) / (k : ℝ) * (4 : ℝ) = 4 / (k : ℝ) * (n : ℝ) := by ring
    simpa only [Nat.cast_ofNat, he] using hge
  obtain ⟨H, hsub, hH⟩ := exists_extension_card hcard hkm
  exact ⟨H, hH, hU.mono hsub⟩

end

end Ordinal
end AdditamentPB
