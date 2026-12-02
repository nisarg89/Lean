import FairDivision.Cake.Allocation.Weights
import FairDivision.Cake.Model
import RandomizedProportionalCake.Upper.TrialTest
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semiring

/-! Weight, copy-roster, and interval accounting for the weighted recursion. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.SettlementLedger

open FairDivision.Cake

open scoped BigOperators

structure Parameters where
  γ : ℝ
  B : ℕ
  g : ℕ
  gamma_pos : 0 < γ
  gamma_le_half : γ ≤ 1 / 2
  passes : (1 - γ / 2) ^ B ≤ (1 / 256 : ℝ)
  groups : 12 * (B : ℝ) ≤ (1 / 256 : ℝ) * (g : ℝ)

abbrev η : ℝ := RandomizedProportionalCake.Upper.Parameters.η

def α : ℝ := 12 * η

def Parameters.cutoff (p : Parameters) : ℕ := ⌈2 * (p.g : ℝ) / η⌉₊

def Parameters.ζ (p : Parameters) : ℝ := min (p.γ * η / 2) ((1 - p.γ) ^ p.B)

def activeWeight {k : ℕ} (w : Weights k) (U : Finset (Agent k)) : ℝ :=
  ∑ i ∈ U, w i

def partSettled {k : ℕ} (U : Finset (Agent k)) (w x : Weights k) : Finset (Agent k) :=
  U.filter fun i => 0 < x i ∧ x i < w i

structure Ledger (k : ℕ) where
  passes : ℕ
  active : ℕ → Finset (Agent k)
  amounts : Fin passes → Weights k

def Ledger.W {k : ℕ} (L : Ledger k) (w : Weights k) (t : Fin L.passes) : ℝ :=
  activeWeight w (L.active t.val)

def Ledger.β {k : ℕ} (L : Ledger k) (p : Parameters) (w : Weights k)
    (t : Fin L.passes) : ℝ := p.γ * L.W w t

def Ledger.settled {k : ℕ} (L : Ledger k) (w : Weights k) (i : Agent k) : ℝ :=
  ∑ t : Fin L.passes, L.W w t * L.amounts t i

def Ledger.residual {k : ℕ} (L : Ledger k) (w : Weights k) : Weights k :=
  fun i => w i - L.settled w i

def Ledger.Valid {k : ℕ} (L : Ledger k) (p : Parameters) (w : Weights k) : Prop :=
  L.active 0 = Finset.univ ∧ L.passes ≤ p.B ∧
  (L.passes = p.B ∨ ((L.active L.passes).card : ℝ) < η * k) ∧
  ∀ t : Fin L.passes,
    let U := L.active t.val
    let x := L.amounts t
    let v : Weights k := fun i => w i / L.W w t
    η * k ≤ (U.card : ℝ) ∧
    L.active (t.val + 1) = U.filter (fun i => x i = 0) ∧
    (∀ i ∉ U, x i = 0) ∧
    (∀ i ∈ U, 0 ≤ x i ∧ x i ≤ v i) ∧ (∑ i, x i) = p.γ ∧
    (partSettled U v x).card ≤ 6 * (U.card / p.g + 1) ∧
    (∀ i ∈ partSettled U v x, x i ≤ 5 * v i / 8)

structure LedgerBounds {k : ℕ} (L : Ledger k) (p : Parameters) (w : Weights k)
    (a : ℝ) : Prop where
  passes_pos : 0 < L.passes
  active_shrink : ∀ t : Fin L.passes,
    ((L.active (t.val + 1)).card : ℝ) ≤ (1 - p.γ / 2) * (L.active t.val).card
  active_small : ((L.active L.passes).card : ℝ) ≤ η * k
  partial_small : ((Finset.univ.biUnion (fun t : Fin L.passes =>
    partSettled (L.active t.val) (fun i => w i / L.W w t) (L.amounts t))).card : ℝ) ≤ η * k
  round_size : ∀ t : Fin L.passes, 2 * p.g ≤ (L.active t.val).card
  local_weights : ∀ t : Fin L.passes,
    let U := L.active t.val
    let a' := a / L.W w t
    0 < a' ∧ (∑ i ∈ U, w i / L.W w t) = 1 ∧
      ∀ i ∈ U, a' ≤ w i / L.W w t ∧ w i / L.W w t ≤ 2 * a'
  local_attains_min : ∀ t : Fin L.passes,
    ∃ i ∈ L.active t.val, ∀ j ∈ L.active t.val, w i / L.W w t ≤ w j / L.W w t
  residual_range : ∀ i, L.residual w i = 0 ∨ 3 * a / 8 ≤ L.residual w i ∧
    L.residual w i ≤ 2 * a
  active_unchanged : ∀ i ∈ L.active L.passes, L.residual w i = w i
  residual_at_removal : ∀ (t : Fin L.passes) (i : Agent k), 0 < L.amounts t i →
    L.residual w i = w i - L.W w t * L.amounts t i
  residual_total : (1 - p.γ) ^ p.B ≤ ∑ i, L.residual w i
  residual_lt_one : (∑ i, L.residual w i) < 1
  recorded_total : (∑ t, L.β p w t) = 1 - ∑ i, L.residual w i
  recorded_lower : ∀ t, p.γ * η / 2 ≤ L.β p w t

def copies (a r : ℝ) : ℕ := if 0 < r then ⌊8 * r / (3 * a)⌋₊ else 0

abbrev Copy {k : ℕ} (a : ℝ) (r : Weights k) := Σ i : Agent k, Fin (copies a (r i))

def copyWeight {k : ℕ} (a : ℝ) (r : Weights k) (c : Copy a r) : ℝ :=
  r c.1 / ((∑ i, r i) * (copies a (r c.1) : ℝ))

def foldIntervals (p : Parameters) (Re : ℝ) : ℝ := 7 ^ p.B * (p.B : ℝ) * Re

def nodeIntervals (p : Parameters) (Re Me : ℝ) : ℝ :=
  max (4 * Me * p.cutoff) (7 * foldIntervals p Re)

def solverIntervals (p : Parameters) (Re Me : ℝ) : ℝ :=
  nodeIntervals p Re Me / (1 - 7 * α)

def nodeQueries (p : Parameters) (Rq Re Mq Me Cq : ℝ) : ℝ :=
  max (8 * Mq * (p.cutoff : ℝ) ^ 2)
    (p.B * Rq + p.B * Cq * (foldIntervals p Re + Re) +
      Cq * (foldIntervals p Re + solverIntervals p Re Me * α))

def solverQueries (p : Parameters) (Rq Re Mq Me Cq : ℝ) : ℝ :=
  nodeQueries p Rq Re Mq Me Cq / (1 - α)

private theorem eta_pos : 0 < η := by norm_num [Upper.Parameters.η]
private theorem eta_lt_one : η < 1 := by norm_num [Upper.Parameters.η]

/-- The round and weighted recursion use the same `γ`, `g`, and upper pass count. -/
def Parameters.ofRoundParameters (p : Upper.Parameters.RoundParameters)
    (hp : p.Valid) : Parameters :=
  ⟨p.γ, p.B, p.g, hp.gamma_pos, hp.gamma_le_half, hp.passes,
    (div_le_iff₀ eta_pos).mp hp.passes_le_g |>.trans_eq (mul_comm _ _)⟩

theorem trialWeights_of_balanced {k : ℕ} {w : Weights k} {a : ℝ} (hw : Balanced w a) :
    Upper.TrialTest.WeightsValid w a := ⟨hw.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

private theorem passes_pos (p : Parameters) : 0 < p.B := by
  by_contra! h
  have he : p.B = 0 := by omega
  have hh := p.passes
  rw [he] at hh
  norm_num at hh

private theorem groups_pos (p : Parameters) : 0 < (p.g : ℝ) := by
  have hB : 0 < (p.B : ℝ) := by exact_mod_cast passes_pos p
  have hp := p.groups
  by_contra! hg
  have he : (p.g : ℝ) = 0 := le_antisymm hg (Nat.cast_nonneg _)
  rw [he, mul_zero] at hp
  linarith only [hp, hB]

private theorem cutoff_bound (p : Parameters) : 2 * (p.g : ℝ) ≤ η * (p.cutoff : ℝ) := by
  unfold Parameters.cutoff
  have ht := (div_le_iff₀ eta_pos).mp (Nat.le_ceil (2 * (p.g : ℝ) / η))
  simpa only [mul_comm] using ht

private theorem weight_lower_all {k : ℕ} {w : Weights k} {a : ℝ} (hw : Balanced w a) :
    1 / 2 ≤ (k : ℝ) * a := by
  have hsum : (∑ i, w i) ≤ ∑ _ : Agent k, 2 * a :=
    Finset.sum_le_sum fun i _ => (hw.2.2.2.2 i).2
  rw [hw.2.2.2.1] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith only [hsum]

private theorem active_weight_lower {k : ℕ} {w : Weights k} {a : ℝ} (hw : Balanced w a)
    (U : Finset (Agent k)) : a * U.card ≤ activeWeight w U := by
  calc
    a * (U.card : ℝ) = ∑ _i ∈ U, a := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => (hw.2.2.2.2 i).1

private theorem active_nonempty {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ}
    {L : Ledger k} (hw : Balanced w a) (hL : L.Valid p w) (t : Fin L.passes) :
    (L.active t.val).Nonempty := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast hw.1
  exact Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos eta_pos hk).trans_le (hL.2.2.2 t).1))

private theorem W_pos {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ} {L : Ledger k}
    (hw : Balanced w a) (hL : L.Valid p w) (t : Fin L.passes) : 0 < L.W w t := by
  have hcard : 0 < ((L.active t.val).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (active_nonempty hw hL t))
  exact (mul_pos hw.2.1 hcard).trans_le (active_weight_lower hw _)

private theorem local_bound {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ} {L : Ledger k}
    (hw : Balanced w a) (hL : L.Valid p w) (t : Fin L.passes) :
    let U := L.active t.val
    let a' := a / L.W w t
    0 < a' ∧ (∑ i ∈ U, w i / L.W w t) = 1 ∧
      ∀ i ∈ U, a' ≤ w i / L.W w t ∧ w i / L.W w t ≤ 2 * a' := by
  dsimp only
  have hW := W_pos hw hL t
  refine ⟨div_pos hw.2.1 hW, ?_, fun i _ => ?_⟩
  · rw [← Finset.sum_div]
    change L.W w t / L.W w t = 1
    exact div_self hW.ne'
  · refine ⟨div_le_div_of_nonneg_right (hw.2.2.2.2 i).1 hW.le, ?_⟩
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hw.2.2.2.2 i).2 hW.le

private theorem ledger_passes_pos {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ}
    {L : Ledger k} (hw : Balanced w a) (hL : L.Valid p w) : 0 < L.passes := by
  by_contra! h
  have he : L.passes = 0 := by omega
  rcases hL.2.2.1 with hs | hs
  · rw [he] at hs
    exact (passes_pos p).ne' hs.symm
  · rw [he, hL.1, Finset.card_univ, Fintype.card_fin] at hs
    have hk : 0 < (k : ℝ) := by exact_mod_cast hw.1
    exact (mul_lt_of_lt_one_left hk eta_lt_one).not_gt hs

private theorem round_size_of_cutoff {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hk : p.cutoff ≤ k) (hL : L.Valid p w) (t : Fin L.passes) :
    2 * p.g ≤ (L.active t.val).card := by
  have hh := (cutoff_bound p).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) eta_pos.le)
  exact_mod_cast hh.trans (hL.2.2.2 t).1

private theorem rounds_active_inclusion {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hL : L.Valid p w) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ L.passes) : L.active t ⊆ L.active s := by
  induction t, hst using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ t hst ih =>
    have he := (hL.2.2.2 ⟨t, by omega⟩).2.1
    rw [he]
    exact (Finset.filter_subset _ _).trans (ih (by omega))

private theorem spend_nonneg {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hL : L.Valid p w) (t : Fin L.passes) (i : Agent k) : 0 ≤ L.amounts t i := by
  by_cases hi : i ∈ L.active t.val
  · exact ((hL.2.2.2 t).2.2.2.1 i hi).1
  · exact ((hL.2.2.2 t).2.2.1 i hi).ge

private theorem spend_active {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hL : L.Valid p w) (t : Fin L.passes) (i : Agent k) (hi : 0 < L.amounts t i) :
    i ∈ L.active t.val := by
  by_contra h
  exact hi.ne' ((hL.2.2.2 t).2.2.1 i h)

private theorem no_spend_after {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hL : L.Valid p w) {s t : Fin L.passes} (hlt : s < t) (i : Agent k)
    (hs : 0 < L.amounts s i) : L.amounts t i = 0 := by
  apply (hL.2.2.2 t).2.2.1 i
  intro hi
  have hprev := rounds_active_inclusion hL (show s.val + 1 ≤ t.val from hlt) t.isLt.le hi
  rw [(hL.2.2.2 s).2.1] at hprev
  exact hs.ne' (Finset.mem_filter.mp hprev).2

private theorem no_spend_other {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hL : L.Valid p w) {s t : Fin L.passes} (hne : s ≠ t) (i : Agent k)
    (hs : 0 < L.amounts s i) : L.amounts t i = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact no_spend_after hL h i hs
  · by_contra! hz
    have ht := lt_of_le_of_ne (spend_nonneg hL t i) (Ne.symm hz)
    exact hs.ne' (no_spend_after hL h i ht)

private theorem residual_at {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hL : L.Valid p w) (t : Fin L.passes) (i : Agent k) (hi : 0 < L.amounts t i) :
    L.residual w i = w i - L.W w t * L.amounts t i := by
  unfold Ledger.residual Ledger.settled
  congr 1
  refine Finset.sum_eq_single t (fun s _ hn => ?_) (fun hh => (hh (Finset.mem_univ _)).elim)
  rw [no_spend_other hL (Ne.symm hn) i hi, mul_zero]

private theorem residual_unchanged {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hL : L.Valid p w) (i : Agent k) (hi : i ∈ L.active L.passes) : L.residual w i = w i := by
  have hz (t : Fin L.passes) : L.amounts t i = 0 := by
    have hj := rounds_active_inclusion hL (show t.val + 1 ≤ L.passes from t.isLt) le_rfl hi
    rw [(hL.2.2.2 t).2.1] at hj
    exact (Finset.mem_filter.mp hj).2
  simp [Ledger.residual, Ledger.settled, hz]

private theorem active_if_no_spend {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hL : L.Valid p w) (i : Agent k) (hi : ∀ t, L.amounts t i = 0) : i ∈ L.active L.passes := by
  have hh (t : ℕ) (ht : t ≤ L.passes) : i ∈ L.active t := by
    induction t with
    | zero => rw [hL.1]; exact Finset.mem_univ _
    | succ t ih =>
      rw [(hL.2.2.2 ⟨t, by omega⟩).2.1]
      exact Finset.mem_filter.mpr ⟨ih (by omega), hi ⟨t, by omega⟩⟩
  exact hh _ le_rfl

private theorem residual_positive_kind {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ}
    {L : Ledger k} (hw : Balanced w a) (hL : L.Valid p w) (i : Agent k)
    (hi : 0 < L.residual w i) : i ∈ L.active L.passes ∨
      ∃ t : Fin L.passes, i ∈ partSettled (L.active t.val) (fun j => w j / L.W w t) (L.amounts t) := by
  by_cases h : ∃ t, 0 < L.amounts t i
  · obtain ⟨t, ht⟩ := h
    have hAct := spend_active hL t i ht
    have hu := ((hL.2.2.2 t).2.2.2.1 i hAct).2
    refine Or.inr ⟨t, Finset.mem_filter.mpr ⟨hAct, ht, lt_of_le_of_ne hu fun he => ?_⟩⟩
    have hW := W_pos hw hL t
    rw [residual_at hL t i ht, he, ← mul_div_assoc, mul_div_cancel_left₀ _ hW.ne', sub_self] at hi
    exact hi.false
  · exact Or.inl (active_if_no_spend hL i (fun t => le_antisymm
      (not_lt.mp (fun ht => h ⟨t, ht⟩)) (spend_nonneg hL t i)))

private theorem residual_bounds {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ}
    {L : Ledger k} (hw : Balanced w a) (hL : L.Valid p w) (i : Agent k) :
    L.residual w i = 0 ∨ 3 * a / 8 ≤ L.residual w i ∧ L.residual w i ≤ 2 * a := by
  by_cases h : ∃ t, 0 < L.amounts t i
  · obtain ⟨t, ht⟩ := h
    have hAct := spend_active hL t i ht
    have hu := ((hL.2.2.2 t).2.2.2.1 i hAct).2
    have hW := W_pos hw hL t
    rw [residual_at hL t i ht]
    rcases lt_or_eq_of_le hu with hu | hu
    · have hr := (hL.2.2.2 t).2.2.2.2.2.2 i (Finset.mem_filter.mpr ⟨hAct, ht, hu⟩)
      have hmul := mul_le_mul_of_nonneg_left hr hW.le
      rw [show L.W w t * (5 * (w i / L.W w t) / 8) = 5 * w i / 8 by
        field_simp [hW.ne']] at hmul
      have hlow := (hw.2.2.2.2 i).1
      refine Or.inr ⟨by linarith only [hmul, hlow], ?_⟩
      exact (sub_le_self _ (mul_nonneg hW.le ht.le)).trans (hw.2.2.2.2 i).2
    · rw [hu, ← mul_div_assoc, mul_div_cancel_left₀ _ hW.ne', sub_self]
      exact Or.inl rfl
  · have hz := active_if_no_spend hL i (fun t => le_antisymm
      (not_lt.mp (fun ht => h ⟨t, ht⟩)) (spend_nonneg hL t i))
    rw [residual_unchanged hL i hz]
    have hlo := (hw.2.2.2.2 i).1
    exact Or.inr ⟨by linarith [hw.2.1], (hw.2.2.2.2 i).2⟩

private theorem shrink_step {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ} {L : Ledger k}
    (hw : Balanced w a) (hL : L.Valid p w) (t : Fin L.passes) :
    ((L.active (t.val + 1)).card : ℝ) ≤ (1 - p.γ / 2) * (L.active t.val).card := by
  classical
  let U := L.active t.val
  let x := L.amounts t
  let removed := U.filter (fun i => x i ≠ 0)
  have hU : 0 < (U.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (active_nonempty hw hL t))
  have hW := W_pos hw hL t
  have hcard : (L.active (t.val + 1)).card + removed.card = U.card := by
    rw [(hL.2.2.2 t).2.1]
    exact Finset.card_filter_add_card_filter_not (s := U) fun i => x i = 0
  have hsum : (∑ i ∈ removed, x i) = p.γ := by
    apply (Finset.sum_subset (Finset.subset_univ removed) ?_).trans (hL.2.2.2 t).2.2.2.2.1
    intro i _ hi
    by_cases hu : i ∈ U
    · by_contra hz
      exact hi (Finset.mem_filter.mpr ⟨hu, hz⟩)
    · exact (hL.2.2.2 t).2.2.1 i hu
  have hmax (i : Agent k) (hi : i ∈ removed) : x i ≤ 2 / (U.card : ℝ) := by
    apply ((hL.2.2.2 t).2.2.2.1 i (Finset.mem_filter.mp hi).1).2.trans
    apply (div_le_div_iff₀ hW hU).2
    have hb := mul_le_mul_of_nonneg_right (hw.2.2.2.2 i).2 hU.le
    have hc := active_weight_lower hw U
    change a * U.card ≤ L.W w t at hc
    linarith only [hb, hc]
  have hγ : p.γ ≤ (removed.card : ℝ) * (2 / (U.card : ℝ)) := by
    rw [← hsum]
    exact (Finset.sum_le_sum hmax).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [← mul_div_assoc] at hγ
  have hlo := (le_div_iff₀ hU).mp hγ
  have hcar : ((L.active (t.val + 1)).card : ℝ) + (removed.card : ℝ) = U.card := by
    exact_mod_cast hcard
  change ((L.active (t.val + 1)).card : ℝ) ≤ (1 - p.γ / 2) * U.card
  linarith only [hlo, hcar]

private theorem active_final_bound {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ}
    {L : Ledger k} (hw : Balanced w a) (hL : L.Valid p w) :
    ((L.active L.passes).card : ℝ) ≤ η * k := by
  rcases hL.2.2.1 with he | hsmall
  · have hfactor : 0 ≤ 1 - p.γ / 2 := by linarith [p.gamma_le_half]
    have hstep (j : ℕ) (hj : j ≤ L.passes) :
        ((L.active j).card : ℝ) ≤ (1 - p.γ / 2) ^ j * (k : ℝ) := by
      induction j with
      | zero => simp [hL.1]
      | succ j ih =>
        calc
          _ ≤ (1 - p.γ / 2) * (L.active j).card := shrink_step hw hL ⟨j, hj⟩
          _ ≤ (1 - p.γ / 2) * ((1 - p.γ / 2) ^ j * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hfactor
          _ = _ := by rw [pow_succ]; ring
    exact (hstep _ le_rfl).trans (by
      rw [he]
      exact mul_le_mul_of_nonneg_right p.passes (Nat.cast_nonneg k))
  · exact hsmall.le

private def partialOwners {k : ℕ} (L : Ledger k) (w : Weights k) : Finset (Agent k) :=
  Finset.univ.biUnion (fun t : Fin L.passes =>
    partSettled (L.active t.val) (fun i => w i / L.W w t) (L.amounts t))

private theorem partial_final_bound {k : ℕ} {p : Parameters} {w : Weights k} {L : Ledger k}
    (hk : p.cutoff ≤ k) (hL : L.Valid p w) : ((partialOwners L w).card : ℝ) ≤ η * k := by
  have hg := groups_pos p
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hh := (cutoff_bound p).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) eta_pos.le)
  have hKg : (p.g : ℝ) ≤ k := by
    have := mul_le_mul_of_nonneg_right eta_lt_one.le hkR
    linarith only [hh, this]
  let X (t : Fin L.passes) :=
    partSettled (L.active t.val) (fun i => w i / L.W w t) (L.amounts t)
  have hb (t : Fin L.passes) : ((X t).card : ℝ) ≤ 12 * (k : ℝ) / p.g := by
    have hNat : (X t).card ≤ 6 * ((L.active t.val).card / p.g + 1) := (hL.2.2.2 t).2.2.2.2.2.1
    have hdiv : (((L.active t.val).card / p.g : ℕ) : ℝ) * (p.g : ℝ) ≤ k := by
      have hcard : (L.active t.val).card ≤ k := by
        simpa using Finset.card_le_univ (L.active t.val)
      exact_mod_cast (Nat.div_mul_le_self _ _).trans hcard
    apply (le_div_iff₀ hg).mpr
    have hmul := mul_le_mul_of_nonneg_right
      (show ((X t).card : ℝ) ≤ 6 * ((((L.active t.val).card / p.g : ℕ) : ℝ) + 1) by
        exact_mod_cast hNat) hg.le
    linarith only [hmul, hdiv, hKg]
  calc
    ((partialOwners L w).card : ℝ) ≤ ∑ t : Fin L.passes, ((X t).card : ℝ) := by
      exact_mod_cast (show (partialOwners L w).card ≤ ∑ t : Fin L.passes, (X t).card from
        Finset.card_biUnion_le)
    _ ≤ ∑ _ : Fin L.passes, 12 * (k : ℝ) / p.g := Finset.sum_le_sum (fun t _ => hb t)
    _ = (L.passes : ℝ) * (12 * (k : ℝ) / p.g) := by simp [nsmul_eq_mul]
    _ ≤ (p.B : ℝ) * (12 * (k : ℝ) / p.g) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL.2.1) (div_nonneg (by positivity) hg.le)
    _ ≤ η * k := by
      have H := mul_le_mul_of_nonneg_right p.groups hkR
      have he : (p.B : ℝ) * (12 * (k : ℝ) / p.g) =
          ((12 * (p.B : ℝ)) * k) / p.g := by ring
      rw [he]
      apply (div_le_iff₀ hg).mpr
      change (12 * (p.B : ℝ)) * k ≤ (η * k) * p.g
      change (12 * (p.B : ℝ)) * k ≤ (η * p.g) * k at H
      linarith only [H]

private theorem spend_le_drop {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ} {L : Ledger k}
    (hw : Balanced w a) (hL : L.Valid p w) (t : Fin L.passes) :
    activeWeight w (L.active (t.val + 1)) + L.β p w t ≤ L.W w t := by
  let U := L.active t.val
  let x := L.amounts t
  have hW := W_pos hw hL t
  have hsum : (∑ i ∈ U, x i) = p.γ :=
    (Finset.sum_subset (Finset.subset_univ U) (fun i _ hi => (hL.2.2.2 t).2.2.1 i hi)).trans
      (hL.2.2.2 t).2.2.2.2.1
  rw [(hL.2.2.2 t).2.1]
  change (∑ i ∈ U.filter (fun i => x i = 0), w i) + p.γ * L.W w t ≤ ∑ i ∈ U, w i
  rw [Finset.sum_filter, mul_comm p.γ, ← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hz : x i = 0
  · simp [hz]
  · simp only [ite_eq_right hz, zero_add]
    have hh := mul_le_mul_of_nonneg_left ((hL.2.2.2 t).2.2.2.1 i hi).2 hW.le
    rwa [← mul_div_assoc, mul_div_cancel_left₀ _ hW.ne'] at hh

private theorem sum_before_succ {b : ℕ} (f : Fin b → ℝ) (t : Fin b) :
    (∑ s : Fin b, if s.val < t.val + 1 then f s else 0) =
      (∑ s : Fin b, if s.val < t.val then f s else 0) + f t := by
  classical
  have he (s : Fin b) : (if s.val < t.val + 1 then f s else 0) =
      (if s.val < t.val then f s else 0) + (if s = t then f s else 0) := by
    rcases lt_trichotomy s t with hs | rfl | hs
    · have hh : s.val < t.val := hs
      simp [show s.val < t.val + 1 by omega, hh, hs.ne]
    · simp
    · have hh : t.val < s.val := hs
      simp [show ¬s.val < t.val + 1 by omega, show ¬s.val < t.val by omega, hs.ne.symm]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def remainingAt {k : ℕ} (L : Ledger k) (p : Parameters) (w : Weights k) (j : ℕ) : ℝ :=
  1 - ∑ s : Fin L.passes, if s.val < j then L.β p w s else 0

private theorem remaining_step {k : ℕ} (L : Ledger k) (p : Parameters) (w : Weights k)
    (t : Fin L.passes) :
    remainingAt L p w (t.val + 1) = remainingAt L p w t.val - L.β p w t := by
  unfold remainingAt
  rw [sum_before_succ]
  ring

private theorem active_le_remaining {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ} {L : Ledger k}
    (hw : Balanced w a) (hL : L.Valid p w) (j : ℕ) (hj : j ≤ L.passes) :
    activeWeight w (L.active j) ≤ remainingAt L p w j := by
  induction j with
  | zero => simp [remainingAt, hL.1, activeWeight, hw.2.2.2.1]
  | succ j ih =>
    let t : Fin L.passes := ⟨j, hj⟩
    change activeWeight w (L.active (t.val + 1)) ≤ remainingAt L p w (t.val + 1)
    rw [remaining_step]
    have hdrop := spend_le_drop hw hL t
    have hb : L.W w t ≤ remainingAt L p w t.val := ih (by omega)
    linarith only [hdrop, hb]

private theorem remaining_pow_bound {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ} {L : Ledger k}
    (hw : Balanced w a) (hL : L.Valid p w) (j : ℕ) (hj : j ≤ L.passes) :
    (1 - p.γ) ^ j ≤ remainingAt L p w j := by
  induction j with
  | zero => simp [remainingAt]
  | succ j ih =>
    let t : Fin L.passes := ⟨j, hj⟩
    have hW : L.W w t ≤ remainingAt L p w t.val := active_le_remaining hw hL _ (by omega)
    have hpay := mul_le_mul_of_nonneg_left hW p.gamma_pos.le
    have hfactor : 0 ≤ 1 - p.γ := by linarith [p.gamma_le_half]
    calc
      (1 - p.γ) ^ (j + 1) = (1 - p.γ) ^ j * (1 - p.γ) := pow_succ _ _
      _ ≤ remainingAt L p w j * (1 - p.γ) := mul_le_mul_of_nonneg_right (ih (by omega)) hfactor
      _ ≤ remainingAt L p w (j + 1) := by
        change remainingAt L p w t.val * (1 - p.γ) ≤ remainingAt L p w (t.val + 1)
        rw [remaining_step, Ledger.β]
        linarith only [hpay]

private theorem total_residual_eq {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ} {L : Ledger k}
    (hw : Balanced w a) (hL : L.Valid p w) :
    (∑ i, L.residual w i) = 1 - ∑ s, L.β p w s := by
  unfold Ledger.residual
  rw [Finset.sum_sub_distrib, hw.2.2.2.1]
  congr 1
  unfold Ledger.settled
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, (hL.2.2.2 t).2.2.2.2.1, Ledger.β, mul_comm]

private theorem recorded_lower_bound {k : ℕ} {p : Parameters} {w : Weights k} {a : ℝ} {L : Ledger k}
    (hw : Balanced w a) (hL : L.Valid p w) (t : Fin L.passes) :
    p.γ * η / 2 ≤ L.β p w t := by
  have ha := weight_lower_all hw
  have hW := active_weight_lower hw (L.active t.val)
  have hU := mul_le_mul_of_nonneg_left (hL.2.2.2 t).1 hw.2.1.le
  have hN := mul_le_mul_of_nonneg_left ha eta_pos.le
  have h : η / 2 ≤ L.W w t := by
    change a * ((L.active t.val).card : ℝ) ≤ L.W w t at hW
    linarith only [hW, hU, hN]
  have hp := mul_le_mul_of_nonneg_left h p.gamma_pos.le
  simpa only [Ledger.β, mul_div_assoc] using hp

/-- Tracks active-set shrinkage, partial settlements, and all residual weights. -/
theorem ledgerBounds {k : ℕ} (p : Parameters) (w : Weights k) (a : ℝ)
    (L : Ledger k) (hw : Balanced w a) (hk : p.cutoff ≤ k) (hL : L.Valid p w) :
    LedgerBounds L p w a := by
  have hp := ledger_passes_pos hw hL
  have hres := total_residual_eq hw hL
  have hconstant : 0 < p.γ * η / 2 := by positivity [p.gamma_pos, eta_pos]
  refine ⟨hp, shrink_step hw hL, active_final_bound hw hL, partial_final_bound hk hL,
    round_size_of_cutoff hk hL, local_bound hw hL, ?_, residual_bounds hw hL, residual_unchanged hL,
    residual_at hL, ?_, ?_, by linarith only [hres], recorded_lower_bound hw hL⟩
  · intro t
    exact Finset.exists_min_image _ _ (active_nonempty hw hL t)
  · have hoff : 1 - p.γ ≤ 1 := by linarith [p.gamma_pos]
    have hpos : 0 ≤ 1 - p.γ := by linarith [p.gamma_le_half]
    have hpows := pow_le_pow_of_le_one hpos hoff hL.2.1
    have hremain := remaining_pow_bound hw hL _ le_rfl
    have hall (t : Fin L.passes) : t.val < L.passes := t.isLt
    simp only [remainingAt, hall, ite_true] at hremain
    rw [← hres] at hremain
    exact hpows.trans hremain
  · have hsum : 0 < ∑ t, L.β p w t := Finset.sum_pos'
      (fun t _ => (hconstant.trans_le (recorded_lower_bound hw hL t)).le)
      ⟨⟨0, hp⟩, Finset.mem_univ _, hconstant.trans_le (recorded_lower_bound hw hL _)⟩
    linarith only [hres, hsum]

/-- The supplied lower bound need not be attained. Take the actual minimum. -/
theorem balanced_from_range {k : ℕ} (w : Weights k) (a : ℝ)
    (ha : 0 < a) (hsum : (∑ i, w i) = 1) (h : ∀ i, a ≤ w i ∧ w i ≤ 2 * a) :
    ∃ m, Balanced w m := by
  have hk : 0 < k := by
    by_contra! he
    have h0 : k = 0 := by omega
    subst k
    simp at hsum
  let i : Agent k := ⟨0, hk⟩
  obtain ⟨m, _, hMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Agent k)) w
    ⟨i, Finset.mem_univ i⟩
  refine ⟨w m, hk, ha.trans_le (h m).1, ⟨m, rfl⟩, hsum, fun j => ?_⟩
  exact ⟨hMin j (Finset.mem_univ _), (h j).2.trans (mul_le_mul_of_nonneg_left (h m).1 (by norm_num))⟩

/-- The minimum used by a round is attained among its active agents. -/
theorem activeBalanced {k : ℕ} (p : Parameters) (w : Weights k) (a : ℝ)
    (L : Ledger k) (hw : Balanced w a) (hL : L.Valid p w) (t : Fin L.passes)
    (e : Fin (L.active t.val).card ≃ {i : Agent k // i ∈ L.active t.val}) :
    ∃ m, Balanced (fun j => w (e j).val / L.W w t) m := by
  obtain ⟨ha, hsum, hrange⟩ := local_bound hw hL t
  refine balanced_from_range (fun j => w (e j).val / L.W w t) (a / L.W w t) ha ?_
    (fun j => hrange _ (e j).property)
  calc
    (∑ j, w (e j).val / L.W w t) = ∑ i : {i : Agent k // i ∈ L.active t.val}, w i / L.W w t :=
      e.sum_comp (fun i => w i / L.W w t)
    _ = ∑ i ∈ L.active t.val, w i / L.W w t :=
      Finset.sum_coe_sort (L.active t.val) (fun i : Agent k => w i / L.W w t)
    _ = 1 := hsum

private theorem copy_number_range {a r : ℝ} (ha : 0 < a)
    (hl : 3 * a / 8 ≤ r) (hu : r ≤ 2 * a) :
    0 < copies a r ∧ copies a r ≤ 6 ∧
      ((copies a r : ℕ) : ℝ) * (3 * a / 8) ≤ r ∧
      r ≤ ((copies a r : ℕ) : ℝ) * (3 * a / 4) := by
  let y := 8 * r / (3 * a)
  have hr : 0 < r := (by positivity : 0 < 3 * a / 8).trans_le hl
  have hdenom : 0 < 3 * a := by positivity
  have hy₁ : 1 ≤ y := (le_div_iff₀ hdenom).2 (by linarith only [hl])
  have hy₆ : y ≤ 6 := (div_le_iff₀ hdenom).2 (by linarith only [hu, ha])
  have he : copies a r = ⌊y⌋₊ := by simp [copies, hr, y]
  have hpos : 0 < copies a r := he.symm ▸ Nat.floor_pos.mpr hy₁
  have hlw := (le_div_iff₀ hdenom).mp (Nat.floor_le ((by norm_num : (0 : ℝ) ≤ 1).trans hy₁))
  have hup := (div_lt_iff₀ hdenom).mp (Nat.lt_floor_add_one y)
  have hnext : (⌊y⌋₊ : ℝ) + 1 ≤ 2 * (⌊y⌋₊ : ℝ) := by
    have hn : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hy₁)
    linarith only [hn]
  have htwo := mul_le_mul_of_nonneg_right hnext hdenom.le
  refine ⟨hpos, he.symm ▸ Nat.floor_le_of_le hy₆, ?_, ?_⟩ <;> rw [he]
  · linarith only [hlw]
  · linarith only [hup, htwo]

/-- The positive residuals split into at most six balanced copies per agent. -/
theorem residualCopyBounds {k : ℕ} (p : Parameters) (w : Weights k) (a : ℝ)
    (L : Ledger k) (hw : Balanced w a) (hk : p.cutoff ≤ k) (hL : L.Valid p w) :
    let r := L.residual w
    let R := ∑ i, r i
    (∀ i, (copies a (r i) = 0 ↔ r i = 0) ∧ copies a (r i) ≤ 6) ∧
    (∀ i, (∑ j : Fin (copies a (r i)), copyWeight a r ⟨i, j⟩) = r i / R) ∧
    (∑ c : Copy a r, copyWeight a r c) = 1 ∧
    (∀ c : Copy a r, 3 * a / (8 * R) ≤ copyWeight a r c ∧
      copyWeight a r c ≤ 3 * a / (4 * R)) ∧
    0 < Fintype.card (Copy a r) ∧ (Fintype.card (Copy a r) : ℝ) ≤ α * k ∧
    Fintype.card (Copy a r) < k := by
  classical
  let r := L.residual w
  let R := ∑ i, r i
  have hb := ledgerBounds p w a L hw hk hL
  have hR : 0 < R := (pow_pos (by linarith [p.gamma_le_half] : 0 < 1 - p.γ) _).trans_le hb.residual_total
  have hRng (i : Agent k) : r i = 0 ∨ 3 * a / 8 ≤ r i ∧ r i ≤ 2 * a := hb.residual_range i
  have ha' : 0 < 3 * a / 8 := div_pos (mul_pos (by norm_num) hw.2.1) (by norm_num)
  have hspec (i : Agent k) : (copies a (r i) = 0 ↔ r i = 0) ∧ copies a (r i) ≤ 6 := by
    rcases hRng i with hz | hr
    · simp [hz, copies]
    · obtain ⟨hn, hbound, _, _⟩ := copy_number_range hw.2.1 hr.1 hr.2
      exact ⟨iff_of_false hn.ne' (ha'.trans_le hr.1).ne', hbound⟩
  have hamt (i : Agent k) : (∑ j : Fin (copies a (r i)), copyWeight a r ⟨i, j⟩) = r i / R := by
    change (∑ _ : Fin (copies a (r i)), r i / (R * (copies a (r i) : ℝ))) = r i / R
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h : copies a (r i) = 0
    · rw [h, (hspec i).1.mp h]
      simp
    · have hM : (copies a (r i) : ℝ) ≠ 0 := by exact_mod_cast h
      field_simp [hR.ne', hM]
  have hsum : (∑ c : Copy a r, copyWeight a r c) = 1 := by
    rw [Fintype.sum_sigma]
    simp only [hamt]
    rw [← Finset.sum_div]
    exact div_self hR.ne'
  have hscaled (c : Copy a r) : 3 * a / (8 * R) ≤ copyWeight a r c ∧
      copyWeight a r c ≤ 3 * a / (4 * R) := by
    have hM : (0 : ℝ) < copies a (r c.1) := by
      exact_mod_cast (Fin.pos c.2)
    have hr : 3 * a / 8 ≤ r c.1 ∧ r c.1 ≤ 2 * a := by
      rcases hRng c.1 with h | h
      · have hz := (hspec c.1).1.mpr h
        exact (hM.ne' (by exact_mod_cast hz)).elim
      · exact h
    obtain ⟨_, _, hl, hu⟩ := copy_number_range hw.2.1 hr.1 hr.2
    have hM' : 0 < R * (copies a (r c.1) : ℝ) := mul_pos hR hM
    have hl' : 3 * a / (8 * R) * (R * (copies a (r c.1) : ℝ)) =
        (copies a (r c.1) : ℝ) * (3 * a / 8) := by field_simp [hR.ne']
    have hu' : 3 * a / (4 * R) * (R * (copies a (r c.1) : ℝ)) =
        (copies a (r c.1) : ℝ) * (3 * a / 4) := by field_simp [hR.ne']
    change _ ≤ r c.1 / (R * (copies a (r c.1) : ℝ)) ∧
       r c.1 / (R * (copies a (r c.1) : ℝ)) ≤ _
    exact ⟨(le_div_iff₀ hM').2 (hl' ▸ hl), (div_le_iff₀ hM').2 (hu' ▸ hu)⟩
  have hCardPos : 0 < Fintype.card (Copy a r) := by
    have hex : ∃ i, r i ≠ 0 := by
      by_contra! hz
      simp [R, hz] at hR
    obtain ⟨i, hi⟩ := hex
    have hc : copies a (r i) ≠ 0 := fun h => hi ((hspec i).1.mp h)
    exact Fintype.card_pos_iff.mpr ⟨⟨i, ⟨0, Nat.pos_of_ne_zero hc⟩⟩⟩
  let U := L.active L.passes ∪ partialOwners L w
  have hOutside (i : Agent k) (hi : i ∉ U) : copies a (r i) = 0 := by
    by_contra! h
    have hr : 0 < r i := by
      rcases hRng i with hz | hr
      · exact (h ((hspec i).1.mpr hz)).elim
      · exact ha'.trans_le hr.1
    rcases residual_positive_kind hw hL i hr with hactive | ⟨t, hpartial⟩
    · exact hi (Finset.mem_union_left _ hactive)
    · exact hi (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hpartial⟩))
  have hn : Fintype.card (Copy a r) ≤ 6 * U.card := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_subset (Finset.subset_univ U) (fun i _ hi => hOutside i hi)]
    exact (Finset.sum_le_sum (fun i _ => (hspec i).2)).trans_eq (by simp [Nat.mul_comm])
  have hK : (Fintype.card (Copy a r) : ℝ) ≤ α * k := by
    have hs : (U.card : ℝ) ≤ ((L.active L.passes).card : ℝ) + ((partialOwners L w).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (L.active L.passes) (partialOwners L w)
    have hnr : (Fintype.card (Copy a r) : ℝ) ≤ 6 * (U.card : ℝ) := by exact_mod_cast hn
    have hp := hb.partial_small
    change ((partialOwners L w).card : ℝ) ≤ η * k at hp
    unfold α
    linarith only [hnr, hs, hb.active_small, hp]
  have ha : α < 1 := by norm_num [α, Upper.Parameters.η]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hw.1
  exact ⟨hspec, hamt, hsum, hscaled, hCardPos, hK,
    Nat.cast_lt.mp (hK.trans_lt (mul_lt_of_lt_one_left hkR ha))⟩

/-- Both sides of each combination have a uniformly positive fraction. -/
theorem mixRatios {k : ℕ} (p : Parameters) (w : Weights k) (a : ℝ)
    (L : Ledger k) (hw : Balanced w a) (hk : p.cutoff ≤ k) (hL : L.Valid p w) :
    let ratio := 1 - ∑ i, L.residual w i
    (0 < p.ζ ∧ p.ζ ≤ ratio ∧ ratio ≤ 1 - p.ζ) ∧
    ∀ t : Fin L.passes, 0 < t.val →
      let acc := ∑ s : Fin L.passes, if s.val < t.val then L.β p w s else 0
      p.ζ ≤ acc / (acc + L.β p w t) ∧ acc / (acc + L.β p w t) ≤ 1 - p.ζ := by
  dsimp only
  classical
  have h := ledgerBounds p w a L hw hk hL
  have hconst : 0 < p.γ * η / 2 := by positivity [p.gamma_pos, eta_pos]
  have hres0 : 0 < (1 - p.γ) ^ p.B := pow_pos (by linarith [p.gamma_le_half]) _
  have hζ : 0 < p.ζ := lt_min hconst hres0
  have hζlow : p.ζ ≤ p.γ * η / 2 := min_le_left _ _
  have hζres : p.ζ ≤ ∑ i, L.residual w i := (min_le_right _ _).trans h.residual_total
  have hβ (t : Fin L.passes) : p.ζ ≤ L.β p w t := hζlow.trans (h.recorded_lower t)
  have hβnonneg (t : Fin L.passes) : 0 ≤ L.β p w t := hζ.le.trans (hβ t)
  let z : Fin L.passes := ⟨0, h.passes_pos⟩
  have htotal1 : (∑ t, L.β p w t) ≤ 1 := by
    rw [h.recorded_total]
    linarith only [h.residual_total, hres0]
  have hLower : p.ζ ≤ 1 - ∑ i, L.residual w i := by
    rw [← h.recorded_total]
    exact (hβ z).trans (Finset.single_le_sum (fun t _ => hβnonneg t) (Finset.mem_univ z))
  refine ⟨⟨hζ, hLower, by linarith only [hζres]⟩, ?_⟩
  intro t ht
  let acc : ℝ := ∑ s : Fin L.passes, if s.val < t.val then L.β p w s else 0
  have hacc : p.ζ ≤ acc := by
    have hsum : (if z.val < t.val then L.β p w z else 0) ≤ acc := by
      apply Finset.single_le_sum (a := z) (s := Finset.univ) (f := fun s =>
        if s.val < t.val then L.β p w s else 0) _ (Finset.mem_univ z)
      intro s _
      split
      · exact hβnonneg s
      · exact le_rfl
    exact (hβ z).trans (by simpa only [ite_eq_left (show z.val < t.val from ht)] using hsum)
  have hden : acc + L.β p w t ≤ 1 := by
    have hs : acc + L.β p w t ≤ ∑ s, L.β p w s := by
      unfold acc
      rw [← sum_before_succ]
      apply Finset.sum_le_sum
      intro s _
      split
      · exact le_rfl
      · exact hβnonneg s
    exact hs.trans htotal1
  have hpos : 0 < acc + L.β p w t := add_pos (hζ.trans_le hacc) (hζ.trans_le (hβ t))
  have hmul : p.ζ * (acc + L.β p w t) ≤ p.ζ := mul_le_of_le_one_right hζ.le hden
  refine ⟨(le_div_iff₀ hpos).mpr (hmul.trans hacc), (div_le_iff₀ hpos).mpr ?_⟩
  linarith only [hmul.trans (hβ t)]

/-- Bounds for the base case, the provisional fold, and the last combination. -/
theorem intervalBudget (p : Parameters) (Re Me : ℝ) (hRe : 0 ≤ Re) (hMe : 0 ≤ Me) :
    0 < 1 - 7 * α ∧
    (∀ k : ℕ, k ≤ p.cutoff → 4 * Me * (k : ℝ) ^ 2 ≤ solverIntervals p Re Me * k) ∧
    (∀ (k passes : ℕ) (tally : ℕ → ℝ), 0 < passes → passes ≤ p.B →
      tally 0 ≤ Re * k →
      (∀ t < passes - 1, tally (t + 1) ≤ 7 * (tally t + Re * k)) →
      tally (passes - 1) ≤ foldIntervals p Re * k) ∧
    ∀ (k : ℕ) (folded recursive : ℝ), folded ≤ foldIntervals p Re * k →
      recursive ≤ solverIntervals p Re Me * (α * k) →
      7 * (folded + recursive) ≤ solverIntervals p Re Me * k := by
  have hpos : 0 < 1 - 7 * α := by norm_num [α, Upper.Parameters.η]
  have hle : 1 - 7 * α ≤ 1 := by norm_num [α, Upper.Parameters.η]
  have hNode : 0 ≤ nodeIntervals p Re Me :=
    (by positivity : (0 : ℝ) ≤ 4 * Me * (p.cutoff : ℝ)).trans (le_max_left _ _)
  have hSolver : nodeIntervals p Re Me ≤ solverIntervals p Re Me :=
    (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right hNode hle)
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro k hk
    have hm : 4 * Me * (k : ℝ) ≤ 4 * Me * (p.cutoff : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)
    have hbase : 4 * Me * (k : ℝ) ≤ solverIntervals p Re Me :=
      hm.trans ((le_max_left _ _).trans hSolver)
    calc
      _ = (4 * Me * (k : ℝ)) * (k : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg _)
  · intro k passes tally hpasses hCap hBase hStep
    let X := Re * (k : ℝ)
    have hX : 0 ≤ X := mul_nonneg hRe (Nat.cast_nonneg _)
    have hbound (t : ℕ) (ht : t ≤ passes - 1) : tally t ≤ (7 : ℝ)^t * ((t : ℝ) + 1) * X := by
      induction t with
      | zero => simpa using hBase
      | succ t ih =>
        have hPow : (1 : ℝ) ≤ 7^t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 7)
        have hScale : X ≤ (7 : ℝ)^t * X := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hPow hX
        calc
          tally (t + 1) ≤ 7 * (tally t + X) := hStep t (by omega)
          _ ≤ 7 * ((7 : ℝ)^t * ((t : ℝ) + 1) * X + (7 : ℝ)^t * X) :=
            mul_le_mul_of_nonneg_left (add_le_add (ih (by omega)) hScale) (by norm_num)
          _ = _ := by simp only [pow_succ, Nat.cast_succ]; ring
    have hExp : (7 : ℝ)^(passes - 1) ≤ (7 : ℝ)^p.B :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hTally : ((passes - 1 : ℕ) : ℝ) + 1 ≤ p.B := by
      exact_mod_cast (show passes - 1 + 1 ≤ p.B by omega)
    calc
      _ ≤ (7 : ℝ)^(passes - 1) * (((passes - 1 : ℕ) : ℝ) + 1) * X := hbound _ le_rfl
      _ ≤ (7 : ℝ)^p.B * (p.B : ℝ) * X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hExp hTally (by positivity) (by positivity)) hX
      _ = _ := by unfold X foldIntervals; ring
  · intro k folded recursive hF hR
    have hFold : 7 * foldIntervals p Re ≤ nodeIntervals p Re Me := le_max_right _ _
    have hF' := mul_le_mul_of_nonneg_right hFold (Nat.cast_nonneg (α := ℝ) k)
    have he : solverIntervals p Re Me * (1 - 7 * α) = nodeIntervals p Re Me :=
      div_mul_cancel₀ _ hpos.ne'
    calc
      _ ≤ 7 * (foldIntervals p Re * (k : ℝ) + solverIntervals p Re Me * (α * k)) :=
        mul_le_mul_of_nonneg_left (add_le_add hF hR) (by norm_num)
      _ ≤ nodeIntervals p Re Me * (k : ℝ) + 7 * solverIntervals p Re Me * (α * k) := by
        linarith only [hF']
      _ = _ := by rw [← he]; ring

end RandomizedProportionalCake.Upper.SettlementLedger
