import FairDivision.Cake.Allocation.FiniteRank
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite thresholds and reference ranks

`Tuple.sort` on the order dual gives the sorted permutation and its order law.
`Fin.card_Iic` and `Fin.card_Iio` then certify the counts. The published
`orderedPrefix_spec` gives subset and size, but does not compare scores.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.Thresholds

open FairDivision.Cake.FiniteRank

open scoped BigOperators

/-- Descending scores, with the tuple sort's index tie-break. -/
inductive Kind
  | cake
  | burntCake

structure MassTable (k b : ℕ) where
  mass : Fin k → Fin b → ℝ
  nonneg : ∀ i j, 0 ≤ mass i j
  row_total : ∀ i, (∑ j, mass i j) = 1

def MassTable.mean {k b : ℕ} (M : MassTable k b) (j : Fin b) : ℝ :=
  (∑ i, M.mass i j) / k

def δ : ℝ := 1 / (8192 * 8192)

def better (kind : Kind) (v : ℝ) : ℝ := match kind with
  | .cake => v
  | .burntCake => -v

def Threshold {k b : ℕ} (kind : Kind) (M : MassTable k b) (θ : Fin b → ℝ) : Prop :=
  ∀ j, δ * (k : ℝ) ≤ ((Finset.univ.filter fun i => better kind (θ j) ≤
    better kind (M.mass i j)).card : ℝ) ∧
    ((Finset.univ.filter fun i => better kind (θ j) < better kind (M.mass i j)).card : ℝ) < δ * k

@[simp] theorem threshold_empty_agents {b : ℕ} (kind : Kind) (M : MassTable 0 b)
    (θ : Fin b → ℝ) : Threshold kind M θ ↔ b = 0 := by
  constructor
  · intro ht
    by_contra hb
    have hs := (ht ⟨0, Nat.pos_of_ne_zero hb⟩).2
    simp at hs
  · rintro rfl j
    exact Fin.elim0 j

/-- A positive level at most `n` determines the zero-based position `⌈level⌉₊ - 1`. -/
theorem threshold_exists {k b : ℕ} (kind : Kind) (M : MassTable k b) (hk : 0 < k) :
    ∃ θ, Threshold kind M θ ∧ ∀ j,
      match kind with
      | .cake => θ j ≤ M.mean j / δ
      | .burntCake => θ j ≤ M.mean j / (1 - δ) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : 0 < 1 - δ := by norm_num [δ]
  have hlevel := mul_le_of_le_one_left hkR.le (show δ ≤ 1 by linarith)
  obtain ⟨r, hwr, hsr⟩ := exists_quantile_position (mul_pos hδ hkR) hlevel
  let score (j : Fin b) (i : Fin k) := better kind (M.mass i j)
  let θ (j : Fin b) := M.mass (descending (score j) r) j
  have ht : Threshold kind M θ := by
    intro j
    obtain ⟨hw, hs⟩ := descending_rank_counts (score j) r
    have hw' : (r.val : ℝ) + 1 ≤ ((Finset.univ.filter fun i => score j (descending (score j) r) ≤
        score j i).card : ℝ) := by exact_mod_cast hw
    have hs' : ((Finset.univ.filter fun i => score j (descending (score j) r) < score j i).card : ℝ)
        ≤ r.val := by exact_mod_cast hs
    exact ⟨hwr.trans hw', hs'.trans_lt hsr⟩
  refine ⟨θ, ht, fun j => ?_⟩
  have hθ : 0 ≤ θ j := M.nonneg _ j
  obtain ⟨hw, hs⟩ := ht j
  cases kind with
  | cake =>
    have h := threshold_mul_le_total (fun i => M.mass i j) (fun i => M.nonneg i j) hθ hw
    apply (le_div_iff₀ hδ).2
    apply (le_div_iff₀ hkR).2
    convert h using 1
    ring
  | burntCake =>
    change ((Finset.univ.filter fun i => -θ j < - M.mass i j).card : ℝ) < δ * k at hs
    simp only [neg_lt_neg_iff] at hs
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i => M.mass i j < θ j)
    have hcR : ((Finset.univ.filter fun i => M.mass i j < θ j).card : ℝ) +
        ((Finset.univ.filter fun i => θ j ≤ M.mass i j).card : ℝ) = k := by
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hc
      exact_mod_cast hc
    have hq : (1 - δ) * k ≤ ((Finset.univ.filter fun i => θ j ≤ M.mass i j).card : ℝ) := by
      rw [sub_mul, one_mul]
      linarith
    have h := threshold_mul_le_total (fun i => M.mass i j) (fun i => M.nonneg i j) hθ hq
    apply (le_div_iff₀ hδ').2
    apply (le_div_iff₀ hkR).2
    convert h using 1
    ring

/-- Reference qualification concerns every small listed set, even one chosen
using the reference or by later adaptive steps. -/
def ReferenceGood {k : ℕ} {α : Type*} [LinearOrder α] (score : Fin k → α)
    (r : Fin k) : Prop :=
  ∀ S : Finset (Fin k), (S.card : ℝ) ≤ (k : ℝ) / 20 →
    (k : ℝ) / 20 ≤ ((Finset.univ.filter fun i => i ∉ S ∧ score r ≤ score i).card : ℝ)

private theorem good_of_many_predecessors {k : ℕ} {α : Type*} [LinearOrder α]
    (score : Fin k → α) (r : Fin k)
    (hr : (k : ℝ) / 10 ≤ ((Finset.univ.filter fun i => score r ≤ score i).card : ℝ)) :
    ReferenceGood score r := by
  intro S hS
  let H := Finset.univ.filter fun i => score r ≤ score i
  have hc : (H.card : ℝ) ≤ ((H \ S).card : ℝ) + S.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := H) (t := S))
  have hfilter : (Finset.univ.filter fun i => i ∉ S ∧ score r ≤ score i) = H \ S := by
    ext i
    simp [H, and_comm]
  rw [hfilter]
  change (k : ℝ) / 10 ≤ H.card at hr
  linarith

open Classical in
theorem reference_rank_score {k : ℕ} {α : Type*} [LinearOrder α] (score : Fin k → α) :
    (9 / 10 : ℝ) * k ≤ ((Finset.univ.filter (ReferenceGood score)).card : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp
  · have hkR : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
    let d := ⌊(k : ℝ) / 10⌋₊
    have hd : d < k := (Nat.floor_lt (show 0 ≤ (k : ℝ) / 10 by linarith)).mpr (by linarith)
    let r₀ : Fin k := ⟨d, hd⟩
    let σ := descending score
    have hsub : (Finset.Ici r₀).map σ.toEmbedding ⊆ Finset.univ.filter (ReferenceGood score) := by
      intro i hi
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
      have hrr : r₀ ≤ r := Finset.mem_Ici.mp hr
      have hdrN : d ≤ r.val := hrr
      have hdr : (d : ℝ) ≤ r.val := by exact_mod_cast hdrN
      have hf := Nat.lt_floor_add_one ((k : ℝ) / 10)
      have hrc := (descending_rank_counts score r).1
      have hrcR : (r.val : ℝ) + 1 ≤
          ((Finset.univ.filter fun i => score (σ r) ≤ score i).card : ℝ) := by exact_mod_cast hrc
      have hmany : (k : ℝ) / 10 ≤
          ((Finset.univ.filter fun i => score (σ r) ≤ score i).card : ℝ) := by
        change (k : ℝ) / 10 < (d : ℝ) + 1 at hf
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good_of_many_predecessors score _ hmany⟩
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_map, Fin.card_Ici] at hc
    have hcR : ((k - d : ℕ) : ℝ) ≤ ((Finset.univ.filter (ReferenceGood score)).card : ℝ) := by
      exact_mod_cast hc
    rw [Nat.cast_sub hd.le] at hcR
    have hf : (d : ℝ) ≤ (k : ℝ) / 10 := Nat.floor_le (show 0 ≤ (k : ℝ) / 10 by linarith)
    linarith

def excess {k b : ℕ} (kind : Kind) (M : MassTable k b) (θ : Fin b → ℝ) (i : Fin k) : ℝ :=
  ∑ j, max 0 (better kind (M.mass i j) - better kind (θ j))

def referenceGood {k b : ℕ} (kind : Kind) (M : MassTable k b) (θ : Fin b → ℝ) (r : Fin k) : Prop :=
  ReferenceGood (excess kind M θ) r

open Classical in
theorem reference_rank {k b : ℕ} (kind : Kind) (M : MassTable k b) (θ : Fin b → ℝ) :
    (9 / 10 : ℝ) * k ≤ ((Finset.univ.filter (referenceGood kind M θ)).card : ℝ) :=
  reference_rank_score (excess kind M θ)

end RandomizedProportionalCake.Upper.Thresholds
