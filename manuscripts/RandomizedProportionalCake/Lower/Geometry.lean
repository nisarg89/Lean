import FairDivision.Cake.Model
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# Hard-family guard and slot geometry

The real endpoint formulas are those of the hard-family contract. The bounds
show where projection to the cake interval leaves these formulas unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Geometry

open FairDivision.Cake

open Set

variable {n : ℕ}

abbrev Block (n : ℕ) := Fin (n + 1)

def epsilon (n : ℕ) : ℝ := 1 / (10 * (n : ℝ)^4)

def slotCenter (i k : Fin n) : ℝ :=
  (i.val + 1 : ℝ) / ((n : ℝ) + 1) + (k.val + 1 : ℝ) * epsilon n

def rawGuardLeft (j : Block n) : ℝ :=
  if j.val = 0 then 0 else (j.val : ℝ) / ((n : ℝ) + 1) + epsilon n / 4

def rawGuardRight (j : Block n) : ℝ :=
  if j.val = 0 then epsilon n
  else (j.val : ℝ) / ((n : ℝ) + 1) + ((n : ℝ) + 3 / 4) * epsilon n

def rawBumpLeft (i k : Fin n) : ℝ := slotCenter i k - epsilon n / 2
def rawBumpRight (i k : Fin n) : ℝ := slotCenter i k + epsilon n / 2

private def clip (x : ℝ) : Point := Set.projIcc 0 1 zero_le_one x

def slotPoint (i k : Fin n) : Point := clip (slotCenter i k)
def guardLeft (j : Block n) : Point :=
  if j.val = 0 then 0 else clip (rawGuardLeft j)
def guardRight (j : Block n) : Point := clip (rawGuardRight j)
def guard (j : Block n) : Set Point := Icc (guardLeft j) (guardRight j)
def bumpLeft (i k : Fin n) : Point := clip (rawBumpLeft i k)
def bumpRight (i k : Fin n) : Point := clip (rawBumpRight i k)

def reflect (j : Block n) (x : Point) : Point :=
  clip ((guardLeft j).val + (guardRight j).val - x.val)

theorem epsilon_pos (hn : 2 ≤ n) : 0 < epsilon n := by
  have h : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold epsilon
  positivity

theorem epsilon_spacing (hn : 2 ≤ n) :
    ((n : ℝ) + 3 / 4) * epsilon n < 1 / ((n : ℝ) + 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0 : ℝ) < 10 * (n : ℝ)^4 := by positivity
  have h₂ : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpow : (n : ℝ)^2 ≤ (n : ℝ)^4 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  rw [epsilon, mul_one_div, div_lt_div_iff₀ h₁ h₂]
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith)
    (show 0 ≤ (n : ℝ) by linarith)]

private theorem grid_le_rawGuardLeft (hn : 2 ≤ n) (j : Block n) :
    (j.val : ℝ) / ((n : ℝ) + 1) ≤ rawGuardLeft j := by
  unfold rawGuardLeft
  split_ifs with hj
  · simp [hj]
  · linarith [epsilon_pos hn]

private theorem rawGuardRight_le_grid_add (hn : 2 ≤ n) (j : Block n) :
    rawGuardRight j ≤ (j.val : ℝ) / ((n : ℝ) + 1) + ((n : ℝ) + 3 / 4) * epsilon n := by
  unfold rawGuardRight
  split_ifs with hj
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hj, Nat.cast_zero, zero_div, zero_add]
    exact le_mul_of_one_le_left (epsilon_pos hn).le (by linarith)
  · exact le_rfl

theorem rawGuardLeft_nonneg (hn : 2 ≤ n) (j : Block n) : 0 ≤ rawGuardLeft j :=
  (by positivity : 0 ≤ (j.val : ℝ) / ((n : ℝ) + 1)).trans (grid_le_rawGuardLeft hn j)

theorem rawGuardLeft_lt_rawGuardRight (hn : 2 ≤ n) (j : Block n) :
    rawGuardLeft j < rawGuardRight j := by
  have he := epsilon_pos hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hj : j.val = 0
  · simpa [rawGuardLeft, rawGuardRight, hj] using he
  · simp only [rawGuardLeft, rawGuardRight, ite_eq_right hj, add_lt_add_iff_left]
    rw [div_eq_mul_inv, mul_comm (epsilon n)]
    exact mul_lt_mul_of_pos_right (by linarith) he

theorem rawGuardRight_lt_one (hn : 2 ≤ n) (j : Block n) : rawGuardRight j < 1 := by
  have hj : (j.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc
    rawGuardRight j ≤ _ := rawGuardRight_le_grid_add hn j
    _ < (j.val : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) :=
      add_lt_add_right (epsilon_spacing hn) _
    _ ≤ 1 := by rw [← add_div]; exact (div_le_one hd).2 (by linarith)

theorem rawGuard_adjacent (hn : 2 ≤ n) (i : Fin n) :
    rawGuardRight i.castSucc < rawGuardLeft i.succ := by
  calc
    rawGuardRight i.castSucc ≤ _ := rawGuardRight_le_grid_add hn _
    _ < (i.val : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) :=
      add_lt_add_right (epsilon_spacing hn) _
    _ ≤ rawGuardLeft i.succ := by
      rw [← add_div]
      simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using grid_le_rawGuardLeft hn i.succ

theorem rawBump_inside (hn : 2 ≤ n) (i k : Fin n) :
    rawGuardLeft i.succ < rawBumpLeft i k ∧ rawBumpLeft i k < slotCenter i k ∧
    slotCenter i k < rawBumpRight i k ∧ rawBumpRight i k < rawGuardRight i.succ := by
  have he := epsilon_pos hn
  have hk₀ : (0 : ℝ) ≤ k.val := by positivity
  have hk₁ : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt k.isLt)
  simp only [rawGuardLeft, rawGuardRight, Fin.val_succ, Nat.add_one_ne_zero, ite_false,
    Nat.cast_add, Nat.cast_one, rawBumpLeft, rawBumpRight, slotCenter]
  exact ⟨by nlinarith [mul_nonneg hk₀ he.le], by linarith, by linarith,
    by nlinarith [mul_nonneg (sub_nonneg.mpr hk₁) he.le]⟩

theorem rawBump_order (hn : 2 ≤ n) (i : Fin n) {k l : Fin n} (hkl : k < l) :
    rawBumpRight i k ≤ rawBumpLeft i l := by
  have hk : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (Nat.succ_le_of_lt hkl)
  unfold rawBumpRight rawBumpLeft slotCenter
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (epsilon_pos hn).le]

private theorem slotCenter_mem (hn : 2 ≤ n) (i k : Fin n) : slotCenter i k ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hls, hsr, hr⟩ := rawBump_inside hn i k
  exact ⟨(rawGuardLeft_nonneg hn _).trans (hl.trans hls).le,
    (hsr.trans (hr.trans (rawGuardRight_lt_one hn _))).le⟩

theorem slotPoint_strictMono (hn : 2 ≤ n) (i : Fin n) : StrictMono (slotPoint i) := by
  intro k l hkl
  have hk : (k.val : ℝ) < l.val := by exact_mod_cast hkl
  exact Set.strictMonoOn_projIcc zero_le_one (slotCenter_mem hn i k) (slotCenter_mem hn i l)
    (by unfold slotCenter; nlinarith [mul_pos (sub_pos.mpr hk) (epsilon_pos hn)])

theorem slotPoint_injective (hn : 2 ≤ n) (i : Fin n) : Function.Injective (slotPoint i) :=
  (slotPoint_strictMono hn i).injective

theorem bump_inter_subset (hn : 2 ≤ n) (i : Fin n) {k l : Fin n} (hkl : k < l) :
    Icc (bumpLeft i k) (bumpRight i k) ∩ Icc (bumpLeft i l) (bumpRight i l) ⊆
      {bumpRight i k} := by
  have h : bumpRight i k ≤ bumpLeft i l :=
    Set.monotone_projIcc zero_le_one (rawBump_order hn i hkl)
  intro x hx
  exact le_antisymm hx.1.2 (h.trans hx.2.1)

end RandomizedProportionalCake.Geometry
