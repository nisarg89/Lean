import FairDivision.SC.Model
import Algorithms.SC.Run

/-! Exact integral parameters of the exchange and the approximation guarantee. -/
noncomputable section
namespace SantaClaus

def roundsLog (n : ℕ) : ℕ := ⌈lg (2 * n)⌉₊
def congestionSC (n h : ℕ) : ℕ := 256 * (2 * roundsLog n + h + 10)
def lossSC (n h : ℕ) : ℕ :=
  max (4 * ⌈(n : ℝ) ^ (1 / (h : ℝ))⌉₊) (2^16 * congestionSC n h * (4 * roundsLog n)^2)

def approxRun (M : Machine) (I : Inst) (input : Word) (factor time : ℝ) : Prop :=
  ∃ a : Alloc I, Runs M input (out I a) time ∧ (opt I : ℝ) ≤ factor * (score I a : ℝ)

theorem roundsLog_eq (n : ℕ) : roundsLog n = Nat.clog 2 (2 * n) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, roundsLog, lg, Real.logb] using
    Real.natCeil_logb_natCast 2 (2 * n)

theorem depth_root_le_iff (n h k : ℕ) (hh : 0 < h) :
    ⌈(n : ℝ) ^ (1 / (h : ℝ))⌉₊ ≤ k ↔ n ≤ k^h := by
  rw [Nat.ceil_le, one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity)
    (by positivity), Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem loss_growth {n h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    (n : ℝ) < ((lossSC n h : ℝ) / 2)^h := by
  let x := (n : ℝ) ^ (h : ℝ)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hG : 4 * ⌈x⌉₊ ≤ lossSC n h := by
    unfold x
    rw [← one_div]
    exact le_max_left _ _
  have hG' : 4 * (⌈x⌉₊ : ℝ) ≤ (lossSC n h : ℝ) := by exact_mod_cast hG
  have hx' : x < (lossSC n h : ℝ) / 2 := by linarith [Nat.le_ceil x]
  calc
    (n : ℝ) = x ^ h := (Real.rpow_inv_natCast_pow (by positivity) hh.ne').symm
    _ < _ := pow_lt_pow_left₀ hx' hx.le hh.ne'

theorem loss_reserve (n h t : ℕ) (ht : t ≤ 4 * roundsLog n) :
    2^16 * congestionSC n h * t^2 ≤ lossSC n h := by
  refine le_trans ?_ (le_max_right _ _)
  gcongr

theorem congestion_pos (n h : ℕ) : 0 < congestionSC n h := by
  unfold congestionSC
  positivity

end SantaClaus
