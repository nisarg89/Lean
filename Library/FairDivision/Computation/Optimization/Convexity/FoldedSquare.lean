import Mathlib.Tactic

/-! A finite linear relaxation bounds the square on a bounded interval. -/

set_option autoImplicit false

namespace FairDivision.Optimization.FoldedSquare

abbrev Trace (k : ℕ) := Fin (k + 1) → ℚ

/-- All displayed inequalities are affine in the trace. -/
def Rows {k : ℕ} (t : Trace k) : Prop :=
  (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧ ∀ j : Fin k,
    2 * t j.castSucc - 1 ≤ t j.succ ∧ -(2 * t j.castSucc - 1) ≤ t j.succ

/-- Unrolling gives a rational affine form with k summands and a dyadic constant. -/
def upper : (k : ℕ) → Trace k → ℚ
  | 0, _ => 1
  | k + 1, t => t 0 - 1 / 4 + upper k (fun i => t i.succ) / 4

/-- The exact trace is used only to certify approximation of an arbitrary feasible point. -/
def orbit (x : ℚ) : ℕ → ℚ
  | 0 => x
  | j + 1 => |2 * orbit x j - 1|

def scaled {k : ℕ} (M : ℚ) (t : Trace k) : ℚ :=
  4 * M ^ 2 * (upper k t - t 0) + M ^ 2

theorem square_le_upper {k : ℕ} {t : Trace k} (h : Rows t) :
    (t 0)^2 ≤ upper k t := by
  induction k with
  | zero =>
    have h0 := h.1 0
    change (t 0)^2 ≤ 1
    nlinarith [mul_nonneg h0.1 (sub_nonneg.mpr h0.2)]
  | succ k ih =>
    let tail : Trace k := fun i => t i.succ
    have htail : Rows tail := ⟨fun i => h.1 i.succ, fun j => h.2 j.succ⟩
    have ht := ih htail
    have hc := h.2 (0 : Fin (k + 1))
    change 2 * t 0 - 1 ≤ tail 0 ∧ -(2 * t 0 - 1) ≤ tail 0 at hc
    have ha : |2 * t 0 - 1| ≤ tail 0 := abs_le.mpr ⟨by linarith [hc.2], hc.1⟩
    have hs := mul_self_le_mul_self (abs_nonneg _) ha
    rw [← sq, sq_abs, ← sq] at hs
    change (t 0)^2 ≤ t 0 - 1 / 4 + upper k tail / 4
    linarith only [ht, show (t 0)^2 ≤ t 0 - 1 / 4 + (tail 0)^2 / 4 by nlinarith only [hs]]

theorem exact_trace (k : ℕ) {x : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) :
    Rows (fun j : Fin (k + 1) => orbit x j.val) ∧
    upper k (fun j => orbit x j.val) - x ^ 2 ≤ (1 / 4 : ℚ)^k := by
  have unit (a : ℚ) (ha : 0 ≤ a ∧ a ≤ 1) : 0 ≤ |2*a-1| ∧ |2*a-1| ≤ 1 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩
  have bounds (j : ℕ) : 0 ≤ orbit x j ∧ orbit x j ≤ 1 := by
    induction j with
    | zero => exact hx
    | succ j ih => exact unit _ ih
  constructor
  · refine ⟨fun j => bounds j.val, fun j => ?_⟩
    exact ⟨le_abs_self _, neg_le_abs _⟩
  · clear bounds
    induction k generalizing x with
    | zero =>
      simp only [upper, pow_zero]
      nlinarith [sq_nonneg x]
    | succ k ih =>
      let a := |2 * x - 1|
      have hshift (j : ℕ) : orbit x (j + 1) = orbit a j := by
        induction j with
        | zero => rfl
        | succ j hj => simp only [orbit] at hj ⊢; rw [hj]
      have htail : (fun i : Fin (k+1) => orbit x i.succ.val) = (fun i => orbit a i.val) :=
        funext (fun i => hshift i.val)
      have he : a ^ 2 = (2*x - 1)^2 := sq_abs _
      have hrec := ih (x := a) (unit x hx)
      change x - 1/4 + upper k (fun i : Fin (k+1) => orbit x i.succ.val) / 4 - x^2 ≤ _
      rw [htail, pow_succ (1 / 4 : ℚ) k]
      nlinarith only [hrec, he]

theorem scaled_lower {k : ℕ} {M z : ℚ} {t : Trace k}
    (h : Rows t) (hz : z = M * (2 * t 0 - 1)) : z ^ 2 ≤ scaled M t := by
  have hu := square_le_upper h
  unfold scaled
  rw [hz]
  nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hu)]

theorem exists_scaled {k : ℕ} {M z : ℚ} (hM : 0 < M) (hz : |z| ≤ M) :
    ∃ t : Trace k, Rows t ∧ z = M * (2 * t 0 - 1) ∧
      scaled M t ≤ z ^ 2 + 4 * M ^ 2 * (1 / 4 : ℚ)^k := by
  let x := (z + M) / (2 * M)
  have hpos : 0 < 2*M := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨div_nonneg (by linarith) hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith)⟩
  obtain ⟨hrows, hgap⟩ := exact_trace k hx
  let t : Trace k := fun j => orbit x j.val
  have hlink : z = M * (2*x - 1) := by dsimp [x]; field_simp; ring
  refine ⟨t, hrows, hlink, ?_⟩
  change 4*M^2*(upper k t - x) + M^2 ≤ _
  change upper k t - x^2 ≤ _ at hgap
  nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hgap),
    show z ^ 2 = M ^ 2 * (2*x-1)^2 by rw [hlink]; ring]

end FairDivision.Optimization.FoldedSquare
