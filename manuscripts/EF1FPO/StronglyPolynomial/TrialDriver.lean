import EF1FPO.Core.ContractionDriver
import EF1FPO.StronglyPolynomial.Cutoff
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor

/-! Numeric driver for the short-cost trials. It reuses the binary polynomial
algorithm's controller with explicit structural repair and packet service. -/

set_option autoImplicit false

namespace EF1FPO.V5TrialDriver

open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.OracleSpec

noncomputable section

abbrev biasBits (n C : ℕ) : ℕ := Nat.clog 2 (16 * n * C)
abbrev outputBits (C : ℕ) : ℕ := Nat.clog 2 (8 * C)

variable {n : ℕ}

def biased (G : Vector n → Vector n) (C : ℝ) (b : ℕ) (x : Vector n) : Vector n :=
  fun i => ((1 - precisionError b) * G (fun j => C * x j) i + precisionError b * C) / C

def Greatest (G : Vector n → Vector n) (y : GridNumerator n) : Prop :=
  (fun i => (y i : ℝ)) ≤ G (fun i => (y i : ℝ)) ∧
  ∀ x, x ≤ G x → x ≤ fun i => (y i : ℝ)

def Repair (G : Vector n → Vector n) : Prop :=
  ∀ (w : Vector n) (ε : ℝ), 0 ≤ ε → (n : ℝ) * ε < 1 →
    (∀ i, w i ≤ G w i + ε) →
    ∃ x, x ≤ G x ∧ ∀ i, w i - (n : ℝ) * ε ≤ x i ∧ x i ≤ w i

private theorem precision_bounds (b : ℕ) : 0 < precisionError b ∧ precisionError b ≤ 1 := by
  have hp : (0 : ℝ) < 2 ^ b := by positivity
  exact ⟨inv_pos.mpr hp, (inv_le_one₀ hp).2 (one_le_pow₀ (by norm_num))⟩

theorem parameter_bounds (n C : ℕ) :
    (n : ℝ) * (2 * C * precisionError (biasBits n C)) ≤ 1 / 8 ∧
      (C : ℝ) * precisionError (outputBits C) ≤ 1 / 8 := by
  have hb : (16 : ℝ) * n * C ≤ (2 : ℝ) ^ biasBits n C := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (16 * n * C)
  have hk : (8 : ℝ) * C ≤ (2 : ℝ) ^ outputBits C := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (8 * C)
  constructor
  · rw [precisionError, ← mul_assoc, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hb]
  · rw [precisionError, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hk]

private theorem scale_dist (C : ℝ) (hC : 0 ≤ C) (x y : Vector n) :
    dist (fun j => C * x j) (fun j => C * y j) ≤ C * dist x y := by
  refine (dist_pi_le_iff (mul_nonneg hC dist_nonneg)).2 (fun i => ?_)
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using dist_le_pi_dist x y i) hC

theorem biased_contracts (G : Vector n → Vector n) (C : ℝ) (b : ℕ) (hC : 0 < C)
    (hbox : ∀ x i, -C ≤ G x i ∧ G x i ≤ C) (hmono : Monotone G)
    (hnet : ∀ x y, dist (G x) (G y) ≤ dist x y) : MonotoneContraction (biased G C b) b := by
  let θ := precisionError b
  have hθ : 0 < θ ∧ θ ≤ 1 := precision_bounds b
  have hf : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  refine ⟨?_, ?_, ?_⟩
  · intro x _ i
    obtain ⟨hl, hu⟩ := hbox (fun j => C * x j) i
    change -1 ≤ ((1 - θ) * G (fun j => C * x j) i + θ * C) / C ∧
      ((1 - θ) * G (fun j => C * x j) i + θ * C) / C ≤ 1
    constructor
    · apply (le_div_iff₀ hC).2
      linarith only [mul_le_mul_of_nonneg_left hl hf, mul_nonneg hθ.1.le hC.le]
    · apply (div_le_iff₀ hC).2
      linarith only [mul_le_mul_of_nonneg_left hu hf]
  · intro x y _ _ hxy i
    have h := hmono (show (fun j => C * x j) ≤ (fun j => C * y j) from
      fun j => mul_le_mul_of_nonneg_left (hxy j) hC.le) i
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h hf) le_rfl) hC.le
  · intro x y _ _
    let u : Vector n := fun j => C * x j
    let v : Vector n := fun j => C * y j
    have h := (hnet u v).trans (scale_dist C hC.le x y)
    refine (dist_pi_le_iff (mul_nonneg hf dist_nonneg)).2 (fun i => ?_)
    have hi : |G u i - G v i| ≤ C * dist x y := by
      simpa only [Real.dist_eq] using (dist_le_pi_dist (G u) (G v) i).trans h
    have heq : biased G C b x i - biased G C b y i = (1 - θ) * (G u i - G v i) / C := by
      dsimp [biased, u, v, θ]
      rw [← sub_div]
      ring
    rw [Real.dist_eq, heq, abs_div, abs_mul, abs_of_pos hC, abs_of_nonneg hf]
    apply (div_le_iff₀ hC).2
    simpa only [mul_assoc, mul_comm C] using mul_le_mul_of_nonneg_left hi hf

private theorem postfixed_le_fixed {f : Vector n → Vector n} {b : ℕ}
    (hf : MonotoneContraction f b) {u v : Vector n} (hu : unitCube u) (hv : unitCube v)
    (hpost : u ≤ f u) (hfix : f v = v) : u ≤ v := by
  let w : Vector n := fun i => max (u i) (v i)
  have huw : u ≤ w := fun _ => le_max_left _ _
  have hvw : v ≤ w := fun _ => le_max_right _ _
  have hw : unitCube w := fun i => ⟨(hu i).1.trans (huw i), max_le (hu i).2 (hv i).2⟩
  have hfw : v ≤ f w := hfix ▸ hf.2.1 _ _ hv hw hvw
  have hwf : w ≤ f w := fun i => max_le ((hpost i).trans (hf.2.1 _ _ hu hw huw i)) (hfw i)
  have hd : dist w v ≤ dist (f w) (f v) := by
    refine (dist_pi_le_iff dist_nonneg).2 (fun i => ?_)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hvw i)), hfix]
    exact (sub_le_sub_right (hwf i) _).trans (by
      simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hfw i))] using
        dist_le_pi_dist (f w) v i)
  have hc := hf.2.2 _ _ hw hv
  have hzero : dist w v = 0 := by
    nlinarith [dist_nonneg (x := w) (y := v), (precision_bounds b).1]
  exact (dist_eq_zero.mp hzero) ▸ huw

theorem recover (G : Vector n → Vector n) (y : GridNumerator n) (C : ℝ) (b k : ℕ)
    (hC : 0 < C) (hbox : ∀ x i, -C ≤ G x i ∧ G x i ≤ C)
    (hf : MonotoneContraction (biased G C b) b) (hy : Greatest G y) (hr : Repair G)
    (hb : (n : ℝ) * (2 * C * precisionError b) ≤ 1 / 8) (hk : C * precisionError k ≤ 1 / 8)
    (z : Vector n) (hz : unitCube z) (hzfix : biased G C b z = z) :
    (∀ i, (y i : ℝ) ≤ C * z i ∧ C * z i ≤ (y i : ℝ) + 1 / 8) ∧
    ∀ q, dist q z ≤ precisionError k → (fun i => ⌊C * q i + 1 / 2⌋) = y := by
  let Y : Vector n := fun i => y i
  let θ := precisionError b
  have hθ : 0 < θ ∧ θ ≤ 1 := precision_bounds b
  have hyb (i : Fin n) : -C ≤ Y i ∧ Y i ≤ C :=
    ⟨hy.2 (fun _ => -C) (fun j => (hbox _ j).1) i, (hy.1 i).trans (hbox Y i).2⟩
  let u : Vector n := fun i => Y i / C
  have hu : unitCube u := fun i => ⟨(le_div_iff₀ hC).2 (by simpa using (hyb i).1),
    (div_le_iff₀ hC).2 (by simpa using (hyb i).2)⟩
  have hscale : (fun i => C * u i) = Y := funext fun i => mul_div_cancel₀ _ hC.ne'
  have hpost : u ≤ biased G C b u := by
    intro i
    change Y i / C ≤ ((1 - θ) * G (fun j => C * u j) i + θ * C) / C
    rw [hscale]
    apply div_le_div_of_nonneg_right _ hC.le
    linarith only [mul_le_mul_of_nonneg_left (hy.1 i) (sub_nonneg.mpr hθ.2),
      mul_le_mul_of_nonneg_left (hyb i).2 hθ.1.le]
  have hzu := postfixed_le_fixed hf hu hz hpost hzfix
  let w : Vector n := fun i => C * z i
  have hlo (i : Fin n) : Y i ≤ w i := by
    simpa [u, w, mul_comm C] using (div_le_iff₀ hC).1 (hzu i)
  have hnear (i : Fin n) : w i ≤ G w i + 2 * C * θ := by
    have hfix : ((1 - θ) * G w i + θ * C) / C = z i := congrFun hzfix i
    have hEq := (div_eq_iff hC.ne').1 hfix
    change C * z i ≤ _
    linarith only [hEq, mul_le_mul_of_nonneg_left (hbox w i).1 hθ.1.le]
  obtain ⟨x, hx, hclose⟩ := hr w (2 * C * θ) (mul_nonneg (by positivity) hθ.1.le)
    (hb.trans_lt (by norm_num : (1 / 8 : ℝ) < 1)) hnear
  have hhi (i : Fin n) : w i ≤ Y i + 1 / 8 := by
    linarith only [hy.2 x hx i, (hclose i).1, hb]
  refine ⟨fun i => ⟨hlo i, hhi i⟩, fun q hq => funext fun i => ?_⟩
  have hd : |q i - z i| ≤ precisionError k := by
    simpa only [Real.dist_eq] using (dist_le_pi_dist q z i).trans hq
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  apply Int.floor_eq_iff.mpr
  change Y i ≤ C * q i + 1 / 2 ∧ C * q i + 1 / 2 < Y i + 1
  have hw : w i = C * z i := rfl
  constructor
  · linarith only [hlo i, hk, hw, mul_le_mul_of_nonneg_left hl hC.le]
  · linarith only [hhi i, hk, hw, mul_le_mul_of_nonneg_left hu hC.le]

/-- The output is the published dyadic packet; rounding its decoded coordinates
recovers the integral greatest point. Oracle computation is not in this clock. -/
theorem driver :
    ∃ (M : BitProgram) (A d : ℕ),
      ∀ {n : ℕ} (G : Vector n → Vector n) (C : ℕ) (y : GridNumerator n),
        0 < n → 0 < C → (∀ x i, -(C : ℝ) ≤ G x i ∧ G x i ≤ C) → Monotone G →
        (∀ x y, dist (G x) (G y) ≤ dist x y) → Greatest G y → Repair G →
        ∀ reply : WordOracle, ApproximationOracle (biased G C (biasBits n C)) reply →
        M.ComputesWithin reply (contractionInput n (biasBits n C) (outputBits C))
          (A * (n + biasBits n C + outputBits C + 1) ^ d)
          (fun history output =>
            (∀ exchange ∈ history, ∃ (p s : ℕ) (a : GridNumerator n),
              unitCube (dyadicPoint p a) ∧ exchange.1 = dyadicQuery p s a) ∧
            ∃ (s : ℕ) (a : GridNumerator n), unitCube (dyadicPoint s a) ∧
              (fun i => ⌊(C : ℝ) * dyadicPoint s a i + 1 / 2⌋) = y ∧
              output = encodeUnary s ++ encodeGrid a) := by
  obtain ⟨M, A, d, hM⟩ := monotone_contraction_approximation
  refine ⟨M, A, d, ?_⟩
  intro n G C y hn hC hbox hmono hnet hy hr reply horacle
  let b := biasBits n C
  let k := outputBits C
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hf := biased_contracts G C b hC' hbox hmono hnet
  obtain ⟨z, ⟨hz, hzfix⟩, _⟩ := monotone_contraction_fixed_point _ hf
  obtain ⟨hb, hk⟩ := parameter_bounds n C
  have hrec := (recover G y C b k hC' hbox hf hy hr hb hk z hz hzfix).2
  obtain ⟨steps, state, run, hsteps, hstop, hqueries, s, a, ha, hdist, hout⟩ :=
    hM n b k hn _ z reply hf hz hzfix horacle
  exact ⟨steps, state, run, hsteps, hstop, hqueries, s, a, ha, hrec _ hdist, hout⟩

/-- The controller supplies signed numerators; the callback evaluates its rows
at the corresponding point in the unnormalized cube. -/
def trialInput (C p : ℕ) (a : GridNumerator n) : Fin n → ℚ :=
  fun i => C * ((a i : ℚ) * ((2 : ℚ) ^ p)⁻¹)

def replyGrid (H : (Fin n → ℚ) → Fin n → ℚ) (C b p s : ℕ)
    (a : GridNumerator n) : GridNumerator n :=
  fun i => ⌊((1 - ((2 : ℚ) ^ b)⁻¹) * H (trialInput C p a) i + ((2 : ℚ) ^ b)⁻¹ * C) /
    C * (2 : ℚ) ^ s⌋

def EvalAgreement (G : Vector n → Vector n) (H : (Fin n → ℚ) → Fin n → ℚ)
    (C : ℕ) : Prop :=
  ∀ p (a : GridNumerator n), unitCube (dyadicPoint p a) → ∀ i,
    (H (trialInput C p a) i : ℝ) = G (fun j => (C : ℝ) * dyadicPoint p a j) i

private theorem floor_grid (t : Vector n) (ht : unitCube t) (s : ℕ) :
    let q : GridNumerator n := fun i => ⌊t i * (2 : ℝ) ^ s⌋
    unitCube (dyadicPoint s q) ∧ dist (dyadicPoint s q) t ≤ precisionError s := by
  let N := (2 : ℝ) ^ s
  let q : GridNumerator n := fun i => ⌊t i * N⌋
  have hN : 0 < N := by positivity
  have hgrid (i : Fin n) : dyadicPoint s q i = (q i : ℝ) / N := by
    simp [dyadicPoint, precisionError, N, div_eq_mul_inv]
  have hle (i : Fin n) : dyadicPoint s q i ≤ t i := by
    rw [hgrid]
    exact (div_le_iff₀ hN).2 (Int.floor_le _)
  refine ⟨fun i => ⟨?_, (hle i).trans (ht i).2⟩,
    (dist_pi_le_iff (precision_bounds s).1.le).2 (fun i => ?_)⟩
  · have hscaled : ((-((2 : ℤ) ^ s) : ℤ) : ℝ) ≤ t i * N := by
      push_cast
      simpa [N] using mul_le_mul_of_nonneg_right (ht i).1 hN.le
    have ha : -(2 : ℤ) ^ s ≤ q i := Int.le_floor.mpr hscaled
    have ha' : -N ≤ (q i : ℝ) := by
      change -((2 : ℝ) ^ s) ≤ (q i : ℝ)
      exact_mod_cast ha
    rw [hgrid]
    exact (le_div_iff₀ hN).2 (by simpa using ha')
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle i)), hgrid]
    have hh := (lt_div_iff₀ hN).2 (Int.lt_floor_add_one (t i * N))
    have hdiv : ((q i : ℝ) + 1) / N = (q i : ℝ) / N + precisionError s := by
      rw [add_div, one_div]
      rfl
    linarith only [hh, hdiv]

/-- The typed callback equation suffices for the published word oracle. It does
not assert that a particular packed decoder or scalar RAM implements the equation. -/
theorem packets (G : Vector n → Vector n) (H : (Fin n → ℚ) → Fin n → ℚ)
    (C b : ℕ) (reply : WordOracle) (hH : EvalAgreement G H C)
    (hCube : ∀ t, unitCube t → unitCube (biased G C b t))
    (hPacket : ∀ history p s (a : GridNumerator n), unitCube (dyadicPoint p a) →
      reply history (dyadicQuery p s a) = encodeGrid (replyGrid H C b p s a)) :
    ApproximationOracle (biased G C b) reply := by
  intro history p s a ha
  let t := biased G C b (dyadicPoint p a)
  have hq : replyGrid H C b p s a = fun i => ⌊t i * (2 : ℝ) ^ s⌋ := by
    funext i
    unfold replyGrid
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast
    rw [hH p a ha i]
    rfl
  obtain ⟨hc, hd⟩ := floor_grid t (hCube _ ha) s
  exact ⟨replyGrid H C b p s a, by simpa only [hq] using hc,
    by simpa only [hq] using hd, hPacket history p s a ha⟩

/-- A callback row uses the fixed bundle predicate at exact rational levels.
The outer clip is applied even when the trial bounds cross. -/
def cutoffRow {g : Type} [DecidableEq g] (goods : List g) (P : Finset g → Prop)
    [DecidablePred P] (level : g → WithBot ℚ) (l u : ℚ) : ℚ :=
  ((V5Cutoff.clip level l u (V5Cutoff.select goods P level)).value l u level).unbotD 0

theorem cutoffRow_spec {g : Type} [DecidableEq g] (goods : List g) (P : Finset g → Prop)
    [DecidablePred P] (level : g → WithBot ℚ) (l u : ℚ)
    (hP : V5Cutoff.Upward goods.toFinset P) :
    ((cutoffRow goods P level l u : WithBot ℚ) : V5Cutoff.Extended ℚ) =
      min ((u : WithBot ℚ) : V5Cutoff.Extended ℚ) (max ((l : WithBot ℚ) : V5Cutoff.Extended ℚ)
        (V5Cutoff.spec goods.toFinset P level)) := by
  let v := (V5Cutoff.clip level l u (V5Cutoff.select goods P level)).value l u level
  have hv := V5Cutoff.clip_correct goods P level (↑l) (↑u)
  rw [V5Cutoff.search_eq_spec goods P level hP] at hv
  change (v : V5Cutoff.Extended ℚ) = _ at hv
  have hbot : ((⊥ : WithBot ℚ) : V5Cutoff.Extended ℚ) < (v : V5Cutoff.Extended ℚ) := by
    rw [hv]
    exact lt_min (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe u))
      ((WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe l)).trans_le (le_max_left _ _))
  have hne : v ≠ ⊥ := ne_of_gt (WithTop.coe_lt_coe.mp hbot)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
  change (((v.unbotD 0 : ℚ) : WithBot ℚ) : V5Cutoff.Extended ℚ) = _
  rw [← ha, WithBot.unbotD_coe, ha, hv]


def rowMap {g : Type} [DecidableEq g] (goods : Fin n → List g) (P : Fin n → Finset g → Prop)
    (dP : ∀ i, DecidablePred (P i)) (levels : (Fin n → ℚ) → Fin n → g → WithBot ℚ)
    (l u : Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  letI := dP i
  cutoffRow (goods i) (P i) (levels x i) (l i) (u i)

theorem cutoffPackets {g : Type} [DecidableEq g] (G : Vector n → Vector n)
    (goods : Fin n → List g) (P : Fin n → Finset g → Prop) (dP : ∀ i, DecidablePred (P i))
    (levels : (Fin n → ℚ) → Fin n → g → WithBot ℚ) (l u : Fin n → ℚ)
    (C b : ℕ) (reply : WordOracle) :
    let H := rowMap goods P dP levels l u
    EvalAgreement G H C → (∀ t, unitCube t → unitCube (biased G C b t)) →
    (∀ history p s (a : GridNumerator n), unitCube (dyadicPoint p a) →
      reply history (dyadicQuery p s a) = encodeGrid (replyGrid H C b p s a)) →
    ApproximationOracle (biased G C b) reply :=
  packets G (rowMap goods P dP levels l u) C b reply

end
end EF1FPO.V5TrialDriver
