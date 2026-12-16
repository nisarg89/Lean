import SantaClaus.Algorithm.Rates
import SantaClaus.Appendix.GridSearch
import Algorithms.SC.Frame

/-! Integral depth choice and the polynomial-time transducer for the quasi-polynomial case. -/
noncomputable section
namespace SantaClaus
open Complexity

def chosenDepth (n : ℕ) : ℕ :=
  roundsLog n / max 1 (Nat.clog 2 (roundsLog n)) + 1

theorem chosenDepth_rates {n : ℕ} (hn : 0 < n) :
    1 ≤ chosenDepth n ∧
    (n : ℝ) ^ (1 / (chosenDepth n : ℝ)) + lg n ^ 3 ≤ 5 * lg (2*n) ^ 3 ∧
    (chosenDepth n : ℝ) ≤ 4 * lg (2*n) / max 1 (lg (lg (2*n))) := by
  obtain ⟨hL, hlo, hhi, he, hpow⟩ := roundsLog_bounds hn
  let ℓ := roundsLog n
  let r := max 1 (Nat.clog 2 ℓ)
  let b := chosenDepth n
  have hr : 0 < r := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hr' : r ≤ ℓ := max_le he (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)
  have hb : 1 ≤ b := Nat.succ_pos _
  have hbr : ℓ ≤ b * r := by
    apply le_of_lt
    exact (Nat.div_lt_iff_lt_mul hr).1 (Nat.lt_succ_self (ℓ / r))
  have hbr' : b * r ≤ 2 * ℓ := by
    change (ℓ / r + 1) * r ≤ 2 * ℓ
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hr'
  refine ⟨hb, ?_, ?_⟩
  · have hroot : ⌈(n : ℝ) ^ (1 / (b : ℝ))⌉₊ ≤ 2 ^ r := by
      apply (depth_root_le_iff n b _ hb).2
      rw [← pow_mul, mul_comm r]
      exact (show n ≤ 2*n by omega).trans (hpow.trans (Nat.pow_le_pow_right (by decide) hbr))
    have hrpow : 2^r ≤ 2 * ℓ := by
      rcases le_or_gt (Nat.clog 2 ℓ) 1 with h | h
      · rw [show r = 1 from max_eq_left h, pow_one]
        exact Nat.mul_le_mul_left 2 he
      · rw [show r = Nat.clog 2 ℓ from max_eq_right h.le]
        have hp := Nat.pow_lt_of_lt_clog (show Nat.clog 2 ℓ - 1 < Nat.clog 2 ℓ by omega)
        calc
          2 ^ Nat.clog 2 ℓ = 2 * 2 ^ (Nat.clog 2 ℓ - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel h.le]
          _ ≤ _ := Nat.mul_le_mul_left _ hp.le
    have hx : (n : ℝ) ^ (1 / (b : ℝ)) ≤ 2 * (roundsLog n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hroot.trans hrpow)
    have hlog : lg n ≤ lg (2*n) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hl₀ : 0 ≤ lg n := div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (by norm_num)).le
    have hl₁ := pow_le_pow_left₀ hl₀ hlog 3
    have hl₂ : lg (2*n) ≤ lg (2*n)^3 := le_self_pow₀ hL (by decide)
    change (n : ℝ) ^ (1 / (b : ℝ)) + _ ≤ _
    linarith
  · have hlog : lg (lg (2*n)) ≤ lg ℓ :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hlo
    have hr₀ : lg ℓ ≤ (Nat.clog 2 ℓ : ℝ) := by
      have heq : ⌈lg ℓ⌉₊ = Nat.clog 2 ℓ := by
        simpa only [lg, Real.logb, Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 ℓ
      rw [← heq]
      exact Nat.le_ceil _
    have hr₁ : max 1 (lg (lg (2*n))) ≤ (r : ℝ) := by
      unfold r
      push_cast
      exact max_le_max le_rfl (hlog.trans hr₀)
    apply (le_div_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _))).2
    calc
      _ ≤ (b : ℝ) * r := mul_le_mul_of_nonneg_left hr₁ (by positivity)
      _ ≤ 2 * (roundsLog n : ℝ) := by exact_mod_cast hbr'
      _ ≤ _ := by linarith

theorem chosenDepth_machine :
    ∃ (M : Machine) (C d : ℕ), ∀ I : Inst,
      Runs M (encode I) (request I (chosenDepth I.n))
        ((C : ℝ) * (bits I + 1 : ℝ)^d) := by
  let n (w : Word) := cappedNat (frameBody w) (w.length + 1)
  let f (w : Word) := frame w ++ frame (natBits (chosenDepth (n w)))
  have hn : UnaryFn n :=
    cappedNat_fp frameBody_fp ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1))
  have hd : UnaryFn (fun w => chosenDepth (n w)) := by
    simp only [chosenDepth, roundsLog_eq]
    have hl := (UnaryFn.const 2).clog ((UnaryFn.const 2).mul hn)
    exact (hl.div ((UnaryFn.const 1).max ((UnaryFn.const 2).clog hl))).add (UnaryFn.const 1)
  have hf : f ∈ FP := Cobham.appendFn_mem_FP (frame_fp id_mem_FP) (frame_fp (bits_mem_FP hd))
  obtain ⟨M, C, d, hM⟩ := runs_of_fp hf
  refine ⟨M, C, d, fun I => ?_⟩
  have hI : n (encode I) = I.n := by
    unfold n encode
    rw [frameBody_pack]
    exact cappedNat_bits (Capped.dimensions I).2
  have he : f (encode I) = request I (chosenDepth I.n) := by
    simp only [f, hI, request, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← he]
  exact hM (encode I)

end SantaClaus
