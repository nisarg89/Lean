import SantaClaus.Algorithm.Depth
import Algorithms.SC.Prefix
import Algorithms.SC.Compose

/-! Read the accuracy parameter only as far as needed to cap the search depth.
The deadline is independent of the length of the parameter, including for one agent. -/
noncomputable section
namespace SantaClaus
open Complexity

def capRequest (w : Word) : Word :=
  let x := frameBody w
  let y := frameRest w
  let n := cappedNat (frameBody x) (x.length + 1)
  let ℓ := roundsLog n
  frame x ++ frame (if x.length < frameSize y then natBits ℓ
    else natBits (cappedNat (frameBody y) ℓ))

theorem capRequest_fp : capRequest ∈ FP := by
  have hn := cappedNat_fp (mem_FP_comp frameBody_fp frameBody_fp)
    ((UnaryFn.length frameBody_fp).add (UnaryFn.const 1))
  have hl : UnaryFn (fun z => roundsLog (cappedNat (frameBody (frameBody z))
      ((frameBody z).length + 1))) := by
    simp only [roundsLog_eq]
    exact (UnaryFn.const 2).clog ((UnaryFn.const 2).mul hn)
  have hy := mem_FP_comp frameRest_fp frameBody_fp
  have ht := FPPred.lt (UnaryFn.length frameBody_fp) (UnaryFn.leadingTrueLength frameRest_fp)
  exact Cobham.appendFn_mem_FP (frame_fp frameBody_fp)
    (frame_fp (ht.ite_mem_FP (bits_mem_FP hl) (bits_mem_FP (cappedNat_fp hy hl))))

theorem capRequest_exact (I : Inst) (b : ℕ) :
    capRequest (frame (encode I) ++ (frame (natBits b)).take (frame (encode I)).length) =
      request I (min b (roundsLog I.n)) := by
  have hsize (x : Word) : frameSize (frame x) = x.length := by
    unfold frameSize frame
    rw [List.takeWhile_append_of_pos (by simp)]
    simp
  have hsplit (x y : Word) :
      frameBody (frame x ++ y) = x ∧ frameRest (frame x ++ y) = y := by
    have hs : frameSize (frame x ++ y) = x.length := by
      unfold frameSize frame
      rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
      simp
    unfold frameBody frameRest
    rw [hs, frame, List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
    simp
  have hn : cappedNat (frameBody (encode I)) ((encode I).length + 1) = I.n := by
    unfold encode
    rw [frameBody_pack]
    exact cappedNat_bits (Capped.dimensions I).2
  have hℓ : roundsLog I.n ≤ I.n := by
    rw [roundsLog_eq]
    apply Nat.clog_le_of_le_pow
    have hp := Nat.lt_two_pow_self (n := I.n - 1)
    have hn' := I.hn
    calc
      _ ≤ 2 * 2^(I.n-1) := Nat.mul_le_mul_left 2 (by omega)
      _ = 2^I.n := by rw [← pow_succ', Nat.sub_add_cancel hn']
  have hw : (natBits b).length ≤ b :=
    (Nat.size_eq_bits_len b).le.trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hs (w : Word) : (frame w).length = 2*w.length+1 := by simp [frame]; omega
  simp only [capRequest, (hsplit _ _).1, (hsplit _ _).2, hn, request, pack,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 2
  by_cases h : (natBits b).length ≤ (encode I).length
  · have ht : (frame (natBits b)).length ≤ (frame (encode I)).length := by
      rw [hs, hs]; omega
    rw [List.take_of_length_le ht, hsize, ite_eq_right (not_lt.mpr h)]
    have he : frameBody (frame (natBits b)) = natBits b := by
      simpa using (hsplit (natBits b) []).1
    rw [he]
    simp [cappedNat, natBits, Nat.fromBitsLE_bits]
  · have ht : (encode I).length < frameSize ((frame (natBits b)).take (frame (encode I)).length) := by
      unfold frameSize
      rw [← List.take_takeWhile, List.length_take]
      change _ < min (frame (encode I)).length (frameSize (frame (natBits b)))
      rw [hs, hsize]; omega
    have hc : I.n ≤ (encode I).length+1 := (Capped.dimensions I).2
    rw [ite_eq_left ht, min_eq_right (by omega : roundsLog I.n ≤ b)]

theorem depth_machine :
    ∃ (M : Machine) (C d : ℕ), ∀ (I : Inst) (b : ℕ),
      Runs M (request I b) (request I (min b (roundsLog I.n)))
        ((C : ℝ) * (bits I + 1 : ℝ)^d) := by
  obtain ⟨M, C, d, hM⟩ := runs_of_fp capRequest_fp
  refine ⟨compose clipFrame M, 9 + C * 4^d, d+1, fun I b => ?_⟩
  let z := frame (encode I) ++ (frame (natBits b)).take (frame (encode I)).length
  have hp : Runs clipFrame (request I b) z (4 * (bits I : ℝ) + 2) := by
    simpa only [request, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil, z, bits]
      using clipFrame_runs (encode I) (frame (natBits b))
  have hc := hp.comp (hM z)
  rw [show capRequest z = _ from capRequest_exact I b] at hc
  refine hc.mono ?_
  have hlen := hp.length_le
  have hlen' : (z.length : ℝ) + 1 ≤ 4 * (bits I + 1 : ℝ) := by linarith
  have hp' := pow_le_pow_left₀ (by positivity) hlen' d
  rw [mul_pow] at hp'
  have h₁ : (1 : ℝ) ≤ bits I + 1 := by simp
  have hpow := pow_le_pow_right₀ h₁ (Nat.le_succ d)
  have hpow' := le_self_pow₀ h₁ (Nat.succ_ne_zero d)
  have htotal := mul_le_mul_of_nonneg_left
    (hp'.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
    (show (0 : ℝ) ≤ C by positivity)
  push_cast
  simp only [Nat.succ_eq_add_one] at hpow' htotal
  linarith only [h₁, hlen, hpow', htotal]

end SantaClaus
