import Algorithms.SC.Padding
import Algorithms.SC.RatioLog
import Algorithms.SC.FiniteFieldElimination
import SantaClaus.Gap.Charges

/-! Producing the padded argument for the scalar query algorithms. The
padding exponent is generated from H by the same machine in both modes. -/
noncomputable section
namespace SantaClaus
open Complexity

def sourcePad (x : GapSource) : Word :=
  frame (gapBits x) ++ List.replicate (2^(2^60*x.H)) true

set_option maxHeartbeats 1400000 in
-- uses: FFE.tab_length
theorem sourceLength {x : GapSource} (hx : GapValid x) (hK : x.K^2 ≤ x.H) :
    (gapBits x).length ≤ 2^(13*x.H) := by
  let X := 2^x.H
  have hp : 1 ≤ X := Nat.one_le_pow _ _ (by decide)
  have hh : x.H ≤ X := Nat.lt_two_pow_self.le
  have hk := ((Nat.le_self_pow (by decide : 2 ≠ 0) x.K).trans hK).trans hh
  have hn : X ≤ X^2 := Nat.le_self_pow (by decide) X
  have h₂ : 1 ≤ X^2 := hp.trans hn
  have h₄ : X^2 ≤ X^4 := Nat.pow_le_pow_right hp (by decide)
  have h₅ : X ≤ X^5 := Nat.le_self_pow (by decide) X
  have hd : x.d ≤ 4 ∧ ∀ i, x.width i ≤ X^2 := by
    rcases hx.2.2.2 with ⟨d,w,_⟩ | ⟨d,m,hm,w⟩
    · exact ⟨by omega, fun i => (w i).trans (hh.trans hn)⟩
    · refine ⟨by omega, fun i => ?_⟩
      rw [w,pow_two]
      exact hm.trans (Nat.mul_le_mul hk hh)
  have bits (n : ℕ) : (natBits n).length ≤ n := by
    rw [natBits,Nat.size_eq_bits_len,Nat.size_le]
    exact Nat.lt_two_pow_self
  let mate := fun i (a : Fin (x.width i)) =>
    let z := x.mate ⟨i,a⟩
    pack [natBits z.1.val,natBits z.2.val]
  have hm (i : Fin x.K) : (tab (mate i)).length ≤ X^2 * (2*(4*X^2+2)+1) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (hd.2 i))
    apply FFE.tab_length
    intro a
    let z := x.mate ⟨i,a⟩
    have h₁ := (bits z.1.val).trans (z.1.isLt.le.trans (hk.trans hn))
    have h₂' := (bits z.2.val).trans (z.2.isLt.le.trans (hd.2 z.1))
    change (pack [natBits z.1.val,natBits z.2.val]).length ≤ _
    simp only [pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_append,
      List.length_cons,List.length_replicate,List.length_nil]
    omega
  let block := fun i => pack [natBits (x.width i),natBits (x.count i),
    tab fun j : Fin (x.count i) => List.ofFn (x.entry i j),tab (mate i)]
  have hrow (i : Fin x.K) : (block i).length ≤ 40*X^4 := by
    have hw := hd.2 i
    have hc := (hx.2.2.1 i).2
    have he : (tab fun j : Fin (x.count i) => List.ofFn (x.entry i j)).length ≤
        X^2*(2*X^2+1) := by
      apply le_trans _ (Nat.mul_le_mul_right _ (hc.trans hn))
      exact FFE.tab_length fun j => by simpa only [List.length_ofFn] using hw
    simp only [block,pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_append,
      List.length_cons,List.length_replicate,List.length_nil]
    linarith only [he,hm i,(bits _).trans hw,(bits _).trans (hc.trans hn),h₂,h₄]
  have hb := (FFE.tab_length hrow).trans (Nat.mul_le_mul_right _ hk)
  have ha : (gapBits x).length ≤ 200*X^5 := by
    change (pack [natBits x.K,natBits x.H,natBits x.d,tab block]).length ≤ _
    simp only [pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_append,
      List.length_cons,List.length_replicate,List.length_nil]
    linarith only [hb,(bits _).trans hk,(bits _).trans hh,(bits _).trans hd.1,hp,h₅]
  apply ha.trans
  apply le_trans (Nat.mul_le_mul_right _ (by decide : 200 ≤ 2^8))
  unfold X
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := hx.2.1; omega)

-- uses: shiftNatBits fieldAt_fp fieldAt_pack runs_of_fp
theorem sourceExponent :
    ∃ (M : Machine) (C d : ℕ), ∀ x : GapSource, GapValid x →
      Runs M (gapBits x) (natBits (2^60*x.H))
        ((C:ℝ)*((gapBits x).length+1:ℝ)^d) := by
  have f := Cobham.appendFn_mem_FP (constFn_mem_FP (List.replicate 60 false))
    (fieldAt_fp id_mem_FP (UnaryFn.const 1))
  obtain ⟨M,C,d,hm⟩ := runs_of_fp f
  refine ⟨M,C,d,?_⟩
  intro x hx
  have a := hm (gapBits x)
  change Runs M (gapBits x) (List.replicate 60 false ++ fieldAt (gapBits x) 1) _ at a
  have he : fieldAt (gapBits x) 1 = natBits x.H := by
    rw [gapBits,fieldAt_pack _ _ (by simp)]
    rfl
  rw [he,← shiftNatBits hx.2.1] at a
  exact a

theorem sourceTime (C d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ H L : ℕ, 1 ≤ H → L ≤ 2^(13*H) →
      6*((C:ℝ)*(L+1:ℝ)^d) + 3*L + 32*(2:ℝ)^(2^60*H:ℕ) + 20 ≤ (2:ℝ)^(B*H) := by
  let D := 6*C*2^d+55
  let B := D + 2^60*(d+1)
  have hB : 0 < B := by unfold B D; positivity
  refine ⟨B,by exact_mod_cast hB,?_⟩
  intro H L hH hL
  let T : ℝ := 2^(2^60*H:ℕ)
  have hl : (L:ℝ) ≤ T := by
    have he := hL.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right H (by decide : 13 ≤ 2^60)))
    unfold T
    exact_mod_cast he
  have ht : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht' := zero_le_one.trans ht
  have h1 : T ≤ T^(d+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ ht (show 1 ≤ d+1 by omega)
  have h2 : ((L:ℝ)+1)^d ≤ 2^d*T^(d+1) := by
    calc
      _ ≤ (2*T)^d := pow_le_pow_left₀ (by positivity) (by linarith only [hl,ht]) d
      _ = (2:ℝ)^d * T^d := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.le_succ d)) (by positivity)
  have hd : (D:ℝ) ≤ 2^D := by
    exact_mod_cast (show D < 2^D from Nat.lt_two_pow_self).le
  calc
    _ ≤ (D:ℝ)*T^(d+1) := by
      change 6*((C:ℝ)*(L+1:ℝ)^d) + 3*L + 32*T + 20 ≤ _
      unfold D
      push_cast
      linarith only [ht,hl,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg C)]
    _ ≤ 2^D*T^(d+1) := mul_le_mul_of_nonneg_right hd (pow_nonneg ht' _)
    _ ≤ _ := by
      unfold T
      rw [← pow_mul,← pow_add,← Nat.cast_mul,Real.rpow_natCast]
      apply pow_le_pow_right₀ (by norm_num)
      unfold B
      rw [Nat.add_mul, Nat.mul_right_comm (2^60) H]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right D hH) _

-- uses: sourceLength sourceExponent sourceTime Runs.padEncoded Runs.mono
theorem sourcePadding :
    ∃ (M : Machine) (B : ℝ), 0 < B ∧ ∀ x : GapSource, GapValid x → x.K^2 ≤ x.H →
      Runs M (gapBits x) (sourcePad x) ((2:ℝ)^(B*x.H)) := by
  obtain ⟨M,C,d,hm⟩ := sourceExponent
  obtain ⟨B,hB,hb⟩ := sourceTime C d
  refine ⟨padMachine M,B,hB,?_⟩
  intro x hx hk
  exact (hm x hx).padEncoded.mono (hb x.H _ hx.2.1 (sourceLength hx hk))

end SantaClaus
