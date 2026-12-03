import EF1FPO.StronglyPolynomial.GridTrialPacket

/-! The row cap is exponential as a scalar but has only the short encoding
size. Reuse ShortScale's cap exponent and the checked bit/height arithmetic. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridQueryWidth
open OAI.Optimization.LinearProgramming RAM
open V5RamSize (Height)

theorem coefficient {D k pow : ℕ} (q : Fin D → ℚ) (z : Fin D → ℤ)
    (height : ∀ i, Height (V5ShortScaleRAM.height D k) (q i))
    (scaled : ∀ i, (2 : ℚ)^pow*q i=(z i:ℚ)) :
    ∀ i, Height (V5ShortScaleRAM.capExp D k pow) (z i : ℚ) ∧
      |(z i : ℚ)| ≤ (V5ShortScaleRAM.scale D k pow : ℚ) := by
  intro i
  have two : Height 1 (2 : ℚ) := by norm_num [Height]
  have raw := (two.pow pow).mul (height i)
  rw [scaled i] at raw
  have h : Height (V5ShortScaleRAM.capExp D k pow) (z i : ℚ) := by
    simpa [V5ShortScaleRAM.capExp] using raw
  refine ⟨h,?_⟩
  have n : (z i).natAbs ≤ V5ShortScaleRAM.scale D k pow := by
    simpa only [Rat.num_intCast,V5ShortScaleRAM.scale] using h.1
  have cast : ((z i).natAbs : ℚ) ≤ (V5ShortScaleRAM.scale D k pow : ℚ) := by exact_mod_cast n
  simpa only [Nat.cast_natAbs,Int.cast_abs] using cast

theorem prefix_width {e C H W : ℕ} (size : C=2^e) (room : e+3 ≤ H) (wide : 3+2*H ≤ W) :
    ∀ z ∈ ([0,1,C,2*(C : ℚ),3*(C : ℚ),3*(C : ℚ)+1,-(3*(C : ℚ)+1)] : List ℚ),
      ratBits z ≤ W := by
  have h0 : Height 0 (0 : ℚ) := by norm_num [Height]
  have h1 : Height 0 (1 : ℚ) := by norm_num [Height]
  have h2 : Height 1 (2 : ℚ) := by norm_num [Height]
  have h3 : Height 2 (3 : ℚ) := by norm_num [Height]
  have hC : Height e (C : ℚ) := by
    rw [size,Nat.cast_pow,Nat.cast_ofNat]
    simpa using h2.pow e
  have triple := h3.mul hC
  have up := triple.add h1
  intro z hz
  apply le_trans (b := 3+2*H) _ wide
  apply V5RamSize.Height.ratBits
  rcases (by simpa using hz : z=0 ∨ z=1 ∨ z=(C : ℚ) ∨ z=2*(C : ℚ) ∨ z=3*(C : ℚ) ∨
     z=3*(C : ℚ)+1 ∨ z=-(3*(C : ℚ)+1)) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0.mono (by omega)
  · exact h1.mono (by omega)
  · exact hC.mono (by omega)
  · exact (h2.mul hC).mono (by omega)
  · exact triple.mono (by omega)
  · exact up.mono (by omega)
  · exact up.neg.mono (by omega)

end EF1FPO.StronglyPolynomial.GridQueryWidth
