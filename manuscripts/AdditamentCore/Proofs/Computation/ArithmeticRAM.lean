import AdditamentCore.Proofs.Computation.ClippingRAM
import AdditamentCore.Proofs.Computation.CoefficientBounds

/-! Scalar-width bounds for the writes of the verified clipping block. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming
open AdditamentPB EF1FPO.V5RamSize
open scoped BigOperators

/-- An upper bound covering every breakpoint evaluation, prefix sum, and
final product in a single clipping row. -/
def clipRowBits (m L G A : ℕ) : ℕ :=
  3 + 2 * (G + A + m*L + 4*L + 2*clippingCoefficientHeight m L + m + 2)

theorem ClippingRowSafe.of_envelope {m L D G A : ℕ}
    (W : Finset (Fin m)) (u p : Fin m → ℚ) (t : ℚ)
    (hD : 0 < D) (hG : D ≤ 2^G) (ht : Height L t)
    (hu : ∀ c, 0 ≤ u c ∧ u c ≤ 1 ∧ Height L (u c))
    (hp : ∀ c, RationalEnvelope D A (p c)) :
    ClippingRowSafe (fun x => RAM.ratBits x ≤ clipRowBits m L G A) W u p t := by
  obtain ⟨U,hUpos,hUbound,hUdiv⟩ := common_factor_of_finite (fun c : Fin m => (u c).den)
    (fun c => ⟨(u c).den_pos,(hu c).2.2.2⟩)
  rw [Fintype.card_fin] at hUbound
  have hUtility (c : Fin m) : (u c).den ∣ U ∧ |u c| ≤ 1 :=
    ⟨hUdiv c, (abs_of_nonneg (hu c).1).symm ▸ (hu c).2.1⟩
  let C := clippingCoefficientHeight m L
  have hBasic : 0 < t.den * U * D := Nat.mul_pos (Nat.mul_pos t.den_pos hUpos) hD
  have hBaseBound : t.den * U * D ≤ 2^(L+m*L+G) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul ht.2 hUbound) hG
  have lower {x : ℚ} {F B g : ℕ}
      (hf : 0 < F) (hg : F ≤ 2^g) (he : RationalEnvelope F B x)
      (hc : B+g ≤ G+A+m*L+4*L+2*C+m+2) :
      RAM.ratBits x ≤ clipRowBits m L G A := by
    apply (ratBits_of_dvd_and_abs hf he.1 hg he.2).trans
    unfold clipRowBits
    change 3 + 2*(B+g) ≤ 3 + 2*(G+A+m*L+4*L+2*C+m+2)
    omega
  have hBreakpoint (c : Fin m) :
      let v := p c/u c
      (RAM.ratBits v ≤ clipRowBits m L G A) ∧
        (∀ e, RAM.ratBits (u e*v) ≤ clipRowBits m L G A) ∧
        ∀ T, RAM.ratBits (rationalClipMass T u p t v) ≤ clipRowBits m L G A := by
    let F := t.den*U*((u c)⁻¹).den*D
    have hF : 0 < F :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos t.den_pos hUpos) ((u c)⁻¹).den_pos) hD
    have hFbound : F ≤ 2^(L+m*L+L+G) := by
      dsimp [F]
      simp only [pow_add]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul ht.2 hUbound) ((hu c).2.2.inv).2) hG
    obtain ⟨hr,hm,hM⟩ := rationalClipBreakpoint_envelope u p t c ht (hu c).2.2 hUtility hp
    exact ⟨lower hF hFbound hr (by omega),
      fun e => lower hF hFbound (hm e).1 (by omega),
      fun T => lower hF hFbound (hM T) (by omega)⟩
  obtain ⟨K,hK,hKB,hRate⟩ :=
    rationalClipScanRate_envelope W u p t ht (fun c _ => ⟨(hu c).1,(hu c).2.2⟩) (fun c _ => hp c)
  have hKB' : K*D ≤ 2^(C+G) := by
    rw [pow_add]
    exact Nat.mul_le_mul hKB hG
  have hRB := Nat.mul_pos hK hD
  refine ⟨?_,?_,fun c _ _ => (hBreakpoint c).1,
    fun c e _ _ => (hBreakpoint c).2.1 e,fun c _ _ T => (hBreakpoint c).2.2 T,
    ?_,?_,lower hRB hKB' hRate (by omega),?_⟩
  · have h : RAM.ratBits (0:ℚ) = 3 := by decide
    rw [h]
    unfold clipRowBits
    omega
  · have h : RAM.ratBits (1:ℚ) = 3 := by decide
    rw [h]
    unfold clipRowBits
    omega
  · intro T
    obtain ⟨hp,hp',_,_⟩ := rationalClipSums_envelope u p t T ∅ ht hUtility hp
    exact ⟨lower hBasic hBaseBound hp (by omega),lower hBasic hBaseBound hp' (by omega)⟩
  · intro T
    obtain ⟨_,_,hf,hf'⟩ := rationalClipSums_envelope u p t ∅ T ht hUtility hp
    exact ⟨lower hBasic hBaseBound hf (by omega),lower hBasic hBaseBound hf' (by omega)⟩
  · intro c _
    have hb : (u c).den*(K*D) ≤ 2^(L+(C+G)) := by
      rw [pow_add]
      exact Nat.mul_le_mul (hu c).2.2.2 hKB'
    exact lower (Nat.mul_pos (u c).den_pos hRB) hb (hRate.mul_fixed_unit (hUtility c).2) (by omega)

end AdditamentPB.SearchRAM
