import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCoordinateFormula
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP
import ArithmeticPrograms.Rational.RationalWordOpsFP

/-! Decide whether a simple root occurs in the prefix leading from a Kuhn cell's base to a vertex. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnPrefixDirection
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
abbrev W := List Bool
def hit (perm : W→W) (ctx : W→W) (k i : W→ℕ) (z : W) : Prop :=
  ∃ h<k z, perm (pair (ctx z) (List.replicate h true))= (i z).bits
theorem hit_pred {perm ctx : W→W} {k i : W→ℕ} (hp : perm∈FP) (hc : ctx∈FP) (hk : UnaryFn k) (hi : UnaryFn i) :
    FPPred (hit perm ctx k i) := by
  have look : (fun u=>perm (pair (ctx (pairFst u)) (pairSnd u)))∈FP :=
    mem_FP_comp (mem_FP_pair (mem_FP_comp Cobham.fstBlock_mem_FP hc) Cobham.sndBlock_mem_FP) hp
  have eq:=FPWordPredicates.wordEq look (bits_mem_FP (hi.comp Cobham.fstBlock_mem_FP))
  exact (FPPred.exists_lt hk eq).of_iff (fun z=>by simp [hit])
private theorem bits_inj {u v : ℕ} (h : u.bits=v.bits) : u=v := by
  simpa only [Nat.fromBitsLE_bits] using congrArg Nat.fromBitsLE h
theorem hit_exact {perm ctx : W→W} {k i : W→ℕ} (z : W) {d : ℕ} (σ : Equiv.Perm (Fin d)) (t : Fin (d+1))
    (pos : k z=t.val) (spells : ∀ h : Fin d,perm (pair (ctx z) (List.replicate h.val true))= (σ h).val.bits) :
    hit perm ctx k i z ↔ SpernerKuhnCoordinateFormula.prefixFlag σ t (i z)=1 := by
  unfold hit SpernerKuhnCoordinateFormula.prefixFlag
  by_cases hi : i z<d
  · let j : Fin d:=⟨i z,hi⟩
    simp only [hi,dif_pos]
    constructor
    · rintro ⟨h,hk,he⟩
      have hh : h<d:=by have ht:=t.isLt;omega
      have val := bits_inj ((spells ⟨h,hh⟩).symm.trans he)
      have eq : σ ⟨h,hh⟩=j:=Fin.ext val
      have inv : σ.symm j=⟨h,hh⟩:=by rw [←eq,Equiv.symm_apply_apply]
      change (if (σ.symm j).val < t.val then 1 else 0)=1
      rw [inv,if_pos (by simpa only [←pos] using hk)]
    · intro h
      change (if (σ.symm j).val < t.val then 1 else 0)=1 at h
      have lt : (σ.symm j).val<t.val:=by split at h <;> omega
      refine ⟨(σ.symm j).val,by simpa only [pos] using lt,?_⟩
      simpa only [Equiv.apply_symm_apply] using spells (σ.symm j)
  · rw [dif_neg hi]
    change _ ↔ (0:ℕ)=1
    simp only [Nat.zero_ne_one,iff_false]
    rintro ⟨h,hk,he⟩
    have hh : h<d:=by have ht:=t.isLt;omega
    have val:=bits_inj ((spells ⟨h,hh⟩).symm.trans he)
    have bound:=(σ ⟨h,hh⟩).isLt
    omega
end FairDivision.FE.MixedManna.KuhnPrefixDirection
