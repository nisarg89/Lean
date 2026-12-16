import SantaClaus.Hardness.Probe
import SantaClaus.Hardness.ScoreVerifier
import SantaClaus.Hardness.ScanBounds

/-! Two efficiently checkable reasons to release a negative answer. -/
noncomputable section
namespace SantaClaus
open Complexity FairDivision.Optimization UniformLaxProgramFP Capped SlotWords
open scoped Classical

def UpperCertificate (α : ℕ → ℝ) : Prop :=
  Poly (fun x : {I : Inst // Restricted I} => encode x.val) (fun x w =>
    ∃ (a : Alloc x.val) (U : ℚ), w = pack [out x.val a, ratBits U] ∧
      opt x.val ≤ U ∧ (U : ℝ) ≤ α x.val.n * (score x.val a : ℝ))

namespace Trial
variable {α : ℕ → ℝ}

theorem upper_evidence (hf : Factor α) (h : UpperCertificate α) :
    Evidence α true := by
  let X (q : Question) : {I : Inst // Restricted I} := ⟨q.I,q.valid⟩
  have hx (q : Question) : fieldAt q.word 0 = encode (X q).val :=
    fieldAt_pack _ 0 (by simp)
  apply (field_call (h.pull X) (fieldAt_fp id_mem_FP (UnaryFn.const 0)) hx).bind
  apply poly_of_fp ((ratLE_fp (constFn_mem_FP (ratBits 1))
    (fieldAt_fp id_mem_FP (UnaryFn.const 1))).ite_mem_FP (constFn_mem_FP [])
      (constFn_mem_FP [true]))
  intro z
  let q := z.val.1
  obtain ⟨a,U,hw,hl,hu⟩ := z.property
  rw [hw,id_eq,fieldAt_pack _ 1 (by simp)]
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,ratLE_exact]
  have hlow (hy : q.yes) : 1 ≤ U := (q.good hy).symm.le.trans hl
  constructor
  · intro hn hy
    exact (hn (by simp [hlow hy])).elim
  · intro _ hm hn
    have ha : score q.I a ≤ opt q.I := Finset.le_sup' (score q.I) (Finset.mem_univ a)
    have hs : (score q.I a : ℝ) < 1/(q.A:ℝ) := by
      have hs := (Rat.cast_lt (K := ℝ)).mpr (ha.trans_lt (q.bad hn))
      push_cast at hs
      exact hs
    have hα := hf q.I.n q.I.hn
    have hq : (0:ℝ) < q.A := by exact_mod_cast q.pos
    have hu' : (U:ℝ) < 1 := by
      apply lt_of_lt_of_le (hu.trans_lt (mul_lt_mul_of_pos_left hs (zero_lt_one.trans_le hα)))
      rw [←mul_div_assoc,mul_one,div_le_iff₀ hq,one_mul]
      change 2*α q.I.n ≤ q.A at hm
      linarith
    have hlt : U < 1 := by exact_mod_cast hu'
    simp [hlt.not_ge]

theorem log_criterion {z : ℝ} (hz : 1 ≤ z) (A : ℕ) :
    (⌈lg z⌉₊ < (natBits A).length → z ≤ A) ∧
    (2*z ≤ A → ⌈lg z⌉₊ < (natBits A).length) := by
  have hp := zero_lt_one.trans_le hz
  have hlow := Nat.le_ceil (lg z)
  have hhigh := Nat.ceil_lt_add_one (show 0 ≤ lg z from Real.logb_nonneg (by norm_num : (1:ℝ)<2) hz)
  have h₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hlow
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hhigh.le
  have h₀ : (2:ℝ)^lg z = z := Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hp
  rw [h₀,Real.rpow_natCast] at h₁
  rw [Real.rpow_natCast,Real.rpow_add (by norm_num : (0:ℝ)<2),h₀,Real.rpow_one,mul_comm z] at h₂
  have hA : ⌈lg z⌉₊ < (natBits A).length ↔ 2^⌈lg z⌉₊ ≤ A := by
    rw [natBits,Nat.size_eq_bits_len,←not_le,Nat.size_le,not_lt]
  rw [hA]
  exact ⟨fun ha => h₁.trans (by exact_mod_cast ha),fun ha => by exact_mod_cast h₂.trans ha⟩

theorem log_evidence (hf : Factor α) (h : LogEvaluator α) :
    Evidence α true := by
  let X (q : Question) : ℕ+ := ⟨q.I.n,q.I.hn⟩
  have hu := field_dimensions_fp.1.comp (pairPack_fp
    (fieldAt_fp id_mem_FP (UnaryFn.const 0)) (constFn_mem_FP (ratBits 0)))
  let F (w : Word) := List.replicate (agentsField (pack [fieldAt w 0,ratBits 0])) true
  have hu' : F ∈ FP := hu.mem_FP
  have hx (q : Question) : F q.word = List.replicate (X q).val true := by
    unfold F
    rw [Question.word,fieldAt_pack _ 0 (by simp)]
    exact congrArg (fun j => List.replicate j true) (access q.I 0).1
  apply (field_call (h.pull X) hu' hx).retain.bind
  have hl := UnaryFn.length (fieldAt_fp frameBody_fp (UnaryFn.const 1))
  apply poly_of_fp ((FPPred.lt (cappedNat_fp frameRest_fp hl) hl).ite_mem_FP
    (constFn_mem_FP [true]) (constFn_mem_FP []))
  intro z
  let q := z.val.1
  obtain ⟨w,hw,he⟩ := z.property
  rw [hw,he,(frame_split _ _).1,(frame_split _ _).2,Question.word,fieldAt_pack _ 1 (by simp)]
  have ht := log_criterion (hf q.I.n q.I.hn) q.A
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,cappedNat,natBits,
    Nat.fromBitsLE_bits,min_lt_iff,lt_self_iff_false,or_false]
  split
  · exact ⟨fun _ _ => ht.1 (by assumption),by simp⟩
  · rename_i hn
    exact ⟨fun h => (h rfl).elim,fun _ hm _ => (hn (ht.2 hm)).elim⟩

end Trial
end SantaClaus
