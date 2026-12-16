import SantaClaus.Hardness.SATRead
import SantaClaus.Applications.MinSelectBounds
import SantaClaus.Applications.MinSelectTime

/-! A common bit-time implementation of the two SAT parameter choices. -/
noncomputable section
namespace SantaClaus.MinGroup
open Complexity
open scoped Classical
variable {d B : ℕ} {f : ℕ → ℝ} {good : Source → ℕ → ℕ → Prop}

def scale (hf : Adequate d f) : Scale SATInput :=
  ⟨fun q => (2:ℝ)^f (satSize q),fun q => Real.one_le_rpow (by norm_num) (hf _).1⟩

-- uses: height_bound
theorem exponential (hf : Adequate d f) (B C : ℕ) :
    (scale hf).Small (fun q => (2:ℝ)^((C:ℝ)*height d B (max 1 (satSize q)))) := by
  let L := 48 * stretch B * (5 * cost B * 2^(d+1))
  let D := C*L
  refine ⟨2^D,D,fun q => ?_⟩
  have h := mul_le_mul_of_nonneg_left (height_bound hf B (satSize q)) (Nat.cast_nonneg C)
  change _ ≤ (↑(2^D:ℕ) : ℝ) * ((2:ℝ)^f (satSize q))^D
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply h.trans
  unfold D L
  push_cast
  exact le_of_eq (by ring)

-- uses: exponential satWord_call satSource_shape sat_read allowed height_fp count_fp crossing
theorem satPlan (hd : 1 ≤ d) (hb : 1 ≤ B) (hf : Adequate d f) (fit : Fits d B good)
    (C : ℕ) :
    ∃ t H : SATInput → ℕ,
      (scale hf).Call satBits (fun q => EqualityMachine.input (Trial.satSource q) (t q) (H q)) ∧
      (scale hf).Small (fun q => (2:ℝ)^((C:ℝ)*H q)) ∧
      (scale hf).Small (fun q => (satBits q).length) ∧
      ∀ q, Allowed (Trial.satSource q) d (t q) (H q) ∧ good (Trial.satSource q) (t q) (H q) := by
  let n (q : SATInput) := max 1 (satSize q)
  let t (q : SATInput) := count d B (n q)
  let H (q : SATInput) := height d B (n q)
  obtain ⟨R⟩ := Trial.sat_read (count_fp d B)
    (fun _ h => (crossing d B h).1) (fun _ h => (crossing d B h).2.1)
  have ready (q : SATInput) :
      Allowed (Trial.satSource q) d (t q) (H q) ∧ good (Trial.satSource q) (t q) (H q) := by
    obtain ⟨hk,hv,ha⟩ := Trial.satSource_shape q
    have hk' : 1 ≤ (Trial.satSource q).k := by rw [hk]; exact le_max_left _ _
    have ok := allowed hd hb _ (R.valid q) hk' hv ha
    have margin := fit _ hk' ha
    rw [hk] at ok margin
    exact ⟨ok,margin⟩
  have smallH : (scale hf).Small (fun q => (H q:ℝ)) := by
    apply (exponential hf B 1).mono
    intro q
    rw [Nat.cast_one,one_mul,Real.rpow_natCast]
    exact_mod_cast (show H q < 2^(H q) from Nat.lt_two_pow_self).le
  have size : (scale hf).Small (fun q => satSize q) := by
    apply (smallH.pow (fun _ => Nat.cast_nonneg _) 2).mono
    intro q
    have ht := (ready q).1.2.2.2.1
    have ht' := R.start q
    have lo := (height_interval d B ht' (crossing d B (le_max_left 1 (satSize q))).2.1 rfl).1
    have hs : 0 < stretch B := by have := (stretching B).1; omega
    have h₁ : satSize q ≤ H q * t q := (le_max_right _ _).trans
      ((Nat.le_mul_of_pos_left _ hs).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 24)).trans lo))
    exact_mod_cast (h₁.trans (Nat.mul_le_mul_left _ ht)).trans_eq (sq _).symm
  refine ⟨t,H,?_,exponential hf B C,?_,ready⟩
  · have prep := Trial.satWord_call size
    have inputs := Cobham.appendFn_mem_FP (frame_fp R.bits_fp)
      (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP R.count_fp))
        (Cobham.appendFn_mem_FP
          (frame_fp (bits_mem_FP (height_fp d B _ Trial.satCount_fp))) (constFn_mem_FP [])))
    refine prep.map inputs ?_
    intro q
    simp only [R.bits_eq,R.count_eq,Trial.satCount_exact]
    rfl
  · apply (size.poly (fun _ => Nat.cast_nonneg _) 128 2).mono
    intro q
    exact_mod_cast satBits_length q

-- uses: satPlan satSource_yes
theorem sat (hd : 1 ≤ d) (hb : 1 ≤ B) (hf : Adequate d f) (fit : Fits d B good)
    (alg : Solves d good) : SATExp f := by
  obtain ⟨P,C,_,dec⟩ := alg
  obtain ⟨t,H,prep,small,_,valid⟩ := satPlan hd hb hf fit C
  have lookup : (scale hf).Call
      (fun q => EqualityMachine.input (Trial.satSource q) (t q) (H q))
      (fun q => [decide (satYes q)]) := by
    refine ⟨P,_,small,?_⟩
    intro q
    obtain ⟨b,run,correct⟩ := dec _ _ _ (valid q).1 (valid q).2
    have eq : b = decide (satYes q) :=
      Bool.eq_iff_iff.mpr ((correct.trans (Trial.satSource_yes q)).trans decide_eq_true_iff.symm)
    rw [eq] at run
    exact run
  obtain ⟨M,R,k,run⟩ := (prep.trans lookup).time
  exact ⟨M,R,k,fun q => ⟨_,run q,decide_eq_true_iff⟩⟩

end SantaClaus.MinGroup
