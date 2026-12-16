import SantaClaus.Hardness.PowerControl
import SantaClaus.Hardness.RunEnvelope

/-! A single grouping machine with a uniform choice of budget for all
positive source sizes. Only the argument for the degree and source
predicate varies between the SAT and list specializations. -/
noncomputable section
namespace SantaClaus.RateCompiler
open PowerControl GroupDecision RunEnvelope Complexity

structure Builder (Q : Source → Prop) where
  M : Machine
  B : ℕ
  C : ℕ
  pos : 0 < C
  run : ∀ s, Q s → ∀ t, 1 ≤ t → t ≤ s.k → ∀ H : ℕ,
    B * max (s.x / t) ((t:ℝ)^s.a) ≤ H → GroupingRun M C s t H H

def bill (ε : ℝ) (s : Source) := lg (2*s.V) + rate s.x s.a ε

def setup (D : ℕ) (s : Source) (t : ℕ) :=
  pack [s.bits,natBits t,natBits (height D s.a s.k s.V t)]

structure Choice (ε : ℝ) (s : Source) (t : ℕ) : Prop where
  start : 1 ≤ t
  stop : t ≤ s.k
  upper : (t:ℝ) ≤ 4 * count s.x s.a ε
  lower : t = s.k ∨ count s.x s.a ε ≤ 2*t

variable {ε : ℝ} {s : Source} {Q : Source → Prop} {α : ℕ → ℝ} {u : SizeMode}

-- uses:
theorem degree (s : Source) : 1 ≤ s.a ∧ s.a ≤ 6 := by
  cases s <;> norm_num [Source.a]

-- uses: Trial.budget_fp bits_mem_FP frame_fp
theorem setup_fp (D a : ℕ) {w : Word → Word} {k V t : Word → ℕ}
    (hw : w ∈ FP) (hk : UnaryFn k) (hv : UnaryFn V) (ht : UnaryFn t) :
    (fun z => pack [w z,natBits (t z),natBits (height D a (k z) (V z) (t z))]) ∈ FP := by
  have h := Trial.budget_fp D 0 a hk hv ht (UnaryFn.const 0)
  exact Cobham.appendFn_mem_FP (frame_fp hw)
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP ht))
      (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP h)) (constFn_mem_FP [])))

-- uses: roundsLog_bounds
theorem size (hk : 1 ≤ s.k) (hv : 1 ≤ s.V) : 1 ≤ s.x := by
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (roundsLog_bounds hv).1

-- uses: PowerControl.height_bounds PowerControl.height_upper PowerControl.pay degree size GroupDecision.testable Runs.mono
theorem trial (G : Builder Q) (hε : 0 < ε) (he : ε ≤ 1) {D E : ℕ}
    (hD : 1 ≤ D) (hB : G.B ≤ D) (hpay : (E:ℝ)*4^7 ≤ (D:ℝ)^ε)
    (hf : ∀ (t a : ℕ) (H : ℝ), 1 ≤ t → 1 ≤ H →
      E * (t:ℝ)^a ≤ H^ε → Enough α G.C t a H)
    (hs : Q s) (hv : 1 ≤ s.V) {t : ℕ} (ht : Choice ε s t) :
    Request u α G.M (G.C * (5000*D)) s.yes (bill ε s) (setup D s t) := by
  let H := height D s.a s.k s.V t
  obtain ⟨ha,ha'⟩ := degree s
  have hx := size (ht.start.trans ht.stop) hv
  have hlo : (D:ℝ)*max (s.x/t) ((t:ℝ)^s.a) ≤ H :=
    (height_bounds hv ht.start ht.stop).1
  have ht' : 1 ≤ (t:ℝ)^s.a := one_le_pow₀ (by exact_mod_cast ht.start)
  have hmax : (1:ℝ) ≤ max (s.x/t) ((t:ℝ)^s.a) := ht'.trans (le_max_right _ _)
  have hH := (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hD) hmax).trans hlo
  have hrun := G.run s hs t ht.start ht.stop H
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (zero_le_one.trans hmax)).trans hlo)
  have hf' := hf t s.a H ht.start hH
    (pay hx ha ha' hε he ht.start ht.upper hpay
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg D)).trans hlo))
  obtain ⟨w,hr,hw⟩ := testable (u := u) hrun hf'
  refine ⟨w,hr.mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_),hw⟩
  have hu := height_upper (D := D) hv ht.start ht.stop ha ha' hε he ht.upper ht.lower rfl
  rw [Nat.cast_mul,mul_assoc,bill,add_comm]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)

-- uses: PowerControl.sufficient PowerControl.constant trial
theorem prepare (G : Builder Q) (hε : 0 < ε) (he : ε ≤ 1)
    (ha : Factor α) (hf : PowerFactor α ε) (u : SizeMode) :
    ∃ D K : ℕ, ∀ s, Q s → 1 ≤ s.V → ∀ t : ℕ, Choice ε s t →
      Request u α G.M K s.yes (bill ε s) (setup D s t) := by
  obtain ⟨E,_,hh⟩ := sufficient ha hε he hf G.pos
  obtain ⟨D,hD,hB,hpay⟩ := constant E G.B hε
  exact ⟨D,_,fun _ hs hv _ ht => trial G hε he hD hB hpay hh hs hv ht⟩

end SantaClaus.RateCompiler
