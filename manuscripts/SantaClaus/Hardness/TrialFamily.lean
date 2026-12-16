import SantaClaus.Hardness.TrialBudget
import SantaClaus.Hardness.GroupingRun
import SantaClaus.Hardness.Parameters

/-! One interface for fixed-factor algorithms and uniform approximation schemes. -/
noncomputable section
namespace SantaClaus.Trial

def ask (uniform : Bool) (I : Inst) (b : ℕ) := if uniform then request I b else encode I

structure Family (u v : SizeMode) (e g : ℕ → ℕ) (p : ℕ → ℝ) where
  M : Machine
  uniform : Bool
  d : ℕ
  positive : ∀ b, 0 < b → 0 ≤ p b
  run : ∀ b, 0 < b → ∀ I : Inst, Restricted I → e b ≤ sizeOfSC u I →
    ∃ (a : Alloc I) (f : ℝ),
      Runs M (ask uniform I b) (out I a)
        (g b * (sizeOfSC v I : ℝ) ^ p b * (bits I + 1 : ℝ) ^ d) ∧
      1 ≤ f ∧ f ≤ (2 : ℝ) ^ e b * (sizeOfSC u I : ℝ) ^ (1 / (b : ℝ)) ∧
      (opt I : ℝ) ≤ f * (score I a : ℝ)

def cost (C H : ℕ) (p : ℝ) (g : ℕ) := ((g : ℝ) + 1) * (2 : ℝ) ^ (C * (H : ℝ) * (1+p))

variable {u v : SizeMode} {α : ℕ → ℝ} {e c g : ℕ → ℕ} {p : ℕ → ℝ}

theorem effective (he : Effective α) (ha : Approx u α) :
    ∃ (e g : ℕ → ℕ), Computable e ∧ Computable g ∧
      Nonempty (Family u .length e g (fun _ => 0)) := by
  obtain ⟨hα,τ,hτ,h⟩ := he
  obtain ⟨_,M,C,d,run⟩ := ha
  refine ⟨τ,fun _ => C,hτ,Computable.const _,⟨⟨M,false,d,fun _ _ => le_rfl,?_⟩⟩⟩
  intro b hb I hI hn
  obtain ⟨w,hw,a,rfl,ha⟩ := run ⟨I,hI⟩
  have hf := hα _ (sizeOfSC_pos u I)
  refine ⟨a,α (sizeOfSC u I),?_,hf,?_,ha⟩
  · simpa only [ask, Bool.false_eq_true, ↓reduceIte, Real.rpow_zero, mul_one, bits] using hw
  · exact ((h b hb).2 _ hn).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num)))

theorem scheme (ha : AccuracyScheme u v c g p)
    (hc : ∀ b, 0 < b → c b ≤ 2 ^ e b) :
    Nonempty (Family u v e g p) := by
  obtain ⟨M,d,h⟩ := ha
  refine ⟨⟨M,true,d,fun b hb => (h b hb).2.2.1,?_⟩⟩
  intro b hb I hI _
  obtain ⟨hc',_,_,run⟩ := h b hb
  obtain ⟨a,hw,ha⟩ := run I hI
  refine ⟨a,_,hw,?_,?_,ha⟩
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ c b from hc'))
      (Real.one_le_rpow (by exact_mod_cast sizeOfSC_pos u I) (by positivity))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc b hb) (by positivity)

theorem cost_lo (C H : ℕ) {p : ℝ} (hp : 0 ≤ p) (g : ℕ) :
    (2 : ℝ)^(C * (H:ℝ)) ≤ cost C H p g := by
  apply le_trans _ (le_mul_of_one_le_left (by positivity : (0:ℝ) ≤
    (2:ℝ)^(C * (H:ℝ) * (1+p))) (show 1 ≤ (g:ℝ)+1 from by simp))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_mul_of_one_le_right (by positivity) (by linarith))

theorem cost_hi {C H : ℕ} {r : ℝ} (hr : 0 ≤ r) (D d : ℕ) (I : Inst) (v : SizeMode)
    (hs : ∀ z, lg (sizeOfSC z I) ≤ C * (H:ℝ)) :
    D * (sizeOfSC v I : ℝ)^r * (bits I + 1 : ℝ)^d ≤
      cost C H r D * (cost C H r D + 1)^d := by
  have bound (z : SizeMode) : (sizeOfSC z I : ℝ) ≤ (2:ℝ)^(C * (H:ℝ)) := by
    have hp : 0 < (sizeOfSC z I : ℝ) := by exact_mod_cast sizeOfSC_pos z I
    calc
      _ = (2:ℝ)^lg (sizeOfSC z I) :=
        (Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hp).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (hs z)
  have hb : (bits I : ℝ) ≤ cost C H r D := (bound .length).trans (cost_lo _ _ hr _)
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (add_le_add_left hb _) _)
    (by positivity) (by unfold cost; positivity)
  apply mul_le_mul (by linarith : (D:ℝ) ≤ D + 1) _ (by positivity) (by positivity)
  apply (Real.rpow_le_rpow (by positivity) (bound v) hr).trans
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
    (by linarith : r ≤ 1+r) (by positivity))

end SantaClaus.Trial
