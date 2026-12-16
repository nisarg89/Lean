import SantaClaus.Hardness.SATPowerChoice
import SantaClaus.Hardness.SATEnvelope

/-! Power-factor SAT bounds with real ε and the prescribed binary
rounding convention. Both deterministic and one-sided tests can consume
the resulting answer or grouped packet. -/
noncomputable section
namespace SantaClaus.SATPower
open Filter PowerControl RateCompiler SATEnvelope SATPowerChoice

def exponent (ε : ℝ) (n : ℕ) := (n:ℝ)^(3/(3+ε))

variable {ε : ℝ} {s : SATInput} {α : ℕ → ℝ} {u : SizeMode} {Q : Source → Prop}


-- uses: ListScale.square PowerControl.split
theorem growth (hε : 0 < ε) (he : ε ≤ 1) : Growth (exponent ε) := by
  refine ⟨fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := (PowerControl.split hN (by decide : 1 ≤ 3) hε).2.1
  have h₂ := ListScale.square hN (by decide : 1 ≤ 3) hε he
  simpa only [exponent,rate,Nat.cast_ofNat] using And.intro h₁ h₂

-- uses: SATPowerChoice.size PowerControl.split
theorem bill_le (hε : 0 < ε) (hk : 1 ≤ satSize s) :
    bill ε (.sat s) ≤ 2 * exponent ε (satSize s) := by
  have h₂ : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hN : (1:ℝ) ≤ satSize s := by exact_mod_cast hk
  have h₁ := (PowerControl.split hN (by decide : 1 ≤ 3) hε).2.1
  rw [bill,SATPowerChoice.size]
  simp only [Source.V,Nat.cast_one,mul_one,h₂,Source.a,exponent,rate,Nat.cast_ofNat] at h₁ ⊢
  linarith

-- uses: RateCompiler.prepare SATPowerChoice.select Poly.map bill_le Runs.mono
theorem ready (G : Builder Q) (hs : ∀ s : SATInput, Q (.sat s))
    (hε : 0 < ε) (he : ε ≤ 1) (hr : PowerRounding (3/(3+ε)))
    (ha : Factor α) (hf : PowerFactor α ε) (u : SizeMode) : Ready u α (exponent ε) := by
  obtain ⟨D,K,h⟩ := RateCompiler.prepare G hε he ha hf u
  refine ⟨1,G.M,K*2,?_⟩
  apply (SATPowerChoice.select (src := fun x : Big 1 => x.val) D hε hr (fun x => x.property)).map
  rintro s _ ⟨t,ht,rfl⟩
  obtain ⟨w,hw,hw'⟩ := h _ (hs s.val) le_rfl t ht
  refine ⟨w,hw.mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_),hw'⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bill_le hε s.property) (Nat.cast_nonneg _)

-- uses: SATEnvelope.packet ready growth
theorem packet (G : Builder Q) (hs : ∀ s : SATInput, Q (.sat s))
    (hε : 0 < ε) (he : ε ≤ 1) (hr : PowerRounding (3/(3+ε)))
    (ha : Factor α) (hf : PowerFactor α ε) (u : SizeMode) :
    Packet u α (growth hε he) := by
  exact SATEnvelope.packet (growth hε he) (ready G hs hε he hr ha hf u)

-- uses: ready SATEnvelope.packet SATEnvelope.decide growth
theorem solve (G : Builder Q) (hs : ∀ s : SATInput, Q (.sat s))
    (hε : 0 < ε) (he : ε ≤ 1) (hr : PowerRounding (3/(3+ε))) (hf : PowerFactor α ε)
    (hv : GroupDecision.Verifier) (ha : Approx u α) : SATExp (exponent ε) := by
  have hg := growth hε he
  exact SATEnvelope.decide hg
    (SATEnvelope.packet hg (ready G hs hε he hr ha.1 hf u)) hv ha

end SantaClaus.SATPower
