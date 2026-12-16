import SantaClaus.Hardness.Effective
import SantaClaus.Hardness.SATBounds
import SantaClaus.Hardness.SATRead
import SantaClaus.Algorithm.ExchangeNumbers

/-! A seventh-root trial with an explicit uniform prefactor bound. -/
noncomputable section
namespace SantaClaus
open Complexity Trial
open scoped Classical

-- endpoint
-- uses: Trial.trial_estimate Trial.builder scoreVerifier unary_ceil_root
theorem accuracySAT (c g : ℕ → ℕ) (p : ℕ → ℝ) (γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ < 1/3)
    (h : AccuracyScheme .agents .agents c g p)
    (hb : ∃ D : ℕ, ∀ b : ℕ, 0 < b → c b ≤ 2^(D*b) ∧ g b ≤ 2^(D*b) ∧ p b ≤ D * (b : ℝ)^γ) :
    SATExp (fun n => (n : ℝ) ^ ((6+3*γ)/7)) := by
  obtain ⟨D,hD⟩ := hb
  obtain ⟨B⟩ := Trial.builder
  let e (b : ℕ) := D*b
  obtain ⟨F⟩ := scheme h (e := e) (fun b hb => (hD b hb).1)
  have ht : ∀ n : Word → ℕ, UnaryFn n → UnaryFn (fun w => groups (n w)) := by
    intro n hn
    simpa only [groups,Nat.cast_ofNat] using
      unary_ceil_root hn (UnaryFn.const 7) (fun _ => by decide)
  obtain ⟨R⟩ := sat_read ht (fun n hn => (groups_bounds n hn).1)
    (fun n hn => (groups_bounds n hn).2.1)
  let t (s : SATInput) := groups (max 1 (satSize s))
  let b (s : SATInput) := parameter (a := 3) B (t s)
  let H (s : SATInput) := height (a := 3) B e (satSource s) (t s)
  let T := satScale ((6+3*γ)/7)
  have hraw : T.Call satBits satWord := satWord_call (sat_scale_size (by linarith))
  have he := (UnaryFn.const D).mul
    ((UnaryFn.const (2*B.C*B.C)).mul (R.count_fp.pow_const 3))
  have hprep : T.Call satWord (fun s => prepared (satSource s) (t s) (H s) (b s)) := by
    apply Scale.fp hraw.size
      (mem_FP_comp (Cobham.appendFn_mem_FP (frame_fp id_mem_FP) he.mem_FP) (setup_fp B R))
    intro s
    simp only [Function.comp_apply,id_eq,setup,(frame_split _ _).1,(frame_split _ _).2,
      R.k_eq,R.bits_eq,R.V_eq,R.count_eq,List.length_replicate]
    rfl
  have hcost : T.Small (fun s => cost B.C (H s) (p (b s)) (g (b s))) := by
    apply sat_scale_exp (C := satCoefficient B.C₀ B.C D γ)
    intro s
    unfold H height
    rw [(satSource_shape s).1,(satSource_shape s).2.1]
    exact trial_estimate B.C₀ B.C D (satSize s) hγ B.pos F.positive
      (fun b hb => (hD b hb).2)
  have hw := F.decision scoreVerifier B.pos R.start
    (fun s => by rw [R.degree]; rfl)
    (fun s => by rw [R.degree]; exact Nat.le_add_left _ _)
    hprep (constructor_run B R e) hcost
  apply sat_scale_result
  simpa only [satSource_yes] using hraw.trans hw

end SantaClaus
