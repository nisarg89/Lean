import SantaClaus.Hardness.CliqueRead

/-! Hardwire a group count above a fixed threshold. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity

def selected (K t k : ℕ) := if K ≤ k then t else 1

theorem selector (K t : ℕ) :
    ∃ (P : Machine) (D : ℕ), ∀ G : CliqueInput, 2 ≤ G.k → G.k ≤ G.V →
      Runs P (cliqueBits G) (searchInput (cliqueBits G) (selected K t G.k)) ((G.V:ℝ)^D) := by
  let f (w : Word) := selected K t (kRead w)
  have hf : UnaryFn f := UnaryFn.ite (FPPred.le (UnaryFn.const K) fixed_fp.2.1)
    (UnaryFn.const t) (UnaryFn.const 1)
  have hp : (fun w => searchInput w (f w)) ∈ FP :=
    Cobham.appendFn_mem_FP hf.mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) id_mem_FP)
  obtain ⟨P,C,d,run⟩ := runs_of_fp hp
  let A := C*128^d
  refine ⟨P,A+2*d,?_⟩
  intro G hk hv
  have hw := hk.trans hv
  have hq : kRead (cliqueBits G) = G.k := by
    rw [kRead,show fieldAt (cliqueBits G) 1 = natBits G.k from fieldAt_pack _ 1 (by simp)]
    exact cappedNat_bits (hv.trans ((graph_length G).1.trans (Nat.le_succ _)))
  have hr := run (cliqueBits G)
  dsimp only [f] at hr
  rw [hq] at hr
  apply hr.mono
  have ha : (A:ℝ) ≤ (G.V:ℝ)^A := by
    exact_mod_cast ((Nat.lt_two_pow_self : A < 2^A).le.trans (Nat.pow_le_pow_left hw _))
  have hl : ((cliqueBits G).length:ℝ)+1 ≤ 128*(G.V:ℝ)^2 := by
    exact_mod_cast (show (cliqueBits G).length + 1 ≤ 128*G.V^2 by
      nlinarith [(graph_length G).2 hv])
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl d)
    (Nat.cast_nonneg C : (0:ℝ) ≤ C)).trans
  rw [mul_pow,←mul_assoc,pow_add,pow_mul _ 2 d]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [A,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using ha

theorem selection_time {P M : Machine} {x y z : Word} {W D : ℕ} {u v : ℝ}
    (hW : 2 ≤ W) (h : Runs P x y ((W:ℝ)^D)) (g : Runs M y z ((W:ℝ)^u))
    (hd : (D:ℝ) ≤ v) (hu : u ≤ v) :
    Runs (compose P M) x z ((W:ℝ)^(v+2)) := by
  have hw : (2:ℝ) ≤ W := by exact_mod_cast hW
  have hw' : (1:ℝ) ≤ W := by linarith
  have h₁ := Real.rpow_le_rpow_of_exponent_le hw' hd
  rw [Real.rpow_natCast] at h₁
  have h₂ := Real.rpow_le_rpow_of_exponent_le hw' hu
  have h₃ := (one_le_pow₀ hw').trans h₁
  apply (h.comp g).mono
  rw [Real.rpow_add (by positivity : (0:ℝ) < W),Real.rpow_two]
  have h₄ := mul_le_mul_of_nonneg_left (by nlinarith : (4:ℝ) ≤ (W:ℝ)^2)
    (zero_le_one.trans h₃)
  linarith [h.length_le]

end SantaClaus.Trial
