import SantaClaus.Hardness.GroupDecision
import Algorithms.SC.Scale

/-! A polynomial-time preparation step, a grouped construction, and the
approximation test run consecutively. The same deterministic packet is
also suitable for the one-sided test. -/
noncomputable section
namespace SantaClaus.RunEnvelope
open GroupDecision

variable {X : Type} {raw : X → Word} {P : X → Prop} {u : SizeMode} {α : ℕ → ℝ}
    {T : Scale X} {G : Machine} {K : ℕ} {f : X → ℝ}

def scale (f : X → ℝ) (hf : ∀ x, 1 ≤ f x) : Scale X where
  bound x := (2:ℝ) ^ f x
  one x := Real.one_le_rpow (by norm_num) (zero_le_one.trans (hf x))

def Request (u : SizeMode) (α : ℕ → ℝ) (G : Machine) (K : ℕ) (P : Prop)
    (L : ℝ) (z : Word) : Prop :=
  ∃ w, Runs G z w ((2:ℝ)^((K:ℝ)*L)) ∧ Testable u α P w


-- uses:
theorem exp_small (hf : ∀ x, 1 ≤ f x) (K : ℕ) :
    (scale f hf).Small (fun x => (2:ℝ)^((K:ℝ)*f x)) := by
  refine ⟨1,K,fun x => ?_⟩
  change (2:ℝ) ^ ((K:ℝ)*f x) ≤ (1:ℕ) * ((2:ℝ)^f x)^K
  rw [Nat.cast_one,one_mul,mul_comm (K:ℝ),Real.rpow_mul (by norm_num),Real.rpow_natCast]

-- uses:
theorem absorb {L : ℝ} (hL : 1 ≤ L) (C d : ℕ) :
    (C:ℝ) * ((2:ℝ)^L)^d ≤ (2:ℝ)^(((C+d:ℕ):ℝ)*L) := by
  have hc : (C:ℝ) ≤ (2:ℝ)^(C*L) := by
    have h : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast (Nat.lt_two_pow_self (n := C)).le
    rw [← Real.rpow_natCast] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_right (by positivity) hL))
  rw [Nat.cast_add,add_mul,Real.rpow_add (by norm_num),mul_comm (d:ℝ),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) L, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

-- uses: Scale.Small.poly
theorem poly {post : X → Word → Prop} (hl : T.Small (fun x => (raw x).length))
    (h : Poly raw post) : ∃ out : X → Word, T.Call raw out ∧ ∀ x, post x (out x) := by
  obtain ⟨M,C,d,hM⟩ := h
  choose out ho hp using hM
  exact ⟨out,⟨M,_,hl.poly (fun _ => Nat.cast_nonneg _) C d,ho⟩,hp⟩

-- uses: exp_small poly Scale.Call.trans
theorem packet (hf : ∀ x, 1 ≤ f x)
    (hl : (scale f hf).Small (fun x => (raw x).length))
    (hp : Poly raw (fun x => Request u α G K (P x) (f x))) :
    ∃ out : X → Word, (scale f hf).Call raw out ∧ ∀ x, Testable u α (P x) (out x) := by
  obtain ⟨z,hz,hz'⟩ := poly hl hp
  choose out hrun htest using (show ∀ x, ∃ w,
    Runs G (z x) w ((2:ℝ)^((K:ℝ)*f x)) ∧ Testable u α (P x) w from hz')
  exact ⟨out,hz.trans ⟨G,_,exp_small hf K,hrun⟩,htest⟩

-- uses: packet poly absorb Scale.Call.time Scale.Call.size Scale.Call.trans GroupDecision.decide
theorem decide (hf : ∀ x, 1 ≤ f x)
    (hl : (scale f hf).Small (fun x => (raw x).length))
    (hp : Poly raw (fun x => Request u α G K (P x) (f x)))
    (hv : Verifier) (ha : Approx u α) :
    ∃ (M : Machine) (C : ℕ), ∀ x, Decision M (raw x) (P x) ((2:ℝ)^((C:ℝ)*f x)) := by
  obtain ⟨out,hout,ht⟩ := packet hf hl hp
  obtain ⟨answer,ha',he⟩ := poly hout.size (GroupDecision.decide hv ha ht)
  obtain ⟨M,C,d,hM⟩ := (hout.trans ha').time
  refine ⟨M,C+d,fun x => ?_⟩
  obtain ⟨b,hb,he⟩ := he x
  have hh := (hM x).mono (absorb (hf x) C d)
  rw [hb] at hh
  exact ⟨b,hh,he⟩

end SantaClaus.RunEnvelope
