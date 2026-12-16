import Algorithms.SC.Compose
import Algorithms.SC.Retain
import Algorithms.SC.Frame

/-! Polynomial overhead for a sequence of word operations with a common time bound. -/
noncomputable section
namespace SantaClaus
open Complexity

variable {X : Type}

/-- The scale is used in the proof only. The machine receives just its input word. -/
structure Scale (X : Type) where
  bound : X → ℝ
  one : ∀ x, 1 ≤ bound x

namespace Scale

def Small (T : Scale X) (p : X → ℝ) : Prop :=
  ∃ (C d : ℕ), ∀ x, p x ≤ (C : ℝ) * T.bound x ^ d

def Call (T : Scale X) (a b : X → Word) : Prop :=
  ∃ (M : Machine) (t : X → ℝ), T.Small t ∧ ∀ x, Runs M (a x) (b x) (t x)

variable {T : Scale X} {p q : X → ℝ} {a b c : X → Word}

theorem self (T : Scale X) : T.Small T.bound := by
  exact ⟨1,1,fun x => by simp⟩

theorem const (T : Scale X) (n : ℕ) : T.Small (fun _ => n) := by
  exact ⟨n,0,fun x => by simp⟩

theorem Small.mono (hp : T.Small p) (h : ∀ x, q x ≤ p x) : T.Small q := by
  obtain ⟨C,d,hC⟩ := hp
  exact ⟨C,d,fun x => (h x).trans (hC x)⟩

theorem Small.add (hp : T.Small p) (hq : T.Small q) :
    T.Small (fun x => p x + q x) := by
  obtain ⟨C,d,hC⟩ := hp
  obtain ⟨D,e,hD⟩ := hq
  refine ⟨C+D,d+e,fun x => ?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add ((hC x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (T.one x) (Nat.le_add_right d e)) (by simp)))
    ((hD x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (T.one x) (Nat.le_add_left e d)) (by simp)))

theorem Small.mul (hp : T.Small p) (hq : T.Small q) (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) :
    T.Small (fun x => p x * q x) := by
  obtain ⟨C,d,hC⟩ := hp
  obtain ⟨D,e,hD⟩ := hq
  refine ⟨C*D,d+e,fun x => ?_⟩
  rw [Nat.cast_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hC x) (hD x) (hq₀ x) ((hp₀ x).trans (hC x))

theorem Small.pow (hp : T.Small p) (hp₀ : ∀ x, 0 ≤ p x) (n : ℕ) :
    T.Small (fun x => p x ^ n) := by
  obtain ⟨C,d,hC⟩ := hp
  refine ⟨C^n,d*n,fun x => ?_⟩
  rw [Nat.cast_pow,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (hp₀ x) (hC x) _

theorem Small.poly (hp : T.Small p) (hp₀ : ∀ x, 0 ≤ p x) (C d : ℕ) :
    T.Small (fun x => (C : ℝ) * (p x + 1)^d) := by
  have h : T.Small (fun x => p x + 1) := by simpa using hp.add (T.const 1)
  exact (T.const C).mul (h.pow (fun x => add_nonneg (hp₀ x) zero_le_one) d)
    (fun x => Nat.cast_nonneg _) (fun x => pow_nonneg (add_nonneg (hp₀ x) zero_le_one) _)

theorem fp (ha : T.Small (fun x => (a x).length)) {f : Word → Word} (hf : f ∈ FP)
    (he : ∀ x, f (a x) = b x) : T.Call a b := by
  obtain ⟨M,C,d,h⟩ := runs_of_fp hf
  refine ⟨M,_,ha.poly (fun _ => Nat.cast_nonneg _) C d,fun x => ?_⟩
  rw [← he x]
  exact h _

theorem Call.time (h : T.Call a b) :
    ∃ (M : Machine) (C d : ℕ), ∀ x, Runs M (a x) (b x) ((C : ℝ) * T.bound x ^ d) := by
  obtain ⟨M,t,⟨C,d,h⟩,run⟩ := h
  exact ⟨M,C,d,fun x => (run x).mono (h x)⟩

theorem Call.size (h : T.Call a b) : T.Small (fun x => (b x).length) := by
  obtain ⟨M,t,ht,h⟩ := h
  exact ht.mono (fun x => (h x).length_le)

theorem Call.trans (h : T.Call a b) (k : T.Call b c) : T.Call a c := by
  have hb := h.size
  obtain ⟨M,t,ht,run⟩ := h
  obtain ⟨N,u,hu,run'⟩ := k
  refine ⟨compose M N,_,?_,fun x => (run x).comp (run' x)⟩
  simpa using (((ht.add hb).add (T.const 1)).add hu)

theorem Call.map (h : T.Call a b) {f : Word → Word} (hf : f ∈ FP)
    (he : ∀ x, f (b x) = c x) : T.Call a c := by
  exact h.trans (fp h.size hf he)

theorem Call.retain (h : T.Call a b) (ha : T.Small (fun x => (a x).length)) :
    T.Call a (fun x => frame (a x) ++ b x) := by
  obtain ⟨M,t,ht,run⟩ := h
  refine ⟨SantaClaus.retain M,_,?_,fun x => (run x).retain⟩
  have hh := (T.const 3).mul ha (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
  simpa using (hh.add (T.const 3)).add ht

theorem Call.extend (h : T.Call a b) (k : T.Call b c) :
    T.Call a (fun x => frame (b x) ++ c x) := by
  exact h.trans (k.retain h.size)

end Scale
end SantaClaus
