import SantaClaus.Hardness.UtilityChoice
import SantaClaus.Hardness.Parameters
import Algorithms.SC.Scale
import Algorithms.SC.Computable
import Algorithms.SC.Padding

/-! A computable XP budget, including the cost of expanding binary parameters and padding. -/
noncomputable section
namespace SantaClaus.PromiseTest
open Complexity

def cutoff (C b : ℕ) := gapCutoff (2*C) b

def span (b L : ℕ) := 2*b*(L+1)+1

def exponent (C : ℕ) (x : PromiseInput) :=
  cutoff C (promiseParam x) * Nat.clog 2 (span (promiseParam x) (promiseBits x).length)

def expanded (x : PromiseInput) := frame (promiseBits x) ++ List.replicate (promiseParam x) true

def setup (C : ℕ) (x : PromiseInput) :=
  frame (expanded x) ++ List.replicate (cutoff C (promiseParam x)) true

def padded (C : ℕ) (x : PromiseInput) :=
  frame (setup C x) ++ List.replicate (2^exponent C x) true

def Clock (T : Scale PromiseInput) :=
  ∀ y, T.Call promiseBits y → ∃ (M : Machine) (f d : ℕ → ℕ), Computable f ∧ Computable d ∧
    ∀ x, Runs M (promiseBits x) (y x)
      (f (promiseParam x) * ((promiseBits x).length+1:ℝ)^d (promiseParam x))

theorem request_bounds (x : PromiseInput) :
    bits x.1 ≤ (promiseBits x).length ∧ x.1.n ≤ (promiseBits x).length+1 ∧
    x.1.m ≤ (promiseBits x).length+1 := by
  have h : bits x.1 ≤ (promiseBits x).length := by
    simp [promiseBits,request,bits,pack,frame]
  obtain ⟨hm,hn⟩ := Capped.dimensions x.1
  exact ⟨h,by omega,by omega⟩

theorem padding_bounds (C : ℕ) (x : PromiseInput) :
    let L := (promiseBits x).length
    let b := promiseParam x
    let K := cutoff C b
    (x.1.n < K → (gridWidth x.1.m b+1)^x.1.n ≤ 2^exponent C x) ∧
      2^exponent C x ≤ ((4*b+2)*(L+1))^K := by
  let L := (promiseBits x).length
  let b := promiseParam x
  let K := cutoff C b
  let N := span b L
  have hb : 0 < b := x.2.property
  have hn : 1 < N := by unfold N span; nlinarith
  have hh : 2^exponent C x = (2 ^ Nat.clog 2 N)^K := by
    unfold exponent
    rw [Nat.mul_comm,pow_mul]
  have hc : 2 ^ Nat.clog 2 N ≤ 2*N := by
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
    have h₁ := Nat.clog_pos (by decide : 1 < 2) hn
    have he : 2^Nat.clog 2 N = 2^(Nat.clog 2 N).pred * 2 := by
      rw [←pow_succ,Nat.add_one,Nat.succ_pred_eq_of_pos h₁]
    omega
  have hw : max 1 x.1.m ≤ L+1 := max_le (Nat.succ_pos _) (request_bounds x).2.2
  have hl : gridWidth x.1.m b + 1 ≤ N :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _
  dsimp only
  rw [hh]
  constructor
  · intro h
    exact (Nat.pow_le_pow_left (hl.trans (Nat.le_pow_clog (by decide) N)) _).trans
      (Nat.pow_le_pow_right (by positivity) h.le)
  · apply Nat.pow_le_pow_left
    apply hc.trans
    change 2*(2*b*(L+1)+1) ≤ (4*b+2)*(L+1)
    nlinarith

theorem computable_power {f d : ℕ → ℕ} (hf : Computable f) (hd : Computable d) :
    Computable (fun k => f k ^ d k) := by
  have h : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact h.to_comp.comp hf hd

theorem cutoff_computable (C : ℕ) : Computable (cutoff C) := by
  have ht : Computable (fun k : ℕ => 2*k) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  exact computable_power (Primrec.nat_mul.to_comp.comp (Computable.const (2*C))
    (computable_natPow ht 3)) ht

theorem clock_of {f d : ℕ → ℕ} (hf : Computable f) (hd : Computable d)
    (T : Scale PromiseInput) (h : ∀ x, T.bound x =
      f (promiseParam x) * ((promiseBits x).length+1:ℝ)^d (promiseParam x)) :
    Clock T := by
  intro y hy
  obtain ⟨M,A,e,run⟩ := hy.time
  refine ⟨M,fun b => A * f b ^ e,fun b => d b * e,
    Primrec.nat_mul.to_comp.comp (Computable.const A) (computable_natPow hf e),
    Primrec.nat_mul.to_comp.comp hd (Computable.const e),fun x => ?_⟩
  simpa only [h,mul_pow,pow_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc] using run x

theorem budget (C d : ℕ) {δ : ℕ → ℕ} (hδ : Computable δ) :
    ∃ T : Scale PromiseInput, Clock T ∧
      T.Small (fun x => (promiseBits x).length) ∧
      T.Small (fun x => promiseParam x) ∧
      T.Small (fun x => δ (promiseParam x)) ∧
      T.Small (fun x => (2:ℝ)^exponent C x) ∧
      T.Small (fun x => (C:ℝ) * (x.1.n:ℝ)^(C*(2*promiseParam x)) * (bits x.1 + 1:ℝ)^d) := by
  let f (b : ℕ) := (4*b+2)^cutoff C b + b + δ b + C + 1
  let D (b : ℕ) := cutoff C b + C*(2*b) + d + 1
  have hK := cutoff_computable C
  have hp : Computable (fun b : ℕ => (4*b+2)^cutoff C b) :=
    computable_power (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.id) (Computable.const 2)) hK
  have hf : Computable f := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hp Computable.id) hδ) (Computable.const C)) (Computable.const 1)
  have hD : Computable D := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp hK (Primrec.nat_mul.to_comp.comp (Computable.const C)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))) (Computable.const d))
      (Computable.const 1)
  let T : Scale PromiseInput :=
    ⟨fun x => f (promiseParam x) * ((promiseBits x).length+1:ℝ)^D (promiseParam x),
      fun x => one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast (show 1 ≤ f (promiseParam x) from Nat.succ_pos _)) (one_le_pow₀ (by simp))⟩
  have hF (x : PromiseInput) : (f (promiseParam x):ℝ) ≤ T.bound x :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  refine ⟨T,clock_of hf hD T (fun _ => rfl),T.self.mono ?_,T.self.mono ?_,T.self.mono ?_,
    T.self.mono ?_,T.self.mono ?_⟩
  · intro x
    apply le_trans _ (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ f (promiseParam x) from Nat.succ_pos _) :
        (1:ℝ) ≤ f (promiseParam x)))
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by simp) (Nat.succ_ne_zero _))
  · intro x
    apply le_trans _ (hF x)
    exact_mod_cast (show promiseParam x ≤ f (promiseParam x) by unfold f; omega)
  · intro x
    apply le_trans _ (hF x)
    exact_mod_cast (show δ (promiseParam x) ≤ f (promiseParam x) by unfold f; omega)
  · intro x
    have h := (padding_bounds C x).2
    rw [mul_pow] at h
    let b := promiseParam x
    refine le_trans (by exact_mod_cast h :
      (2:ℝ)^exponent C x ≤ (((4*b+2)^cutoff C b:ℕ):ℝ) *
        ((promiseBits x).length+1:ℝ)^cutoff C b) ?_
    exact mul_le_mul (by exact_mod_cast (show (4*b+2)^cutoff C b ≤ f b by unfold f; omega))
      (pow_le_pow_right₀ (by simp) (show cutoff C b ≤ D b by unfold D; omega))
      (by positivity) (by positivity)
  · intro x
    let b := promiseParam x
    let L := (promiseBits x).length
    obtain ⟨hl,hn,_⟩ := request_bounds x
    have hn' : (x.1.n:ℝ) ≤ L+1 := by exact_mod_cast hn
    have hl' : (bits x.1:ℝ)+1 ≤ L+1 := by exact_mod_cast Nat.add_le_add_right hl 1
    rw [mul_assoc]
    refine mul_le_mul (by exact_mod_cast (show C ≤ f b by unfold f; omega)) ?_
      (by positivity) (by positivity)
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hn' _)
      (pow_le_pow_left₀ (by positivity) hl' _) (by positivity) (by positivity)).trans
    rw [←pow_add]
    exact pow_le_pow_right₀ (by simp) (show C*(2*b)+d ≤ D b by unfold D; omega)

end SantaClaus.PromiseTest
