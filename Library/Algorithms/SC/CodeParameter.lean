import Algorithms.SC.TowerPlan
import Algorithms.SC.Padding
import Algorithms.SC.FP
import Complexitylib.Classes.P

/-! Binary level and target-length interfaces for the unary tower computation. -/
noncomputable section
namespace SantaClaus.Tower
open Complexity

def Programs (e : CodeField ≃ Fin 16384) : Prop :=
  ∀ {j : Word → ℕ}, UnaryFn j → UnaryFn (fun w => 128 ^ j w) →
    ∃ F : Word → Word, F ∈ FP ∧ ∀ w, ∃ p : CodePair, p.r = towerLength (j w) ∧
      Computed (j w) p ∧ F w = codeBits e p

variable {e : CodeField ≃ Fin 16384}

private theorem budget (C d x r : ℕ) (hr : 1 ≤ r) (hx : x ≤ r) :
    30*((x:ℝ)+1)+x+1+C*((x:ℝ)+1)^d ≤ ((r:ℝ)+1)^(C+31+(d+1)) := by
  have hr₁ : (2:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast (show 2 ≤ r+1 by omega)
  have hr₂ : (1:ℝ) ≤ (r:ℝ)+1 := by linarith
  have hx' : (x:ℝ)+1 ≤ (r:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hx
  have hc : (C:ℝ)+31 ≤ ((r:ℝ)+1)^(C+31) := by
    refine le_trans (b := (2:ℝ)^(C+31)) ?_ (pow_le_pow_left₀ (by norm_num) hr₁ _)
    exact_mod_cast (Nat.lt_two_pow_self (n := C+31)).le
  have hx₁ : (x:ℝ)+1 ≤ ((r:ℝ)+1)^(d+1) := by
    apply hx'.trans
    simpa only [pow_one] using pow_le_pow_right₀ hr₂ (show 1 ≤ d+1 by omega)
  have hx₂ : ((x:ℝ)+1)^d ≤ ((r:ℝ)+1)^(d+1) :=
    (pow_le_pow_left₀ (by positivity) hx' d).trans (pow_le_pow_right₀ hr₂ (Nat.le_succ d))
  rw [pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  linarith [mul_le_mul_of_nonneg_left hx₂ (Nat.cast_nonneg (α := ℝ) C)]

private theorem binaryProgram (h : Programs e) (M : Machine) (pad : ℕ → ℕ) (j : Word → ℕ)
    (hj : UnaryFn j) (hs : UnaryFn (fun w => 128 ^ j w))
    (hM : ∀ n, Runs M (natBits n) (List.replicate (pad n) true) (30*((pad n:ℝ)+1)))
    (hb : ∀ n, pad n ≤ towerLength (j (List.replicate (pad n) true))) :
    ∃ (N : Machine) (d : ℕ), ∀ n : ℕ, ∃ p : CodePair,
      p.r = towerLength (j (List.replicate (pad n) true)) ∧
      Computed (j (List.replicate (pad n) true)) p ∧
      Runs N (natBits n) (codeBits e p) (((p.r:ℝ)+1)^d) := by
  obtain ⟨F,hF,hout⟩ := h hj hs
  obtain ⟨N,C,d,hN⟩ := runs_of_fp hF
  refine ⟨compose M N,C+31+(d+1),fun n => ?_⟩
  obtain ⟨p,hp,hu,hv⟩ := hout (List.replicate (pad n) true)
  refine ⟨p,hp,hu,?_⟩
  have hr := (hM n).comp (hN _)
  rw [hv] at hr
  simp only [List.length_replicate] at hr
  exact hr.mono (budget C d _ _ (by rw [hp]; unfold towerLength; exact Nat.succ_le_of_lt (by positivity))
    (by rw [hp]; exact hb n))

private theorem decodeBound (n : ℕ) :
    Runs decodeUnary (natBits n) (List.replicate n true) (10*((n:ℝ)+1)) := by
  apply (decodeUnary_bits n).mono
  have hw : (natBits n).length ≤ n := by
    rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_two_pow_self
  have hw' : ((natBits n).length:ℝ) ≤ n := by exact_mod_cast hw
  linarith [Nat.cast_nonneg (α := ℝ) n]

def firstLevel (r : ℕ) := Nat.clog 128 ((r+16255)/16256)

theorem firstLevelBounds (r : ℕ) :
    r ≤ towerLength (firstLevel r) ∧ (1 ≤ r → towerLength (firstLevel r) ≤ 16256*r) := by
  unfold firstLevel towerLength
  constructor
  · have hb := Nat.le_pow_clog (show 1 < 128 by decide) ((r+16255)/16256)
    omega
  · intro hr
    apply Nat.mul_le_mul_left
    cases h : Nat.clog 128 ((r+16255)/16256) with
    | zero => simpa using hr
    | succ k =>
      have hk := Nat.pow_lt_of_lt_clog (show k < Nat.clog 128 ((r+16255)/16256) by omega)
      rw [pow_succ]
      omega

theorem levelProgram (h : Programs e) :
    ∃ (M : Machine) (d : ℕ), ∀ j : ℕ, ∃ p : CodePair,
      p.r = towerLength j ∧ Computed j p ∧
      Runs M (natBits j) (codeBits e p) (((p.r:ℝ)+1)^d) := by
  let j (w : Word) := Nat.clog 2 w.length
  have hL : UnaryFn (fun w : Word => w.length) := UnaryFn.length id_mem_FP
  have hj : UnaryFn j := (UnaryFn.const 2).clog hL
  have hs : UnaryFn (fun w => 128 ^ j w) := by
    apply (((UnaryFn.const 2).pow_clog hL).pow_const 7).of_eq
    intro w
    unfold j
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  have he (n : ℕ) : j (List.replicate (2^n) true) = n := by
    unfold j
    rw [List.length_replicate, Nat.clog_pow 2 n (by decide)]
  have hM (n : ℕ) : Runs (compose decodeUnary exponentialPad) (natBits n)
      (List.replicate (2^n) true) (30*((2^n:ℕ):ℝ)+30) := by
    have hu := (decodeBound n).comp (exponentialPad_runs _)
    simp only [List.length_replicate] at hu
    apply hu.mono
    have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb (n : ℕ) : 2^n ≤ towerLength (j (List.replicate (2^n) true)) := by
    rw [he, towerLength]
    exact (Nat.pow_le_pow_left (show 2 ≤ 128 by decide) n).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  simpa only [he] using binaryProgram h (compose decodeUnary exponentialPad) (fun n => 2^n)
    j hj hs (fun n => by rw [mul_add,mul_one]; exact hM n) hb

theorem lengthProgram (h : Programs e) :
    ∃ (M : Machine) (d : ℕ), ∀ r : ℕ, ∃ p : CodePair,
      p.r = towerLength (firstLevel r) ∧ Computed (firstLevel r) p ∧
      Runs M (natBits r) (codeBits e p) (((p.r:ℝ)+1)^d) := by
  have hL : UnaryFn (fun w : Word => w.length) := UnaryFn.length id_mem_FP
  have hu := (hL.add (UnaryFn.const 16255)).div (UnaryFn.const 16256)
  have hj : UnaryFn (fun w : Word => firstLevel w.length) := (UnaryFn.const 128).clog hu
  have hs : UnaryFn (fun w : Word => 128 ^ firstLevel w.length) :=
    (UnaryFn.const 128).pow_clog hu
  simpa only [List.length_replicate] using binaryProgram h decodeUnary (fun n => n)
    (fun w => firstLevel w.length) hj hs
    (fun n => (decodeBound n).mono (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (fun n => by rw [List.length_replicate]; exact (firstLevelBounds n).1)

end SantaClaus.Tower
