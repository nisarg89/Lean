import SantaClaus.Hardness.PowerControl
import Algorithms.SC.Poly
import SantaClaus.Hardness.ScanControl

/-! Rounding a numerical parameter while retaining the original input.
The complementary power uses an integer quotient of the unary input. -/
noncomputable section
namespace SantaClaus.RoundedPower
open PowerControl Complexity

def Rounded (e : ℝ) (n m : ℕ) := (n : ℝ)^e ≤ m ∧ (m : ℝ) ≤ 2*(n : ℝ)^e

variable {X : Type} {e ε : ℝ} {raw : X → Word} {n : X → ℕ} {a k m : ℕ}


-- uses: Poly.bind Poly.pull poly_of_fp bits_mem_FP
theorem applyPower {f : Word → ℕ} (hf : UnaryFn f) (he : ∀ x, f (raw x) = n x)
    (hn : ∀ x, 1 ≤ n x) (hr : PowerRounding e) :
    Poly raw (fun x w => ∃ m, w = natBits m ∧ Rounded e (n x) m) := by
  have first : Poly raw (fun x y => y = natBits (n x)) :=
    poly_of_fp (bits_mem_FP hf) (fun x => congrArg natBits (he x))
  apply first.bind
  obtain ⟨M,C,d,hM⟩ := hr
  refine ⟨M,C,d,?_⟩
  rintro ⟨⟨x,y⟩,hy⟩
  change y = natBits (n x) at hy
  subst y
  exact hM ⟨n x,hn x⟩

-- uses: applyPower Poly.retain Poly.map
theorem retain {f : Word → ℕ} (hf : UnaryFn f) (he : ∀ x, f (raw x) = n x)
    (hn : ∀ x, 1 ≤ n x) (hr : PowerRounding e) :
    Poly raw (fun x w => ∃ m, w = frame (raw x) ++ natBits m ∧ Rounded e (n x) m) := by
  apply (applyPower hf he hn hr).retain.map
  rintro x y ⟨_,rfl,m,rfl,hr⟩
  exact ⟨m,rfl,hr⟩

-- uses: PowerControl.split
theorem ratio (hε : 0 < ε) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hr : Rounded (ε / (a + ε)) k m) :
    m ≤ 2*k ∧ rate k a ε ≤ ((2*k/m+1 : ℕ) : ℝ) ∧
      ((2*k/m+1 : ℕ) : ℝ) ≤ 4*rate k a ε := by
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc,hrate,hx,_⟩ := PowerControl.split hK ha hε
  change count k a ε ≤ m ∧ (m:ℝ) ≤ 2*count k a ε at hr
  have hm' : (1:ℝ) ≤ m := hc.trans hr.1
  have hm : 1 ≤ m := by exact_mod_cast hm'
  have hp : 0 < (m:ℝ) := by positivity
  have hsmall := mul_le_mul_of_nonneg_right hr.1 (zero_le_one.trans hrate)
  have hlarge := mul_le_mul_of_nonneg_right hr.2 (zero_le_one.trans hrate)
  have hcap : (m:ℝ) ≤ 2*k := by
    linarith only [hx,hlarge,le_mul_of_one_le_right hp.le hrate]
  refine ⟨by exact_mod_cast hcap,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    have h : (2:ℝ)*k < ((2*k/m+1:ℕ):ℝ)*m := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (2*k/m))
    linarith only [hx,hlarge,h]
  · apply le_of_mul_le_mul_right _ hp
    have h : ((2*k/m+1:ℕ):ℝ)*m ≤ 2*k + (m:ℝ) := by
      exact_mod_cast (show (2*k/m+1)*m ≤ 2*k+m by
        rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
    linarith only [hx,hsmall,h,hcap]

-- uses: ratio applyPower Poly.retain Poly.bind poly_of_fp cappedNat_fp cappedNat_bits frame_split
theorem complement (hε : 0 < ε) (ha : 1 ≤ a) (hr : PowerRounding (ε / (a + ε))) :
    Poly (fun n : ℕ+ => List.replicate n.val true)
      (fun n w => ∃ m : ℕ, w = List.replicate m true ∧
        rate n.val a ε ≤ m ∧ (m : ℝ) ≤ 4 * rate n.val a ε) := by
  let raw := fun n : ℕ+ => List.replicate n.val true
  have hn : ∀ n : ℕ+, (raw n).length = n.val := fun _ => List.length_replicate
  have first := applyPower (raw := raw) (n := fun n => n.val)
    (UnaryFn.length id_mem_FP) hn (fun n => n.property) hr
  apply first.retain.bind
  have hnum := (UnaryFn.const 2).mul (UnaryFn.length frameBody_fp)
  have hden := cappedNat_fp frameRest_fp hnum
  apply poly_of_fp (((hnum.div hden).add (UnaryFn.const 1)).mem_FP)
  intro p
  obtain ⟨_,hz,m,he,h⟩ := p.property
  obtain ⟨hu,hl⟩ := ratio hε ha p.val.1.property h
  refine ⟨_,?_,hl⟩
  rw [hz,he,(frame_split _ _).1,(frame_split _ _).2,hn]
  exact congrArg (fun x => List.replicate (2*p.val.1.val/x+1) true) (cappedNat_bits hu)

end SantaClaus.RoundedPower
