import SantaClaus.Hardness.SATInputCost
import SantaClaus.Hardness.RoundedPower
import SantaClaus.Hardness.RateCompiler

/-! Compute a positive grouping count by rounding the complementary
SAT exponent. No evaluation of the approximation factor is needed. -/
noncomputable section
namespace SantaClaus.SATPowerChoice
open PowerControl RateCompiler RoundedPower SATInputCost Complexity

def groups (n m : ℕ) := min (n/m+1) n

def output (D : ℕ) (w : Word) :=
  let z := frameBody w
  let n := read z
  let m := cappedNat (frameRest w) (2*n)
  let t := groups n m
  pack [pack [natBits 0,frameBody z],natBits t,natBits (height D 3 n 1 t)]

variable {ε : ℝ} {n m D : ℕ} {s : SATInput}


-- uses:
theorem size (s : SATInput) : (Source.sat s).x = (satSize s : ℝ) := by
  have h₂ : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
  simp only [Source.x,Source.k,Source.V,Nat.cast_one,mul_one,h₂]

-- uses: PowerControl.split
theorem bounds (hε : 0 < ε) (hn : 1 ≤ n) (hr : Rounded (3/(3+ε)) n m) :
    m ≤ 2*n ∧ (groups n m:ℝ) ≤ 4*count n 3 ε ∧
      (groups n m = n ∨ count n 3 ε ≤ 2*groups n m) := by
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hc,hR,hx,_⟩ := PowerControl.split hN (by decide : 1 ≤ 3) hε
  have h : rate n 3 ε ≤ m ∧ (m:ℝ) ≤ 2*rate n 3 ε := by
    simpa only [rate,Nat.cast_ofNat,Rounded] using hr
  have hm : 1 ≤ m := by exact_mod_cast hR.trans h.1
  have hp := zero_lt_one.trans_le hR
  have hcap : (m:ℝ) ≤ 2*n := by
    linarith only [hx,h.2,le_mul_of_one_le_left hp.le hc]
  refine ⟨by exact_mod_cast hcap,?_,?_⟩
  · apply (Nat.cast_le.mpr (min_le_left (n/m+1) n)).trans
    have hq : ((n/m:ℕ):ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    have hh : ((n/m:ℕ):ℝ) ≤ count n 3 ε := by
      apply le_of_mul_le_mul_right _ hp
      rw [hx]
      exact (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)).trans hq
    push_cast
    linarith only [hh,hc]
  · unfold groups
    rcases le_total n (n/m+1) with h'|h'
    · exact Or.inl (min_eq_right h')
    · right
      rw [min_eq_left h']
      apply le_of_mul_le_mul_right _ hp
      have hq : (n:ℝ) < ((n/m+1:ℕ):ℝ) * m := by
        exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (n/m))
      linarith only [hx,hq,mul_le_mul_of_nonneg_left h.2
        (Nat.cast_nonneg (α := ℝ) (n/m+1))]

-- uses: size bounds
theorem choice (hε : 0 < ε) (hn : 1 ≤ satSize s) (hr : Rounded (3/(3+ε)) (satSize s) m) :
    m ≤ 2*satSize s ∧ Choice ε (.sat s) (groups (satSize s) m) := by
  obtain ⟨hm,hu,hl⟩ := bounds hε hn hr
  refine ⟨hm,le_min (Nat.succ_pos _) hn,min_le_right _ _,?_,?_⟩
  · rw [size]
    exact hu
  · rw [size]
    exact hl

-- uses: SATInputCost.read_fp RateCompiler.setup_fp cappedNat_fp frame_fp frameBody_fp frameRest_fp
theorem output_fp (D : ℕ) : output D ∈ FP := by
  have n := read_fp.comp frameBody_fp
  have m := cappedNat_fp frameRest_fp ((UnaryFn.const 2).mul n)
  have t := ((n.div m).add (UnaryFn.const 1)).min n
  have hw : (fun w => pack [natBits 0,frameBody (frameBody w)]) ∈ FP :=
    Cobham.appendFn_mem_FP (constFn_mem_FP (frame (natBits 0)))
      (Cobham.appendFn_mem_FP (frame_fp (mem_FP_comp frameBody_fp frameBody_fp))
        (constFn_mem_FP []))
  exact setup_fp D 3 hw n (UnaryFn.const 1) t

-- uses: SATInputCost.read_eq frame_split cappedNat_bits
theorem output_eq (hm : m ≤ 2 * satSize s) :
    output D (frame (padded s) ++ natBits m) = setup D (.sat s) (groups (satSize s) m) := by
  rw [output,(frame_split _ _).1,(frame_split _ _).2,read_eq,cappedNat_bits hm]
  have hw : frameBody (padded s) = satBits s := (frame_split _ _).1
  rw [hw]
  rfl

-- uses: SATInputCost.read_fp SATInputCost.read_eq RoundedPower.retain choice output_fp output_eq Poly.bind poly_of_fp
theorem select {X : Type} {src : X → SATInput} (D : ℕ) (hε : 0 < ε)
    (hr : PowerRounding (3/(3+ε))) (hk : ∀ x, 1 ≤ satSize (src x)) :
    Poly (fun x => padded (src x))
      (fun x w => ∃ t, Choice ε (.sat (src x)) t ∧ w = setup D (.sat (src x)) t) := by
  have h := RoundedPower.retain (raw := fun x => padded (src x))
    (n := fun x => satSize (src x)) read_fp (fun x => read_eq _) hk hr
  apply h.bind
  apply poly_of_fp (output_fp D)
  intro p
  obtain ⟨m,hw,hm⟩ := p.property
  obtain ⟨hb,ht⟩ := choice hε (hk _) hm
  exact ⟨_,ht,by rw [hw,output_eq hb]⟩

end SantaClaus.SATPowerChoice
