import OAI.Optimization.LinearProgramming.RAM.Loops
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OAI.Optimization.LinearProgramming.RAM

namespace EF1FPO.V5EllipsoidRAM

abbrev Safe (W : ℕ) (s : Memory ℚ) : Prop := scalarBound W (s.atPC 0)

def dyadicGrid (n k : ℕ) : ℚ := (2 : ℚ) ^ (2 * k + 3 * n + 9)

def pow2 (dst counter limit : ℕ) : Block :=
  .seq (.op (.const dst 1)) (.forRange counter limit (.op (.add dst dst dst)))

def floorStep (a : ℕ) : Block :=
  .seq (.op (.add (a+5) (a+3) (a+4)))
    (.seq (.branch (.scalarLT a (a+5)) .skip (.op (.copy (a+3) (a+5))))
      (.op (.div (a+4) (a+4) (a+2))))

def binaryFloor (a counter limit : ℕ) : Block :=
  .seq (Block.straight [.const (a+2) 2, .const (a+3) 0, .sub (a+3) (a+3) (a+1),
    .copy (a+4) (a+1)]) (.forRange counter limit (floorStep a))

def roundDown (a counter limit : ℕ) : Block :=
  .seq (.op (.mul a a (a+6)))
    (.seq (binaryFloor a counter limit) (.op (.div (a+3) (a+3) (a+6))))


open Block.Eval

private theorem safe_put {W a : ℕ} {s : Memory ℚ} {x : ℚ}
    (hs : Safe W s) (hx : ratBits x ≤ W) : Safe W (s.putData a x) := by
  intro i
  change ratBits ((s.putData a x).data i) ≤ W
  by_cases h : i = a
  · simpa [h] using hx
  · rw [Memory.putData_ne _ h]
    exact hs i

private theorem width_of_height {x : ℚ} {b d : ℕ}
    (hn : x.num.natAbs ≤ 2^b) (hd : x.den ≤ 2^d) : ratBits x ≤ 3+b+d := by
  have log_bound {n k : ℕ} (h : n ≤ 2^k) : n.log2 ≤ k := by
    have h' : n.log2 ≤ (2^k).log2 := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h
    simpa only [Nat.log2_two_pow] using h'
  unfold ratBits
  have := log_bound hn
  have := log_bound hd
  omega

private theorem width_int {z : ℤ} {b : ℕ} (h : |(z : ℚ)| ≤ (2 : ℚ)^b) :
    ratBits (z : ℚ) ≤ 3+b := by
  have hz : (z.natAbs : ℚ) ≤ (2 : ℚ)^b := by rw [Nat.cast_natAbs, Int.cast_abs]; exact h
  simpa using (width_of_height (x := (z : ℚ)) (b := b) (d := 0)
    (by simpa using (show z.natAbs ≤ 2^b by exact_mod_cast hz)) (by simp))

private theorem width_pow (b : ℕ) : ratBits ((2 : ℚ)^b) ≤ 3+b := by
  simpa using (width_int (z := (2 : ℤ)^b) (b := b) (by simpa only [Int.cast_pow, Int.cast_ofNat] using (abs_of_nonneg (by positivity : (0 : ℚ) ≤ (2 : ℚ)^b)).le))

theorem pow2_correct (dst counter limit e W : ℕ) (m : Memory ℚ)
    (hm : Safe W m) (hne : counter ≠ limit) (hl : m.index limit = e) (hw : 3+e ≤ W) :
    ∃ t, Block.Eval (Safe W) (pow2 dst counter limit) m (4*e+3) t ∧
      t.data dst = (2 : ℚ)^e ∧
      (∀ i, i ≠ dst → t.data i = m.data i) ∧
      (∀ i, i ≠ counter → t.index i = m.index i) := by
  let s := m.putData dst 1
  have hs : Safe W s := safe_put hm (by simpa using (width_pow 0).trans (by omega : 3+0 ≤ W))
  let I (j : ℕ) (t : Memory ℚ) := Safe W t ∧ t.index counter = j ∧
    t.data dst = (2 : ℚ)^j ∧ (∀ i, i ≠ dst → t.data i = m.data i) ∧
    (∀ i, i ≠ counter → t.index i = m.index i)
  have hi : I 0 (s.putIndex counter 0) :=
    ⟨hs, by simp, by simp [s], fun i h => by simp [s, h], fun i h => by simp [s, h]⟩
  obtain ⟨t, ht, _, _, hd, hdf, hif⟩ := forRange_invariant_exact counter limit e 1 I s hs hi
    (fun _ _ h => ⟨h.1, h.2.1, (h.2.2.2.2 _ hne.symm).trans hl⟩) (by
      intro j hj u ⟨hu, hidx, hv, hdf, hif⟩
      let z := u.putData dst (u.data dst + u.data dst)
      have hz : u.data dst + u.data dst = (2 : ℚ)^(j+1) := by rw [hv, pow_succ]; ring
      have hsafe : Safe W z := safe_put hu (by rw [hz]; exact (width_pow _).trans (by omega))
      exact ⟨z, op_add u dst dst dst hu hsafe, hsafe, by simp [z, hidx], by simp [z, hz],
        fun i h => by simp [z, h, hdf i h], fun i h => by simp [z, h, hif i h]⟩)
  refine ⟨t, ?_, hd, hdf, hif⟩
  have hcost : 1+(e*(1+3)+2) = 4*e+3 := by omega
  rw [← hcost]
  exact (op_const m dst 1 hm hs).seq ht

private def stride (b j : ℕ) : ℚ := (2 : ℚ)^(b+1-j)/2

private theorem stride_eq {b j : ℕ} (hj : j ≤ b) : stride b j = (2 : ℚ)^(b-j) := by
  rw [stride, show b+1-j = b-j+1 by omega, pow_succ]
  ring

private theorem stride_halves {b j : ℕ} (hj : j < b+1) :
    stride b (j+1) = stride b j / 2 := by
  rw [stride_eq (show j ≤ b by omega), stride, show b+1-(j+1) = b-j by omega]

private theorem stride_width {b j : ℕ} (hj : j ≤ b+1) :
    ratBits (stride b j) ≤ max 4 (3+b) := by
  by_cases h : j ≤ b
  · rw [stride_eq h]; exact (width_pow _).trans (by omega)
  · have h' : j = b+1 := by omega
    subst j
    have he : stride b (b+1) = 1/2 := by simp [stride]
    rw [he]
    let half : ℚ := ⟨1, 2, by decide, by decide⟩
    have hhalf : (1/2 : ℚ) = half := half.num_div_den
    rw [hhalf]
    have h := width_of_height (x := half) (b := 0) (d := 1)
      (show (1 : ℕ) ≤ 2^0 by decide) (show (2 : ℕ) ≤ 2^1 by decide)
    exact h.trans (le_max_left ..)

set_option maxHeartbeats 1000000 in
theorem binaryFloor_correct (a counter limit b W : ℕ) (m : Memory ℚ)
    (hm : Safe W m) (hne : counter ≠ limit) (hl : m.index limit = b+1)
    (hp : m.data (a+1) = (2 : ℚ)^b)
    (hx₀ : -(2 : ℚ)^b ≤ m.data a) (hx₁ : m.data a < (2 : ℚ)^b)
    (hw : max 4 (3+b) ≤ W) :
    ∃ t, Block.Eval (Safe W) (binaryFloor a counter limit) m (7*(b+1)+6) t ∧
      t.data (a+3) = (⌊m.data a⌋ : ℚ) ∧
      (∀ i, i < a+2 ∨ a+5 < i → t.data i = m.data i) ∧
      (∀ i, i ≠ counter → t.index i = m.index i) := by
  let s₁ := m.putData (a+2) 2
  let s₂ := s₁.putData (a+3) 0
  let s₃ := s₂.putData (a+3) (-(2 : ℚ)^b)
  let s₄ := s₃.putData (a+4) ((2 : ℚ)^b)
  have h₁ : Safe W s₁ := safe_put hm ((show ratBits (2 : ℚ) ≤ 4 by decide).trans (by omega))
  have h₂ : Safe W s₂ := safe_put h₁ ((show ratBits (0 : ℚ) ≤ 4 by decide).trans (by omega))
  have hneg : ratBits (-(2 : ℚ)^b) ≤ 3+b := by
    simpa [abs_neg] using (width_int (z := -((2 : ℤ)^b)) (b := b)
      (by simpa only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, abs_neg] using (abs_of_nonneg (by positivity : (0 : ℚ) ≤ (2 : ℚ)^b)).le))
  have h₃ : Safe W s₃ := safe_put h₂ (hneg.trans (by omega))
  have h₄ : Safe W s₄ := safe_put h₃ ((width_pow _).trans (by omega))
  have r₂ := op_const s₁ (a+3) 0 h₁ h₂
  have r₃ : Block.Eval (Safe W) (.op (.sub (a+3) (a+3) (a+1))) s₂ 1 s₃ := by
    have h : s₂.data (a+3) - s₂.data (a+1) = -(2 : ℚ)^b := by
      simp [s₂,s₁,Memory.putData_ne, hp]
    simpa only [h] using op_sub s₂ (a+3) (a+3) (a+1) h₂ (by rw [h]; exact h₃)
  have r₄ : Block.Eval (Safe W) (.op (.copy (a+4) (a+1))) s₃ 1 s₄ := by
    have h : s₃.data (a+1) = (2 : ℚ)^b := by
      simp [s₃,s₂,s₁,Memory.putData_ne, hp]
    simpa only [h] using op_copy s₃ (a+4) (a+1) h₃ (by rw [h]; exact h₄)
  let I (j : ℕ) (s : Memory ℚ) := Safe W s ∧ s.index counter = j ∧
    (∀ i, i ≠ counter → s.index i = m.index i) ∧
    (∀ i, i < a+2 ∨ a+5 < i → s.data i = m.data i) ∧
    s.data (a+2) = 2 ∧ s.data (a+4) = stride b j ∧
    ∃ z : ℤ, s.data (a+3) = (z : ℚ) ∧ -(2 : ℚ)^b ≤ (z : ℚ) ∧
      (z : ℚ) ≤ m.data a ∧ m.data a < (z : ℚ) + 2*stride b j ∧
      (z : ℚ) + 2*stride b j ≤ (2 : ℚ)^b
  have hi : I 0 (s₄.putIndex counter 0) := by
    have hf (i : ℕ) (hi : i < a+2 ∨ a+5 < i) : s₄.data i = m.data i := by
      dsimp only [s₄,s₃,s₂,s₁]
      rw [Memory.putData_ne _ (show i ≠ a+4 by omega),
        Memory.putData_ne _ (show i ≠ a+3 by omega),
        Memory.putData_ne _ (show i ≠ a+3 by omega),
        Memory.putData_ne _ (show i ≠ a+2 by omega)]
    refine ⟨h₄, by simp, fun i h => by simp [s₄,s₃,s₂,s₁,h], hf, ?_, ?_, -((2 : ℤ)^b), ?_, ?_, ?_, ?_, ?_⟩
    · simp [s₄,s₃,s₂,s₁,Memory.putData_ne]
    · simp [s₄, stride_eq (Nat.zero_le b)]
    · simp [s₄,s₃,Memory.putData_ne]
    · simp
    · simpa using hx₀
    · push_cast; rw [stride_eq (Nat.zero_le b), Nat.sub_zero]; linarith
    · push_cast; rw [stride_eq (Nat.zero_le b), Nat.sub_zero]; linarith
  obtain ⟨t, ht, _, _, hif, hdf, _, _, z, hz, _, hzlo, hzhi, _⟩ :=
    forRange_invariant_exact counter limit (b+1) 4 I s₄ h₄ hi
      (fun _ _ h => ⟨h.1, h.2.1, (h.2.2.1 _ hne.symm).trans hl⟩) (by
      intro j hj u ⟨hu, hidx, hif, hdf, htwo, hstride, z, hz, hzmin, hzlo, hzhi, hzmax⟩
      let d := stride b j
      have hd : 0 < stride b j := by dsimp [stride]; positivity
      let v : ℤ := z + (2 : ℤ)^(b-j)
      have hv : (v : ℚ) = (z : ℚ) + d := by
        push_cast [v]; rw [show d = (2 : ℚ)^(b-j) from stride_eq (by omega)]
      have hmid : u.data (a+3) + u.data (a+4) = (v : ℚ) := by rw [hz, hstride, hv]
      let u₁ := u.putData (a+5) (v : ℚ)
      have habs : |(v : ℚ)| ≤ (2 : ℚ)^b := by
        rw [hv, abs_le]
        dsimp only [d]
        constructor <;> linarith
      have hu₁ : Safe W u₁ := safe_put hu ((width_int habs).trans (by omega))
      have r₁ : Block.Eval (Safe W) (.op (.add (a+5) (a+3) (a+4))) u 1 u₁ := by
        simpa only [hmid] using op_add u (a+5) (a+3) (a+4) hu (by rw [hmid]; exact hu₁)
      let w : ℤ := if m.data a < (v : ℚ) then z else v
      let u₂ := if m.data a < (v : ℚ) then u₁ else u₁.putData (a+3) (v : ℚ)
      have hquery : u₁.data a = m.data a := by
        simp [u₁, Memory.putData_ne, hdf a (Or.inl (by omega))]
      have htrial : u₁.data (a+5) = (v : ℚ) := by simp [u₁]
      have hcopy : Safe W (u₁.putData (a+3) (v : ℚ)) :=
        safe_put hu₁ (by rw [← htrial]; exact hu₁ (a+5))
      have rcopy : Block.Eval (Safe W) (.op (.copy (a+3) (a+5))) u₁ 1
          (u₁.putData (a+3) (v : ℚ)) := by
        rw [← htrial]
        exact op_copy u₁ (a+3) (a+5) hu₁ (by rw [htrial]; exact hcopy)
      have hbranch : Block.Eval (Safe W)
          (.branch (.scalarLT a (a+5)) .skip (.op (.copy (a+3) (a+5)))) u₁ 2 u₂ := by
        by_cases h : m.data a < (v : ℚ)
        · simpa only [u₂, ite_eq_left h] using Block.Eval.branchTrue
            (c := .scalarLT a (a+5)) (b := .op (.copy (a+3) (a+5)))
            (by simp [Cond.test, hquery, htrial, h]) (.skip hu₁)
        · have htest : (Cond.scalarLT a (a+5)).test u₁ = false := by
            simp [Cond.test, hquery, htrial, h]
          simpa only [u₂, ite_eq_right h] using Block.Eval.branchFalse (a := .skip) htest rcopy
      have hu₂ := hbranch.safe_end
      have hdat (i : ℕ) (h₃ : i ≠ a+3) (h₅ : i ≠ a+5) : u₂.data i = u.data i := by
        by_cases h : m.data a < (v : ℚ)
        · simp only [u₂, ite_eq_left h, u₁, Memory.putData_ne _ h₅]
        · simp only [u₂, ite_eq_right h, u₁, Memory.putData_ne _ h₃, Memory.putData_ne _ h₅]
      have hidx₂ : u₂.index = u.index := by
        by_cases h : m.data a < (v : ℚ) <;> simp [u₂, u₁, h]
      have hwdat : u₂.data (a+3) = (w : ℚ) := by
        by_cases h : m.data a < (v : ℚ) <;>
          simp [u₂, u₁, w, h, hz, Memory.putData_ne]
      have h₂two : u₂.data (a+2) = 2 := (hdat _ (by omega) (by omega)).trans htwo
      have h₂stride : u₂.data (a+4) = d := (hdat _ (by omega) (by omega)).trans hstride
      let out := u₂.putData (a+4) (stride b (j+1))
      have hout : Safe W out := safe_put hu₂ ((stride_width (by omega : j+1 ≤ b+1)).trans hw)
      have hdiv : u₂.data (a+4) / u₂.data (a+2) = stride b (j+1) := by rw [h₂two,h₂stride,stride_halves hj]
      have rdiv : Block.Eval (Safe W) (.op (.div (a+4) (a+4) (a+2))) u₂ 1 out := by
        have hne₂ : u₂.data (a+2) ≠ 0 := by rw [h₂two]; norm_num
        dsimp only [out]
        rw [← hdiv]
        exact op_div u₂ (a+4) (a+4) (a+2) hne₂ hu₂ (by rw [hdiv]; exact hout)
      refine ⟨out, r₁.seq (hbranch.seq rdiv), hout, by simp [out,hidx₂,hidx],
        fun i h => by simp [out,h, hidx₂,hif i h], ?_, ?_, by simp [out], w, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only [out]
        rw [Memory.putIndex_data, Memory.putData_ne _ (show i ≠ a+4 by omega), hdat i (by omega) (by omega), hdf i hi]
      · simp [out, Memory.putData_ne, h₂two]
      · simp [out, Memory.putData_ne, hwdat]
      all_goals
        try simp only [stride_halves hj]
        by_cases h : m.data a < (v : ℚ)
        · simp only [w, ite_eq_left h]
          rw [hv] at h
          dsimp only [d] at h
          linarith
        · simp only [w, ite_eq_right h, hv, d]
          have hle := le_of_not_gt h
          rw [hv] at hle
          dsimp only [d] at hle
          linarith)
  have rinit : Block.Eval (Safe W)
      (Block.straight [.const (a+2) 2, .const (a+3) 0, .sub (a+3) (a+3) (a+1), .copy (a+4) (a+1)])
      m 4 s₄ := (op_const m (a+2) 2 hm h₁).seq (r₂.seq (r₃.seq (r₄.seq (.skip h₄))))
  refine ⟨t, ?_, ?_, hdf, hif⟩
  · have hcost : 4+((b+1)*(4+3)+2) = 7*(b+1)+6 := by omega
    rw [← hcost]
    exact rinit.seq ht
  · have he : stride b (b+1) = 1/2 := by simp [stride]
    have hfloor := Int.floor_eq_iff.mpr ⟨hzlo, show m.data a < (z : ℚ)+1 by rw [he] at hzhi; linarith⟩
    rw [hz, hfloor]

private theorem width_of_den_bound {x : ℚ} {b d : ℕ}
    (hmag : |x| ≤ (2 : ℚ)^b) (hden : x.den ≤ 2^d) : ratBits x ≤ 3+b+2*d := by
  have hdq : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hnum : (x.num : ℚ) = x * x.den := (div_eq_iff hdq).mp x.num_div_den
  have habs : (x.num.natAbs : ℚ) = |x| * x.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, hnum, abs_mul, abs_of_nonneg (Nat.cast_nonneg x.den : (0 : ℚ) ≤ (x.den : ℚ))]
  have hr : (x.num.natAbs : ℚ) ≤ (2 : ℚ)^(b+d) := by
    rw [habs, pow_add]
    refine mul_le_mul hmag ?_ (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast hden
  have hn : x.num.natAbs ≤ 2^(b+d) := by exact_mod_cast hr
  have hp := width_of_height hn hden
  omega

theorem roundDown_correct (a counter limit b e W : ℕ) (m : Memory ℚ)
    (hm : Safe W m) (hne : counter ≠ limit) (hl : m.index limit = b+1)
    (hp : m.data (a+1) = (2 : ℚ)^b) (hg : m.data (a+6) = (2 : ℚ)^e)
    (hx₀ : -(2 : ℚ)^b ≤ m.data a * m.data (a+6))
    (hx₁ : m.data a * m.data (a+6) < (2 : ℚ)^b)
    (hw : max (4+b+2*e) (3+b+2*((m.data a).den.log2+1)) ≤ W) :
    ∃ t, Block.Eval (Safe W) (roundDown a counter limit) m (7*(b+1)+8) t ∧
      t.data (a+3) = (⌊m.data a * (2 : ℚ)^e⌋ : ℚ) / (2 : ℚ)^e ∧
      (∀ i, i < a ∨ i = a+1 ∨ a+5 < i → t.data i = m.data i) ∧
      (∀ i, i ≠ counter → t.index i = m.index i) := by
  let x := m.data a * m.data (a+6)
  let s := m.putData a x
  have hden : x.den ≤ 2^((m.data a).den.log2+1) := by
    have hgden : (m.data (a+6)).den = 1 := by
      have he : (2 : ℚ)^e = ((2^e : ℕ) : ℚ) := by simp
      rw [hg, he, Rat.den_natCast]
    have hd := Rat.mul_den_dvd (m.data a) (m.data (a+6))
    rw [hgden, mul_one] at hd
    exact (Nat.le_of_dvd (m.data a).den_pos hd).trans Nat.lt_log2_self.le
  have hs : Safe W s := safe_put hm ((width_of_den_bound (abs_le.mpr ⟨hx₀, hx₁.le⟩) hden).trans (by omega))
  have r₁ := op_mul m a a (a+6) hm hs
  obtain ⟨t, r₂, hf, hdf, hif⟩ := binaryFloor_correct a counter limit b W s hs hne hl
    (by simp [s, Memory.putData_ne, hp]) (by simpa [s, x] using hx₀)
    (by simpa [s, x] using hx₁) (by omega)
  have hgrid : t.data (a+6) = (2 : ℚ)^e := by
    rw [hdf _ (Or.inr (by omega))]; simp [s, Memory.putData_ne, hg]
  have hfloor : t.data (a+3) = (⌊x⌋ : ℚ) := by simpa [s] using hf
  have hn : t.data (a+6) ≠ 0 := by rw [hgrid]; positivity
  let y := (⌊x⌋ : ℚ) / (2 : ℚ)^e
  have hy : t.data (a+3) / t.data (a+6) = y := by rw [hfloor, hgrid]
  have hden' : y.den ≤ 2^e := by
    have hy' : y = Rat.divInt ⌊x⌋ ((2 : ℤ)^e) := by simp [y, Rat.divInt_eq_div]
    rw [hy']
    apply Nat.le_of_dvd (by positivity)
    exact_mod_cast Rat.den_dvd ⌊x⌋ ((2 : ℤ)^e)
  have hmag : |y| ≤ (2 : ℚ)^b := by
    have hlo : -(2 : ℚ)^b ≤ (⌊x⌋ : ℚ) := by
      have hi : (-((2 : ℤ)^b) : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; exact hx₀)
      exact_mod_cast hi
    have hhi : (⌊x⌋ : ℚ) ≤ (2 : ℚ)^b := (Int.floor_le _).trans hx₁.le
    have hd : (1 : ℚ) ≤ (2 : ℚ)^e := one_le_pow₀ (by norm_num)
    rw [show y = (⌊x⌋ : ℚ) / (2 : ℚ)^e from rfl, abs_div,
      abs_of_nonneg (by positivity : (0 : ℚ) ≤ (2 : ℚ)^e), div_le_iff₀ (by positivity)]
    exact (abs_le.mpr ⟨hlo, hhi⟩).trans (le_mul_of_one_le_right (by positivity) hd)
  have hsafe : Safe W (t.putData (a+3) y) :=
    safe_put r₂.safe_end ((width_of_den_bound hmag hden').trans (by omega))
  have r₃ := op_div t (a+3) (a+3) (a+6) hn r₂.safe_end (by rw [hy]; exact hsafe)
  let out := t.putData (a+3) y
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · have h := r₁.seq (r₂.seq r₃)
    rw [hy] at h
    have hcost : 1+(7*(b+1)+6+1) = 7*(b+1)+8 := by omega
    rw [← hcost]
    exact h
  · simp [out, y, x, hg]
  · intro i hi
    have hi' : i < a+2 ∨ a+5 < i := by omega
    dsimp only [out]
    rw [Memory.putData_ne _ (show i ≠ a+3 by omega), hdf i hi']
    exact Memory.putData_ne _ (show i ≠ a by omega) _
  · intro i hi
    simpa [out, s] using hif i hi

end EF1FPO.V5EllipsoidRAM
