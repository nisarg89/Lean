import Algorithms.SC.Frame

/-! Compute a rounded binary logarithm on a framed positive rational. Shifts and
comparisons use binary words. Only iteration counters are unary. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

def bitsLT (a b : Word) : Prop :=
  ∃ i < b.length, a[i]?.getD false ≠ true ∧ b[i]?.getD false = true ∧
    ∀ j < a.length + b.length, a[i+1+j]?.getD false = b[i+1+j]?.getD false

def countShifts (a b : Word) : ℕ :=
  ((Finset.range a.length).filter fun i => bitsLT (List.replicate i false ++ b) a).card

def ratioLog (w : Word) := countShifts (fieldAt w 1) (fieldAt w 2)

-- uses:
theorem shiftNatBits {n : ℕ} (hn : 0 < n) (r : ℕ) :
    natBits (2^r * n) = List.replicate r false ++ natBits n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, List.replicate_succ]
    unfold natBits at *
    rw [Nat.bit0_bits _ (by positivity), ih]
    rfl

-- uses:
theorem bitsLT_iff (n m : ℕ) : bitsLT (natBits n) (natBits m) ↔ n < m := by
  have hit (x k : ℕ) : (natBits x)[k]?.getD false = x.testBit k := by
    rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
    rfl
  have low (x k : ℕ) (hk : (natBits x).length ≤ k) : x.testBit k = false := by
    rw [← hit, List.getElem?_eq_none hk]
    rfl
  unfold bitsLT
  simp only [hit, Bool.not_eq_true]
  constructor
  · rintro ⟨i, _, hn, hm, h⟩
    apply Nat.lt_of_testBit i hn hm
    intro k hk
    by_cases hk' : k < (natBits n).length + (natBits m).length
    · simpa only [show i+1+(k-(i+1)) = k by omega] using h (k-(i+1)) (by omega)
    rw [low _ _ (by omega), low m _ (by omega)]
  · intro h
    obtain ⟨i, hi, hh⟩ := Nat.exists_most_significant_bit (mt Nat.xor_eq_zero_iff.mp h.ne)
    have same (k : ℕ) (hk : i < k) : n.testBit k = m.testBit k := by
      have eq := hh k hk
      rw [Nat.testBit_xor] at eq
      cases hn : n.testBit k <;> cases hm : m.testBit k <;> simp [hn, hm] at eq ⊢
    rw [Nat.testBit_xor] at hi
    have hh' : n.testBit i = false ∧ m.testBit i = true := by
      cases hn : n.testBit i <;> cases hm : m.testBit i <;> simp [hn, hm] at hi ⊢
      exact absurd (Nat.lt_of_testBit i hm hn fun k hk => (same k hk).symm) (not_lt.mpr h.le)
    have hlen : i < (natBits m).length := by
      by_contra! hn
      exact Bool.false_ne_true ((low _ _ hn).symm.trans hh'.2)
    exact ⟨i, hlen, hh'.1, hh'.2, fun j _ => same _ (by omega)⟩

-- uses:
theorem bitsLT_fp {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    FPPred (fun z => bitsLT (f z) (g z)) := by
  have f₁ := mem_FP_comp Cobham.fstBlock_mem_FP hf
  have g₁ := mem_FP_comp Cobham.fstBlock_mem_FP hg
  have index := ((UnaryFn.index.comp Cobham.fstBlock_mem_FP).add
    (UnaryFn.const 1)).add UnaryFn.index
  have p := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP f₁) index
  have q := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP g₁) index
  have both := (p.and q).or (p.not.and q.not)
  have rest := FPPred.forall_lt ((UnaryFn.length f₁).add (UnaryFn.length g₁)) both
  have first := (FPPred.getBit f₁ UnaryFn.index).not.and
    ((FPPred.getBit g₁ UnaryFn.index).and rest)
  apply (FPPred.exists_lt (UnaryFn.length hg) first).of_iff
  intro z
  have eh (x y : Bool) : ((x = true ∧ y = true) ∨ (¬x = true ∧ ¬y = true)) ↔ x = y := by
    cases x <;> cases y <;> decide
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, eh, bitsLT,
    ne_eq]

-- uses: bitsLT_fp
theorem countShifts_fp {a b : Word → Word} (ha : a ∈ FP) (hb : b ∈ FP) :
    UnaryFn (fun z => countShifts (a z) (b z)) := by
  have sh := Cobham.appendFn_mem_FP (UnaryFn.index.replicate_mem_FP false)
    (mem_FP_comp Cobham.fstBlock_mem_FP hb)
  have cmp := bitsLT_fp sh (mem_FP_comp Cobham.fstBlock_mem_FP ha)
  apply ((UnaryFn.length ha).count cmp).of_eq
  intro z
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, countShifts]

-- uses: bitsLT_iff shiftNatBits fieldAt_pack
theorem ratioLog_spec {q : ℚ} (hq : 0 < (q : ℝ)) :
    ratioLog (ratBits q) = ⌈lg (q : ℝ)⌉₊ := by
  have hden : 0 < q.den := q.den_pos
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq.le)
  have hrat : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, Nat.cast_natAbs, abs_of_nonneg hnum]
  have same (i : ℕ) : 2^i * q.den < q.num.natAbs ↔ i < ⌈lg (q : ℝ)⌉₊ := by
    rw [Nat.lt_ceil]
    change _ ↔ (i : ℝ) < Real.logb 2 (q : ℝ)
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hq, Real.rpow_natCast, hrat, lt_div_iff₀
      (by positivity)]
    exact_mod_cast Iff.rfl
  unfold ratioLog ratBits
  rw [fieldAt_pack _ 1 (by simp), fieldAt_pack _ 2 (by simp)]
  change countShifts (natBits q.num.natAbs) (natBits q.den) = _
  unfold countShifts
  conv_rhs => rw [← Finset.card_range ⌈lg (q : ℝ)⌉₊]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, ← shiftNatBits hden, bitsLT_iff,
    ← same]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  rw [natBits, Nat.size_eq_bits_len]
  by_contra! he
  have : 2^i ≤ 2^i * q.den := by simpa using Nat.mul_le_mul_left (2^i) hden
  exact (not_lt.mpr (this.trans hi.le)) (Nat.size_le.mp he)

-- uses: countShifts_fp fieldAt_fp
theorem ratioLog_fp : UnaryFn ratioLog := by
  exact countShifts_fp (fieldAt_fp id_mem_FP (UnaryFn.const 1))
    (fieldAt_fp id_mem_FP (UnaryFn.const 2))

end SantaClaus
