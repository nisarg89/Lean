import Algorithms.SC.FiniteFieldElimination

/-! Framed truncated power series over the coding alphabet. The iteration
combinator retains the original input and one bounded coefficient table. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

abbrev Series := PowerSeries CodeField

def jetBits (e : FFE.Alphabet) (L : ℕ) (p : Series) : Word :=
  tab fun i : Fin L => natBits (e (PowerSeries.coeff i.val p)).val

def JetFP (e : FFE.Alphabet) (L : Word → ℕ) (p : Word → Series) : Prop :=
  (fun w => jetBits e (L w) (p w)) ∈ FP

def JetEq (L : ℕ) (p q : Series) : Prop :=
  ∀ i < L, PowerSeries.coeff i p = PowerSeries.coeff i q

def readJet (e : FFE.Alphabet) (w : Word) : Series :=
  PowerSeries.mk fun i => FFE.decode e (fieldAt w i)

def invStep (p x : Series) : Series :=
  let c := PowerSeries.constantCoeff p
  PowerSeries.C c⁻¹ * (1 - (p - PowerSeries.C c) * x)

variable {e : FFE.Alphabet} {L : Word → ℕ} {p q : Word → Series}

-- uses:
theorem jetBits_congr {e : FFE.Alphabet} {l : ℕ} {a b : Series} (h : JetEq l a b) :
    jetBits e l a = jetBits e l b := by
  apply congrArg (@tab l)
  funext i
  rw [h _ i.isLt]

-- uses: fieldAt_tab FFE.decode_symbol
theorem readJet_spec (e : FFE.Alphabet) (l : ℕ) (a : Series) :
    JetEq l (readJet e (jetBits e l a)) a := by
  intro i hi
  rw [readJet, PowerSeries.coeff_mk, jetBits, fieldAt_tab _ ⟨i,hi⟩]
  exact FFE.decode_symbol e _

-- uses: FFE.tab_length FFE.symbol_length
theorem jetBits_length (e : FFE.Alphabet) (l : ℕ) (a : Series) :
    (jetBits e l a).length ≤ l*29 := by
  exact FFE.tab_length (C := 14) fun _ => FFE.symbol_length e _

-- uses:
theorem FFE.ScalarFP.const (e : FFE.Alphabet) (c : CodeField) :
    FFE.ScalarFP e (fun _ => c) := by
  exact UnaryFn.const (e c).val

-- uses: FFE.ScalarFP.ite FFE.ScalarFP.const
theorem FFE.ScalarFP.repeated (e : FFE.Alphabet) {n : Word → ℕ}
    (hn : UnaryFn n) (c : CodeField) : FFE.ScalarFP e (fun z => n z • c) := by
  have odd := FPPred.eq (hn.mod (UnaryFn.const 2)) (UnaryFn.const 1)
  have h := FFE.ScalarFP.ite odd (FFE.ScalarFP.const e c) (FFE.ScalarFP.const e 0)
  unfold FFE.ScalarFP at h ⊢
  apply h.of_eq
  intro w
  have hd := congrArg (fun k : ℕ => (k : CodeField)) (Nat.mod_add_div (n w) 2)
  rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero CodeField 2, zero_mul, add_zero] at hd
  dsimp only
  rw [nsmul_eq_mul, ← hd]
  have hlt := Nat.mod_lt (n w) (by decide : 0 < 2)
  rcases show n w % 2 = 0 ∨ n w % 2 = 1 by omega with he | he <;> simp [he]

-- uses: FFE.ScalarFP.repeated FFE.ScalarFP.binary FFE.ScalarFP.const
theorem FFE.ScalarFP.sum {n : Word → ℕ} {f : Word → ℕ → CodeField}
    (hn : UnaryFn n) (hf : FFE.ScalarFP e (fun z => f (pairFst z) (pairSnd z).length)) :
    FFE.ScalarFP e (fun z => ∑ i ∈ Finset.range (n z), f z i) := by
  let _ : Fintype CodeField := Fintype.ofEquiv (Fin 16384) e.symm
  let part (w : Word) (c : CodeField) :=
    ∑ i ∈ (Finset.range (n w)).filter (fun i => f w i = c), f w i
  have term (c : CodeField) : ScalarFP e (fun w => part w c) := by
    have eq : FPPred (fun w => f (pairFst w) (pairSnd w).length = c) := by
      unfold ScalarFP at hf
      apply (FPPred.eq hf (UnaryFn.const (e c).val)).of_iff
      intro w
      simp only [← Fin.ext_iff, e.injective.eq_iff]
    have h := repeated e (hn.count eq) c
    unfold ScalarFP at h ⊢
    apply h.of_eq
    intro w
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate, part]
    rw [← Finset.sum_const]
    exact congrArg (fun x => (e x).val) (Finset.sum_congr rfl fun i hi =>
      (Finset.mem_filter.mp hi).2.symm)
  have accum (s : Finset CodeField) : ScalarFP e (fun w => ∑ c ∈ s, part w c) := by
    induction s using Finset.induction_on with
    | empty => simpa using FFE.ScalarFP.const e 0
    | @insert c s hc ih =>
      simp only [Finset.sum_insert hc]
      exact binary (·+·) (term c) ih
  have h := accum Finset.univ
  unfold ScalarFP at h ⊢
  apply h.of_eq
  intro w
  exact congrArg (fun x => (e x).val) (Finset.sum_fiberwise (Finset.range (n w)) (f w) (f w))

-- uses: FFE.fields_fp FFE.fields_tab FFE.ScalarFP.bits
theorem JetFP.of_coeff (hl : UnaryFn L) {f : Word → ℕ → CodeField}
    (hf : FFE.ScalarFP e (fun z => f (pairFst z) (pairSnd z).length))
    (h : ∀ w i, i < L w → f w i = PowerSeries.coeff i (p w)) : JetFP e L p := by
  apply mem_FP_of_eq (FFE.fields_fp (f := fun w i => FFE.symbol e (f w i)) hl hf.bits)
  intro w
  rw [FFE.fields_tab]
  apply congrArg (@tab (L w))
  funext i
  rw [h _ _ i.isLt]
  rfl

-- uses:
theorem JetFP.comp (hp : JetFP e L p) {f : Word → Word} (hf : f ∈ FP) :
    JetFP e (fun z => L (f z)) (fun z => p (f z)) := by
  exact mem_FP_comp hf hp

-- uses: FFE.decode_fp fieldAt_fp
theorem readJet_fp (e : FFE.Alphabet) {w : Word → Word} {i : Word → ℕ}
    (hw : w ∈ FP) (hi : UnaryFn i) :
    FFE.ScalarFP e (fun z => PowerSeries.coeff (i z) (readJet e (w z))) := by
  simp only [readJet, PowerSeries.coeff_mk]
  exact FFE.decode_fp e (fieldAt_fp hw hi)

-- uses: JetFP.of_coeff readJet_fp
theorem JetFP.read (e : FFE.Alphabet) (hl : UnaryFn L) {f : Word → Word} (hf : f ∈ FP) :
    JetFP e L (fun z => readJet e (f z)) := by
  exact of_coeff hl (f := fun w i => PowerSeries.coeff i (readJet e (f w)))
    (readJet_fp e (mem_FP_comp Cobham.fstBlock_mem_FP hf) UnaryFn.index) (fun _ _ _ => rfl)

-- uses: JetFP.of_coeff FFE.ScalarFP.ite FFE.ScalarFP.const
theorem JetFP.C (hl : UnaryFn L) {a : Word → CodeField} (ha : FFE.ScalarFP e a) :
    JetFP e L (fun z => PowerSeries.C (a z)) := by
  unfold FFE.ScalarFP at ha
  have hv : FFE.ScalarFP e (fun w => a (pairFst w)) := ha.lift
  apply of_coeff hl (f := fun w i => if i = 0 then a w else 0)
    (FFE.ScalarFP.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hv (FFE.ScalarFP.const e 0))
  intro w i _
  rw [PowerSeries.coeff_C]

-- uses: JetFP.of_coeff FFE.ScalarFP.ite FFE.ScalarFP.const
theorem JetFP.X (e : FFE.Alphabet) (hl : UnaryFn L) :
    JetFP e L (fun _ => PowerSeries.X) := by
  apply of_coeff hl (f := fun _ i => if i = 1 then 1 else 0)
    (FFE.ScalarFP.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1))
      (FFE.ScalarFP.const e 1) (FFE.ScalarFP.const e 0))
  intro w i _
  rw [PowerSeries.coeff_X]

-- uses: JetFP.of_coeff FFE.ScalarFP.binary readJet_fp readJet_spec
theorem JetFP.add (hl : UnaryFn L) (hp : JetFP e L p) (hq : JetFP e L q) :
    JetFP e L (fun w => p w + q w) := by
  let a (w : Word) := readJet e (jetBits e (L w) (p w))
  let b (w : Word) := readJet e (jetBits e (L w) (q w))
  apply of_coeff hl (f := fun w i => PowerSeries.coeff i (a w) + PowerSeries.coeff i (b w))
    (FFE.ScalarFP.binary (·+·)
      (readJet_fp e (mem_FP_comp Cobham.fstBlock_mem_FP hp) UnaryFn.index)
      (readJet_fp e (mem_FP_comp Cobham.fstBlock_mem_FP hq) UnaryFn.index))
  intro w i hi
  dsimp only [a, b]
  rw [map_add, readJet_spec e _ _ i hi, readJet_spec e _ _ i hi]

-- uses: JetFP.of_coeff FFE.ScalarFP.binary readJet_fp readJet_spec
theorem JetFP.neg (hl : UnaryFn L) (hp : JetFP e L p) :
    JetFP e L (fun w => -p w) := by
  let a (w : Word) := readJet e (jetBits e (L w) (p w))
  have h := readJet_fp e (mem_FP_comp Cobham.fstBlock_mem_FP hp) UnaryFn.index
  apply of_coeff hl (f := fun w i => -PowerSeries.coeff i (a w))
    (FFE.ScalarFP.binary (fun x _ => -x) h h)
  intro w i hi
  dsimp only [a]
  rw [map_neg, readJet_spec e _ _ i hi]

-- uses: JetFP.of_coeff FFE.ScalarFP.binary FFE.ScalarFP.sum readJet_fp readJet_spec
theorem JetFP.mul (hl : UnaryFn L) (hp : JetFP e L p) (hq : JetFP e L q) :
    JetFP e L (fun w => p w * q w) := by
  let a (w : Word) := readJet e (jetBits e (L w) (p w))
  let b (w : Word) := readJet e (jetBits e (L w) (q w))
  let term (w : Word) (i j : ℕ) :=
    PowerSeries.coeff j (a w) * PowerSeries.coeff (i-j) (b w)
  have base := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have left := readJet_fp e (mem_FP_comp base hp) UnaryFn.index
  have right := readJet_fp e (mem_FP_comp base hq) (UnaryFn.index.lift.sub UnaryFn.index)
  have hs := FFE.ScalarFP.sum (f := fun z => term (pairFst z) (pairSnd z).length)
    (UnaryFn.index.add (UnaryFn.const 1)) (FFE.ScalarFP.binary (·*·) left right)
  apply of_coeff hl (f := fun w i => ∑ j ∈ Finset.range (i+1), term w i j) hs
  intro w i hi
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [term, a, b, readJet_spec e (L w) (p w) j (by omega),
    readJet_spec e (L w) (q w) (i-j) (by omega)]

-- uses:
theorem JetEq.mul {a b x y : Series} {l : ℕ}
    (h : JetEq l a b) (k : JetEq l x y) : JetEq l (a*x) (b*y) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [h j (by omega), k (i-j) (by omega)]

-- uses: JetEq.mul
theorem JetEq.pow {l : ℕ} {a b : Series} (h : JetEq l a b) (n : ℕ) :
    JetEq l (a^n) (b^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun _ _ => rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

-- uses:
theorem JetEq.add {a b x y : Series} {l : ℕ}
    (h : JetEq l a b) (k : JetEq l x y) : JetEq l (a+x) (b+y) := by
  intro i hi
  rw [map_add, map_add, h i hi, k i hi]

-- uses:
theorem JetEq.sub {a b x y : Series} {l : ℕ}
    (h : JetEq l a b) (k : JetEq l x y) : JetEq l (a-x) (b-y) := by
  intro i hi
  rw [map_sub, map_sub, h i hi, k i hi]

-- uses: JetFP.add JetFP.neg
theorem JetFP.sub (hl : UnaryFn L) (hp : JetFP e L p) (hq : JetFP e L q) :
    JetFP e L (fun w => p w - q w) := by
  simpa only [sub_eq_add_neg] using JetFP.add hl hp (JetFP.neg hl hq)

-- uses: JetFP.C FFE.ScalarFP.const
theorem JetFP.zero (e : FFE.Alphabet) (hl : UnaryFn L) : JetFP e L (fun _ => 0) := by
  simpa only [map_zero] using JetFP.C hl (FFE.ScalarFP.const e 0)

-- uses: JetFP.C FFE.ScalarFP.const
theorem JetFP.one (e : FFE.Alphabet) (hl : UnaryFn L) : JetFP e L (fun _ => 1) := by
  simpa only [map_one] using JetFP.C hl (FFE.ScalarFP.const e 1)

-- uses: jetBits_congr readJet_spec jetBits_length
theorem JetFP.iterate (hl : UnaryFn L) (hp : JetFP e L p) {t : Word → ℕ} (ht : UnaryFn t)
    (F : Word → Series → Series)
    (hf : JetFP e (fun z => L (pairFst z)) (fun z => F (pairFst z) (readJet e (pairSnd z))))
    (hc : ∀ z a b, JetEq (L z) a b → JetEq (L z) (F z a) (F z b)) :
    JetFP e L (fun z => (F z)^[t z] (p z)) := by
  let enc (w : Word) (x : Series) := pair w (jetBits e (L w) x)
  let step (z : Word) := enc (pairFst z) (F (pairFst z) (readJet e (pairSnd z)))
  let start (w : Word) := enc w (p w)
  have hs : step ∈ FP := mem_FP_pair Cobham.fstBlock_mem_FP hf
  have hb : start ∈ FP := mem_FP_pair id_mem_FP hp
  have sim (w : Word) (k : ℕ) : step^[k] (start w) = enc w ((F w)^[k] (p w)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp only [step, enc, pairFst_pair, pairSnd_pair]
      exact congrArg (pair w) (jetBits_congr (hc _ _ _ (readJet_spec e _ _)))
  have width := (((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 2)).add
    (hl.mul (UnaryFn.const 29))
  have short (z : Word) (i : ℕ) (_ : i ≤ (List.replicate (t z) true).length) :
      (step^[i] (start z)).length ≤ (List.replicate (2*z.length+2+L z*29) true).length := by
    rw [sim]
    unfold enc
    rw [pair_length, List.length_replicate]
    exact Nat.add_le_add_left (jetBits_length _ _ _) _
  have it := iterate_mem_FP hs hb ht.mem_FP width.mem_FP short
  apply mem_FP_of_eq (mem_FP_comp it Cobham.sndBlock_mem_FP)
  intro w
  simp only [Function.comp_apply, List.length_replicate, sim, enc, pairSnd_pair]

-- uses: JetFP.iterate JetFP.mul JetFP.one JetFP.comp JetFP.read JetEq.mul
theorem JetFP.pow (hl : UnaryFn L) (hp : JetFP e L p) {a : Word → ℕ} (ha : UnaryFn a) :
    JetFP e L (fun w => p w ^ a w) := by
  let F (w : Word) (x : Series) := x * p w
  have step : JetFP e (fun z => L (pairFst z))
      (fun z => F (pairFst z) (readJet e (pairSnd z))) :=
    JetFP.mul hl.lift (JetFP.read e hl.lift Cobham.sndBlock_mem_FP)
      (hp.comp Cobham.fstBlock_mem_FP)
  have same (w : Word) (x y : Series) (h : JetEq (L w) x y) :
      JetEq (L w) (F w x) (F w y) :=
    h.mul (show JetEq (L w) (p w) (p w) from fun _ _ => rfl)
  have hit (w : Word) (k : ℕ) : (F w)^[k] 1 = p w ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]
  apply mem_FP_of_eq (JetFP.iterate hl (JetFP.one e hl) ha F step same)
  intro w
  exact congrArg (jetBits e (L w)) (hit w _)

-- uses:
theorem invStep_eq (a : Series) : invStep a a⁻¹ = a⁻¹ := by
  by_cases h : PowerSeries.constantCoeff a = 0
  · simp [invStep, h, PowerSeries.inv_eq_zero.mpr h]
  unfold invStep
  dsimp only
  rw [sub_mul, PowerSeries.mul_inv_cancel a h, sub_sub_cancel, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ h, map_one, one_mul]

-- uses:
theorem invStep_gain (a : Series) {x y : Series} {l : ℕ} (h : JetEq l x y) :
    JetEq (l+1) (invStep a x) (invStep a y) := by
  intro i hi
  let c := PowerSeries.constantCoeff a
  let b := a - PowerSeries.C c
  have hz : PowerSeries.coeff 0 b = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, b, c]
  have hprod : PowerSeries.coeff i (b*x) = PowerSeries.coeff i (b*y) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro j hmem
    have hji := Finset.mem_range.mp hmem
    by_cases hj : j = 0
    · simp only [hj, hz, zero_mul]
    simp only [h (i-j) (by omega)]
  change PowerSeries.coeff i (PowerSeries.C c⁻¹ * (1-b*x)) =
    PowerSeries.coeff i (PowerSeries.C c⁻¹ * (1-b*y))
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub, map_sub, hprod]

-- uses: invStep_eq invStep_gain
theorem invIter_eq (a : Series) (l : ℕ) : JetEq l ((invStep a)^[l] 0) a⁻¹ := by
  induction l with
  | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ l ih =>
    have h := invStep_gain a ih
    rw [invStep_eq] at h
    rw [Function.iterate_succ_apply']
    exact h

-- uses: JetFP.of_coeff readJet_fp readJet_spec FFE.ScalarFP.binary FFE.ScalarFP.const
theorem JetFP.constMap (hl : UnaryFn L) (hp : JetFP e L p) (f : CodeField → CodeField) :
    JetFP e L (fun w => PowerSeries.C (f (PowerSeries.constantCoeff (p w)))) := by
  let value (w : Word) := PowerSeries.coeff 0 (readJet e (jetBits e (L w) (p w)))
  have h := readJet_fp e (mem_FP_comp Cobham.fstBlock_mem_FP hp) (UnaryFn.const 0)
  apply of_coeff hl (f := fun w i => if i = 0 then f (value w) else 0)
    (FFE.ScalarFP.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0))
      (FFE.ScalarFP.binary (fun x _ => f x) h h) (FFE.ScalarFP.const e 0))
  intro w i hi
  rw [PowerSeries.coeff_C]
  have he : value w = PowerSeries.constantCoeff (p w) := by
    unfold value
    rw [readJet_spec e _ _ 0 (by omega), PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [he]

-- uses: JetFP.sub JetFP.mul JetFP.one JetFP.constMap
theorem JetFP.invStepFP (hl : UnaryFn L) (hp : JetFP e L p) (hq : JetFP e L q) :
    JetFP e L (fun w => invStep (p w) (q w)) := by
  have hi := JetFP.constMap hl hp (fun c => c⁻¹)
  have hc := JetFP.constMap hl hp id
  exact JetFP.mul hl hi (JetFP.sub hl (JetFP.one e hl) (JetFP.mul hl (JetFP.sub hl hp hc) hq))

-- uses: JetFP.iterate JetFP.comp JetFP.read JetFP.zero JetFP.invStepFP invStep_gain invIter_eq
-- uses: jetBits_congr
theorem JetFP.inv (hl : UnaryFn L) (hp : JetFP e L p) :
    JetFP e L (fun w => (p w)⁻¹) := by
  have step := JetFP.invStepFP hl.lift (hp.comp Cobham.fstBlock_mem_FP)
    (JetFP.read e hl.lift Cobham.sndBlock_mem_FP)
  have h := JetFP.iterate hl (JetFP.zero e hl) hl (fun w => invStep (p w)) step
    (fun w a b hab i hi => invStep_gain (p w) hab i (Nat.lt_succ_of_lt hi))
  apply mem_FP_of_eq h
  intro w
  exact jetBits_congr (invIter_eq (p w) (L w))

-- uses: invIter_eq JetEq.mul JetEq.sub
theorem JetEq.inv {l : ℕ} {a b : Series} (h : JetEq l a b) : JetEq l a⁻¹ b⁻¹ := by
  intro i hi
  have hc : PowerSeries.constantCoeff a = PowerSeries.constantCoeff b := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h 0 (by omega)
  have same (x : Series) : JetEq l x x := fun _ _ => rfl
  have eq (k : ℕ) : JetEq l ((invStep a)^[k] 0) ((invStep b)^[k] 0) := by
    induction k with
    | zero => exact same 0
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [invStep, hc]
      exact (same (PowerSeries.C (PowerSeries.constantCoeff b)⁻¹)).mul ((same 1).sub
        ((h.sub (same (PowerSeries.C (PowerSeries.constantCoeff b)))).mul ih))
  exact ((invIter_eq a l i hi).symm.trans (eq l i hi)).trans (invIter_eq b l i hi)

-- uses: JetEq.pow JetEq.sub
theorem JetEq.rootSteps {l : ℕ} {a b x y : Series} (h : JetEq l a b) (hs : JetEq l x y)
    (N k : ℕ) :
    JetEq l ((fun u => a - u^N)^[k] x) ((fun u => b - u^N)^[k] y) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.sub (ih.pow N)

-- uses: JetFP.iterate JetFP.comp JetFP.read JetFP.pow JetFP.sub JetEq.pow JetEq.sub
theorem JetFP.rootSteps (hl : UnaryFn L) (hp : JetFP e L p) (hq : JetFP e L q)
    (N : ℕ) {t : Word → ℕ} (ht : UnaryFn t) :
    JetFP e L (fun w => (fun u => p w - u^N)^[t w] (q w)) := by
  have step := JetFP.sub hl.lift (hp.comp Cobham.fstBlock_mem_FP)
    (JetFP.pow hl.lift (JetFP.read e hl.lift Cobham.sndBlock_mem_FP) (UnaryFn.const N))
  apply JetFP.iterate hl hq ht (fun w u => p w - u^N) step
  intro w a b h
  exact (show JetEq (L w) (p w) (p w) from fun _ _ => rfl).sub (h.pow N)

end SantaClaus
