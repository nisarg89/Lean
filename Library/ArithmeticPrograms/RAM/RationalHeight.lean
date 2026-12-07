import ArithmeticPrograms.Rational.PositiveRatioBounds
import OAI.Optimization.LinearProgramming.RAM.Basic

/-! Scalar height bounds for the rational RAM. -/

set_option autoImplicit false
open scoped BigOperators
open OAI.Optimization.LinearProgramming

namespace EF1FPO.V5RamSize

/-- A common binary exponent bounding both components of a reduced rational. -/
def Height (L : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2 ^ L ∧ q.den ≤ 2 ^ L

theorem Height.mono {L M : ℕ} {q : ℚ} (h : Height L q) (hLM : L ≤ M) :
    Height M q :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) hLM),
    h.2.trans (Nat.pow_le_pow_right (by decide) hLM)⟩

theorem Height.ratBits {L : ℕ} {q : ℚ} (h : Height L q) :
    RAM.ratBits q ≤ 3 + 2 * L := by
  have log_le (a : ℕ) (ha : a ≤ 2 ^ L) : a.log2 ≤ L := by
    by_cases hz : a = 0
    · simp [hz]
    · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hz).2
        (ha.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L))))
  have hnum := log_le _ h.1
  have hden := log_le _ h.2
  unfold RAM.ratBits
  omega

theorem height_of_ratBits {B : ℕ} {q : ℚ} (h : RAM.ratBits q ≤ B) : Height B q := by
  unfold RAM.ratBits at h
  exact ⟨Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem height_iff_positiveRatio {B : ℕ} {q : ℚ} (hq : 0 < q) :
    Height B q ↔ RationalBounds.PositiveRatio (2 ^ B) (q : ℝ) := by
  constructor
  · exact fun h => RationalBounds.of_rat _ _ hq h.1 h.2
  · intro h
    obtain ⟨r, hr, _, hn, hd⟩ := RationalBounds.to_rat _ _ h
    have e : q = r := by exact_mod_cast hr
    simpa only [e] using (show Height B r from ⟨hn, hd⟩)

theorem height_mkRat {L : ℕ} {a : ℤ} {b : ℕ} (ha : a.natAbs ≤ 2 ^ L) (hb : b ≤ 2 ^ L) :
    Height L (mkRat a b) := by
  by_cases h : b = 0
  · simp [Height, h, Nat.one_le_pow]
  · refine ⟨?_, ?_⟩
    · rw [Rat.num_mkRat, ite_eq_right h]
      exact (Int.natAbs_ediv_le_natAbs _ _).trans ha
    · rw [Rat.den_mkRat, ite_eq_right h]
      exact (Nat.div_le_self _ _).trans hb

theorem Height.add {L M : ℕ} {q r : ℚ} (hq : Height L q) (hr : Height M r) :
    Height (L + M + 1) (q + r) := by
  rw [Rat.add_num_den, ← Int.natCast_mul, Rat.divInt_ofNat]
  apply height_mkRat
  · calc
      _ ≤ q.num.natAbs * r.den + q.den * r.num.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_add_le
          (q.num * (r.den : ℤ)) ((q.den : ℤ) * r.num)
      _ ≤ 2 ^ L * 2 ^ M + 2 ^ L * 2 ^ M :=
        Nat.add_le_add (Nat.mul_le_mul hq.1 hr.2) (Nat.mul_le_mul hq.2 hr.1)
      _ = _ := by rw [pow_succ, pow_add]; omega
  · calc
      _ ≤ 2 ^ L * 2 ^ M := Nat.mul_le_mul hq.2 hr.2
      _ ≤ _ := by rw [pow_succ, pow_add]; omega

theorem Height.neg {L : ℕ} {q : ℚ} (h : Height L q) : Height L (-q) := by
  simpa only [Height, Rat.neg_num, Int.natAbs_neg, Rat.neg_den] using h

theorem Height.sub {L M : ℕ} {q r : ℚ} (hq : Height L q) (hr : Height M r) :
    Height (L + M + 1) (q - r) := by
  simpa only [sub_eq_add_neg] using hq.add hr.neg

theorem Height.mul {L M : ℕ} {q r : ℚ} (hq : Height L q) (hr : Height M r) :
    Height (L + M) (q * r) := by
  refine ⟨?_, ?_⟩
  · rw [Rat.mul_num, pow_add]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans
      (by simpa only [Int.natAbs_mul] using Nat.mul_le_mul hq.1 hr.1)
  · rw [Rat.mul_den, pow_add]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hq.2 hr.2)

theorem Height.inv {L : ℕ} {q : ℚ} (h : Height L q) : Height L q⁻¹ := by
  by_cases hq : q = 0
  · simpa only [hq, inv_zero] using h
  · have hn : q.num ≠ 0 := fun e => hq (Rat.num_eq_zero.mp e)
    refine ⟨?_, (Rat.den_inv_of_ne_zero hq).le.trans h.1⟩
    simpa only [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn,
      Int.natAbs_natCast, one_mul] using h.2

theorem Height.div {L M : ℕ} {q r : ℚ} (hq : Height L q) (hr : Height M r) :
    Height (L + M) (q / r) := by
  simpa only [div_eq_mul_inv] using hq.mul hr.inv

theorem Height.pow {L : ℕ} {q : ℚ} (h : Height L q) (k : ℕ) : Height (L * k) (q ^ k) := by
  unfold Height
  rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow, pow_mul]
  exact ⟨Nat.pow_le_pow_left h.1 _, Nat.pow_le_pow_left h.2 _⟩

theorem Height.pow_le {L k d : ℕ} {q : ℚ} (h : Height L q) (hk : k ≤ d) :
    Height (L * d) (q ^ k) :=
  (h.pow k).mono (Nat.mul_le_mul_left L hk)

theorem height_sum_nonneg {α : Type*} (S : Finset α) (v : α → ℚ) {L : ℕ}
    (h : ∀ i ∈ S, 0 ≤ v i ∧ Height L (v i)) :
    Height (L * (S.card + 1) + S.card) (∑ i ∈ S, v i) := by
  obtain ⟨hn, hd⟩ := RationalBounds.sum_num_den_bound S v L h
  refine ⟨hn.trans ?_, hd.trans ?_⟩
  · rw [pow_add, mul_comm S.card]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  · apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_succ]
    omega

theorem height_prod {α : Type*} (S : Finset α) (v : α → ℚ) {L : ℕ}
    (h : ∀ i ∈ S, Height L (v i)) : Height (L * S.card) (∏ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Height]
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.mul_succ, Nat.add_comm]
    exact (h i (Finset.mem_insert_self i S)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ratBits_le_totalBits {input : List ℚ} {q : ℚ} (hq : q ∈ input) :
    RAM.ratBits q ≤ RAM.totalBits input := by
  induction input with
  | nil => simp at hq
  | cons r xs ih =>
    simp only [RAM.totalBits, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hq with rfl | hq
    · omega
    · exact (ih hq).trans (Nat.le_add_left _ _)

theorem start_scalarBound {B : ℕ} (dims : List ℕ) (input : List ℚ) (h0 : 3 ≤ B)
    (h : ∀ q ∈ input, RAM.ratBits q ≤ B) : RAM.scalarBound B (RAM.start dims input) := by
  intro j
  change RAM.ratBits (input[j]?.getD 0) ≤ B
  cases hj : input[j]? with
  | none => simpa [RAM.ratBits] using h0
  | some q => exact h q (List.mem_of_getElem? hj)

theorem scalarBound_putData {B : ℕ} {s : RAM.State ℚ} {q : ℚ} (j : ℕ)
    (hs : RAM.scalarBound B s) (hq : RAM.ratBits q ≤ B) : RAM.scalarBound B (s.putData j q) := by
  intro k
  by_cases hj : k = j
  · subst k
    simpa [RAM.State.putData] using hq
  · simpa [RAM.State.putData, Function.update_of_ne hj] using hs k

theorem scalarBound_putIndex {B : ℕ} {s : RAM.State ℚ} (j k : ℕ)
    (hs : RAM.scalarBound B s) : RAM.scalarBound B (s.putIndex j k) := hs

/-- Exactly the scalar input list of the headline RAM contract. -/
def rowMajor {n m : ℕ} (a b : Fin n → Fin m → ℕ) : List ℚ :=
  (List.ofFn fun i : Fin n =>
    (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten

theorem rowMajor_length {n m : ℕ} (a b : Fin n → Fin m → ℕ) :
    (rowMajor a b).length = 2 * n * m := by
  simp [rowMajor, Function.comp_def, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem rowMajor_mem {n m : ℕ} (a b : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) :
    (a i g : ℚ) ∈ rowMajor a b ∧ (b i g : ℚ) ∈ rowMajor a b := by
  constructor <;>
    exact List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
      (List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨g, rfl⟩) (by simp))

theorem rowMajor_height {n m : ℕ} (a b : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) :
    Height (RAM.totalBits (rowMajor a b)) ((a i g : ℚ) / (b i g : ℚ)) := by
  obtain ⟨ha, hb⟩ := rowMajor_mem a b i g
  have hnum := (height_of_ratBits (ratBits_le_totalBits ha)).1
  have hden := (height_of_ratBits (ratBits_le_totalBits hb)).1
  have he : ((a i g : ℚ) / (b i g : ℚ)) = mkRat (a i g : ℤ) (b i g) := by
    simp [Rat.mkRat_eq_div]
  rw [he]
  exact height_mkRat (by simpa using hnum) (by simpa using hden)

theorem rowMajor_start {n m : ℕ} (a b : Fin n → Fin m → ℕ) :
    RAM.scalarBound (max 3 (RAM.totalBits (rowMajor a b))) (RAM.start [n, m] (rowMajor a b)) :=
  start_scalarBound _ _ (le_max_left _ _)
    (fun _ hq => (ratBits_le_totalBits hq).trans (le_max_right _ _))

theorem polyBound_eval (C E x : ℕ) :
    RAM.polyBound C E x = (Polynomial.monomial E C).eval (x + 1) := by
  simp [RAM.polyBound]

theorem polyBound_mul (C D E F x : ℕ) :
    RAM.polyBound C E x * RAM.polyBound D F x = RAM.polyBound (C * D) (E + F) x := by
  simp only [RAM.polyBound, pow_add]
  ac_rfl

theorem polyBound_add_le (C D E F x : ℕ) :
    RAM.polyBound C E x + RAM.polyBound D F x ≤ RAM.polyBound (C + D) (max E F) x := by
  simp only [RAM.polyBound, Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

theorem polyBound_mono_input {C E x y : ℕ} (h : x ≤ y) :
    RAM.polyBound C E x ≤ RAM.polyBound C E y :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

end EF1FPO.V5RamSize
