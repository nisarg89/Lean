import SantaClaus.Appendix.CappedWriter
import ArithmeticPrograms.RAM.RationalHeight
import Algorithms.SC.Frame
import ArithmeticPrograms.WordPrograms.UniformBoundedLoop

/-! The product-denominator grid allows the polynomial-time search to
use rational addition and multiplication, including the midpoint tests. -/
noncomputable section
namespace SantaClaus.Capped

def denominator (I : Inst) : ℕ := ∏ i, ∏ g, (I.v i g).den

def rounds (len : ℕ) : ℕ := (len+1) * ((len+1)*(len+1) + 2)

def gridStep (query : ℚ → Bool) (s : ℚ × ℚ) : ℚ × ℚ :=
  let d := s.2 * (1/2)
  (if query (s.1 + d) then s.1 + d else s.1, d)

def startPoint (I : Inst) : ℚ × ℚ :=
  (0, 2 ^ rounds (bits I) / (denominator I : ℚ))

def probe (I : Inst) (query : ℚ → Bool) (t : ℕ) : ℚ × ℚ :=
  (gridStep query)^[t] (startPoint I)

theorem denominator_pos (I : Inst) : 0 < denominator I :=
  CanonicallyOrderedAdd.prod_pos.mpr fun i _ =>
    CanonicallyOrderedAdd.prod_pos.mpr fun g _ => (I.v i g).den_pos

theorem denominator_multiple (I : Inst) : (values I).den ∣ denominator I := by
  apply Matrix.den_dvd_iff.mpr
  intro i g
  exact (Finset.dvd_prod_of_mem (fun h => (I.v i h).den) (Finset.mem_univ g)).trans
    (Finset.dvd_prod_of_mem (fun j => ∏ h, (I.v j h).den) (Finset.mem_univ i))

theorem entry_bits (I : Inst) (i : Fin I.n) (g : Fin I.m) :
    (I.v i g).num.natAbs.size ≤ bits I ∧ (I.v i g).den.size ≤ bits I := by
  have member (ws : List Word) (w : Word) (hw : w ∈ ws) : w.length ≤ (pack ws).length := by
    induction ws with
    | nil => simp at hw
    | cons a l ih =>
      change w.length ≤ (frame a ++ pack l).length
      rw [List.length_append]
      rcases List.mem_cons.mp hw with rfl | h
      · simp [frame]
        omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  have tab_mem {n : ℕ} (f : Fin n → Word) (j : Fin n) : (f j).length ≤ (tab f).length :=
    member (List.ofFn f) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  let row (j : Fin I.n) := tab fun k => ratBits (I.v j k)
  have h : (ratBits (I.v i g)).length ≤ bits I := by
    apply (tab_mem (fun k => ratBits (I.v i k)) g).trans
    apply (tab_mem row i).trans
    exact member [natBits I.n, natBits I.m, tab row] _ (by simp)
  rw [← Nat.size_eq_bits_len, ← Nat.size_eq_bits_len]
  exact ⟨(member _ _ (by simp [natBits])).trans h, (member _ _ (by simp [natBits])).trans h⟩

theorem dimensions (I : Inst) : I.m ≤ bits I + 1 ∧ I.n ≤ bits I + 1 := by
  have h := support_bound I
  rw [one_mul] at h
  have he : I.m + I.n ≤ bits I + 1 := by
    by_contra! hn
    exact (not_lt_of_ge h) (Nat.pow_lt_pow_left hn (by decide))
  omega

/-- Both active values remain on the common grid. This bound is
independent of the answers, including for infeasible trial points. -/
theorem probe_shape (I : Inst) (q : ℚ → Bool) (t : ℕ) (ht : t ≤ rounds (bits I)) :
    ∃ k : ℕ, k + 2^(rounds (bits I) - t) ≤ 2 ^ rounds (bits I) ∧
    probe I q t = ((k : ℚ) / denominator I, 2^(rounds (bits I) - t) / (denominator I : ℚ)) := by
  induction t with
  | zero =>
    exact ⟨0, by simp, by simp [probe, startPoint]⟩
  | succ t ih =>
    obtain ⟨k, hk, e⟩ := ih (by omega)
    let r := rounds (bits I) - (t + 1)
    have hr : rounds (bits I) - t = r + 1 := by unfold r; omega
    rw [hr, pow_succ] at hk e
    have hstep : probe I q (t+1) = gridStep q (probe I q t) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep, e]
    simp only [gridStep]
    split
    · refine ⟨k + 2^r, by dsimp [r] at hk ⊢; omega, ?_⟩
      change (_, _) = ((↑(k + 2^r) : ℚ) / denominator I, 2^r / (denominator I : ℚ))
      push_cast
      congr 1 <;> ring
    · refine ⟨k, by dsimp [r] at hk; omega, ?_⟩
      change (_, _) = ((k : ℚ) / denominator I, 2^r / (denominator I : ℚ))
      congr 1
      ring

theorem denominator_bound (I : Inst) :
    denominator I ≤ 2 ^ ((bits I + 1) * ((bits I + 1) * (bits I + 1))) := by
  let B := bits I + 1
  obtain ⟨hm, hn⟩ := dimensions I
  have he (i : Fin I.n) (g : Fin I.m) : (I.v i g).den ≤ 2^B :=
    (Nat.size_le.mp (le_trans (entry_bits I i g).2 (Nat.le_succ _))).le
  calc
    denominator I ≤ ∏ _i : Fin I.n, ∏ _g : Fin I.m, 2^B := by
      exact Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun g _ => he i g
    _ = 2 ^ (B * (I.m * I.n)) := by simp [pow_mul]
    _ ≤ 2 ^ (B * (B * B)) := by gcongr

theorem optimum_bound (I : Inst) :
    opt I < (2 : ℚ) ^ (2 * (bits I + 1)) := by
  let B := bits I + 1
  have he (i : Fin I.n) (g : Fin I.m) : I.v i g ≤ 2^B := by
    let q := I.v i g
    have hn : (q.num.natAbs : ℚ) = q.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (I.nonneg _ _))]
    calc
      I.v i g = (q.num.natAbs : ℚ) / q.den := by rw [hn, Rat.num_div_den]
      _ ≤ q.num.natAbs := div_le_self (by positivity) (by exact_mod_cast q.den_pos)
      _ ≤ 2^B := by
        have h : q.num.natAbs < 2^B := Nat.size_le.mp ((entry_bits I i g).1.trans (Nat.le_succ _))
        exact_mod_cast h.le
  obtain ⟨_, a, i, ho, _⟩ := optimum I
  have hm : (I.m : ℚ) < 2^B := by
    exact_mod_cast (lt_of_le_of_lt (dimensions I).1 (Nat.lt_two_pow_self (n := B)))
  calc
    opt I = util I a i := ho
    _ ≤ ∑ _g : Fin I.m, (2:ℚ)^B := by
      refine Finset.sum_le_sum fun g _ => ?_
      split
      · exact he i g
      · positivity
    _ = I.m * (2:ℚ)^B := by simp
    _ < (2:ℚ)^B * 2^B := mul_lt_mul_of_pos_right hm (by positivity)
    _ = (2:ℚ)^(2*B) := by rw [← pow_add, two_mul]

theorem scaled_integer (I : Inst) :
    ∃ k : ℕ, opt I = k / (denominator I : ℚ) := by
  obtain ⟨k, _, hk⟩ := opt_on_grid I
  obtain ⟨d, hd⟩ := denominator_multiple I
  have hpos : 0 < d := by
    by_contra! h
    have h0 := denominator_pos I
    rw [hd, Nat.eq_zero_of_le_zero h, mul_zero] at h0
    omega
  have hd' : (d : ℚ) ≠ 0 := by positivity
  refine ⟨k*d, ?_⟩
  rw [hk, grid, hd, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hd']

theorem step_invariant (I : Inst) (query : ℚ → Bool)
    (hq : ∀ T, 0 ≤ T → (query T = true ↔ feasible I T))
    (s : ℚ × ℚ) (h : 0 ≤ s.1 ∧ 0 < s.2 ∧ feasible I s.1 ∧ opt I < s.1 + s.2) :
    let u := gridStep query s
    0 ≤ u.1 ∧ 0 < u.2 ∧ feasible I u.1 ∧ opt I < u.1 + u.2 := by
  obtain ⟨ha, hb, hp, hl⟩ := h
  have hn : 0 ≤ s.1 + s.2 * (1/2) := by linarith
  simp only [gridStep]
  split
  · next hy => exact ⟨hn, by linarith, (hq _ hn).mp hy, by linarith⟩
  · next hy =>
    refine ⟨ha, by linarith, hp, ?_⟩
    by_contra! he
    exact hy ((hq _ hn).mpr (feasible_mono I hn he (opt_feasible I)))

theorem target_integer (I : Inst) :
    ∃ k : ℕ, k < 2 ^ rounds (bits I) ∧ opt I = k / (denominator I : ℚ) := by
  obtain ⟨k, hk⟩ := scaled_integer I
  refine ⟨k, ?_, hk⟩
  let B := bits I + 1
  have hd : (0 : ℚ) < denominator I := by exact_mod_cast denominator_pos I
  have hb : (denominator I : ℚ) ≤ 2 ^ (B * (B * B)) := by exact_mod_cast denominator_bound I
  have h : (k : ℚ) < 2 ^ rounds (bits I) := by
    calc
      _ = opt I * denominator I := by rw [hk, div_mul_cancel₀ _ hd.ne']
      _ < (2:ℚ)^(2 * B) * denominator I := mul_lt_mul_of_pos_right (optimum_bound I) hd
      _ ≤ (2:ℚ)^(2 * B) * 2^(B * (B * B)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 ^ rounds (bits I) := by
        rw [← pow_add]
        congr 1
        unfold rounds B
        ring
  exact_mod_cast h

theorem denominator_rounds (I : Inst) : denominator I ≤ 2 ^ rounds (bits I) := by
  apply (denominator_bound I).trans
  unfold rounds
  gcongr
  omega

/-- The highest trial step needs only a single set bit. -/
theorem pow_word (k : ℕ) :
    ratBits ((2:ℚ)^k) = pack [[false], List.replicate k false ++ [true], [true]] := by
  have he : (2^k : ℕ).bits = List.replicate k false ++ [true] := by
    induction k with
    | zero => simp [Nat.one_bits]
    | succ k ih => rw [pow_succ', Nat.bit0_bits _ (by positivity), ih, List.replicate_succ]; rfl
  have hc : (2:ℚ)^k = ((2^k : ℕ) : ℚ) := by simp
  rw [hc]
  simp [ratBits, natBits, he, Nat.one_bits, not_lt.mpr (show (0:ℚ) ≤ 2^k by positivity)]

theorem grid_word_length {k d N : ℕ} (hk : k ≤ 2^N) (hd : d ≤ 2^N) :
    (ratBits ((k : ℚ) / d)).length ≤ 4*N + 9 := by
  have h : EF1FPO.V5RamSize.Height N ((k : ℚ)/d) := by
    simpa [Rat.mkRat_eq_divInt, Rat.divInt_eq_div] using
      (EF1FPO.V5RamSize.height_mkRat (a := (k : ℤ)) (by simpa using hk) hd)
  have size (x : ℕ) (hx : x ≤ 2^N) : x.size ≤ N + 1 :=
    Nat.size_le.mpr (hx.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N)))
  have hn := size _ h.1
  have hd' := size _ h.2
  simp [ratBits, pack, frame, natBits, Nat.size_eq_bits_len]
  omega

/-- The bisection stops on a closed lower and open upper endpoint exactly
one grid unit apart. The true optimum is on this grid. -/
theorem grid_correct (I : Inst) (query : ℚ → Bool)
    (hq : ∀ T, 0 ≤ T → (query T = true ↔ feasible I T)) :
    let T := (probe I query (rounds (bits I))).1
    opt I ≤ T ∧ 0 ≤ T ∧ feasible I T := by
  obtain ⟨k, hk, he⟩ := target_integer I
  have hd : 0 < (denominator I : ℚ) := by exact_mod_cast denominator_pos I
  have inv (t : ℕ) :
      let s := probe I query t
      0 ≤ s.1 ∧ 0 < s.2 ∧ feasible I s.1 ∧ opt I < s.1 + s.2 := by
    induction t with
    | zero =>
      simp only [probe, Function.iterate_zero_apply, startPoint, zero_add]
      refine ⟨le_rfl, by positivity, feasible_zero I, ?_⟩
      rw [he]
      exact div_lt_div_of_pos_right (by exact_mod_cast hk) hd
    | succ t ih =>
      rw [probe, Function.iterate_succ_apply']
      exact step_invariant I query hq _ ih
  let N := rounds (bits I)
  obtain ⟨h0, _, hf, hlt⟩ := inv N
  refine ⟨?_, h0, hf⟩
  obtain ⟨j, _, hj⟩ := probe_shape I query N le_rfl
  change opt I ≤ (probe I query N).1
  change opt I < (probe I query N).1 + (probe I query N).2 at hlt
  simp only [hj, he, show rounds (bits I) - N = 0 from Nat.sub_self _, pow_zero] at hlt ⊢
  rw [← add_div, div_lt_div_iff_of_pos_right hd] at hlt
  have hn : k < j + 1 := by exact_mod_cast hlt
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hn) hd.le

theorem probe_lengths (I : Inst) (q : ℚ → Bool) (t : ℕ) (ht : t ≤ rounds (bits I)) :
    (ratBits (probe I q t).1).length ≤ 4 * rounds (bits I) + 9 ∧
    (ratBits (probe I q t).2).length ≤ 4 * rounds (bits I) + 9 := by
  obtain ⟨k, hk, h⟩ := probe_shape I q t ht
  rw [h]
  refine ⟨grid_word_length ((Nat.le_add_right _ _).trans hk) (denominator_rounds I), ?_⟩
  have hpow : 2^(rounds (bits I) - t) ≤ 2 ^ rounds (bits I) := (Nat.le_add_left _ _).trans hk
  simpa using grid_word_length hpow (denominator_rounds I)

def denAt (I : Inst) (j : Fin (I.n * I.m)) := (I.v j.divNat j.modNat).den

def partialDen (I : Inst) (t : ℕ) :=
  ∏ j : Fin (I.n * I.m) with j.val < t, denAt I j

theorem partialDen_spec (I : Inst) :
    partialDen I 0 = 1 ∧ partialDen I (I.n * I.m) = denominator I ∧
    (∀ j : Fin (I.n * I.m), partialDen I (j.val + 1) = denAt I j * partialDen I j.val) ∧
    (∀ t, partialDen I t ≤ 2 ^ rounds (bits I)) := by
  let f (a : Fin I.n × Fin I.m) := (I.v a.1 a.2).den
  have all : (∏ j, denAt I j) = denominator I := by
    change (∏ j, f (finProdFinEquiv.symm j)) = _
    rw [Equiv.prod_comp, Fintype.prod_prod_type]
    rfl
  refine ⟨by simp [partialDen], ?_, ?_, ?_⟩
  · simpa [partialDen, Fin.isLt] using all
  · intro j
    have he : (Finset.univ.filter fun k : Fin (I.n * I.m) => k.val < j.val + 1) =
        insert j (Finset.univ.filter fun k : Fin (I.n * I.m) => k.val < j.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    unfold partialDen
    rw [he, Finset.prod_insert (by simp)]
  · intro t
    apply le_trans _ (denominator_rounds I)
    rw [← all]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun j _ _ => (I.v j.divNat j.modNat).den_pos)

/-- Replace the numerator by one while retaining the original denominator. -/
def reciprocalWord (w : Word) := pack [[false], [true], fieldAt w 2]

theorem reciprocal_exact (q : ℚ) :
    reciprocalWord (ratBits q) = ratBits ((q.den : ℚ)⁻¹) := by
  have hs : ¬ (q.den : ℚ)⁻¹ < 0 := not_lt.mpr (by positivity)
  have hn : ((q.den : ℚ)⁻¹).num = 1 := by
    rw [Rat.inv_natCast_num, Int.sign_eq_one_iff_pos]
    exact_mod_cast q.den_pos
  unfold reciprocalWord ratBits
  rw [fieldAt_pack _ _ (by simp)]
  simp [hs, hn, Rat.inv_natCast_den_of_pos q.den_pos, natBits, Nat.one_bits]

open Complexity
open FairDivision.Optimization.UniformBoundedLoop (run)

abbrev WordBin := Word → Word → Word

def binaryFP (op : WordBin) : Prop :=
  ∀ {x y : Word → Word}, x ∈ FP → y ∈ FP → (fun z => op (x z) (y z)) ∈ FP

def computes (op : WordBin) (f : ℚ → ℚ → ℚ) : Prop :=
  ∀ a b : ℚ, op (ratBits a) (ratBits b) = ratBits (f a b)

def withTarget (w t : Word) := frame w ++ frame t

def scanCount (w : Word) : ℕ :=
  agentsField (withTarget w (ratBits 0)) * goodsField (withTarget w (ratBits 0))

def stateBound (w : Word) : ℕ :=
  40 * (rounds w.length + w.length + scanCount w + 1)

def scanInit (w : Word) : Word :=
  pair w (pair [] (pack [[false], List.replicate (rounds w.length) false ++ [true], [true]]))

def scanStep (mul : WordBin) (w : Word) : Word :=
  let v := withTarget (pairFst w) (ratBits 0)
  let m := goodsField v
  let t := (pairFst (pairSnd w)).length
  pair (pairFst w) (pair (List.replicate (t+1) true)
    (mul (pairSnd (pairSnd w)) (reciprocalWord (valueField v (t/m) (t%m)))))

def scanState (I : Inst) (t : ℕ) : Word :=
  pair (encode I) (pair (List.replicate t true)
    (ratBits (2 ^ rounds (bits I) / (partialDen I t : ℚ))))

def startWord (mul : WordBin) (z : Word) : Word :=
  pair z (pair (ratBits 0) (pairSnd (pairSnd (run (scanStep mul) scanInit scanCount stateBound z))))

def testStep (add mul : WordBin) (test : Word → Bool) (z : Word) : Word :=
  let w := pairFst z
  let lo := pairFst (pairSnd z)
  let d := mul (pairSnd (pairSnd z)) (ratBits (1/2))
  let mid := add lo d
  pair w (pair (if test (withTarget w mid) then mid else lo) d)

def testState (I : Inst) (s : ℚ × ℚ) :=
  pair (encode I) (pair (ratBits s.1) (ratBits s.2))

def thresholdWord (add mul : WordBin) (test : Word → Bool) (z : Word) : Word :=
  pairFst (pairSnd (run (testStep add mul test) (startWord mul)
    (fun w => rounds w.length) stateBound z))

theorem withTarget_exact (I : Inst) (T : ℚ) :
    withTarget (encode I) (ratBits T) = queryWord I T := by
  simp [withTarget, queryWord, pack]

theorem withTarget_fp : binaryFP withTarget := by
  intro x y hx hy
  exact Cobham.appendFn_mem_FP (frame_fp hx) (frame_fp hy)

theorem reciprocal_fp : reciprocalWord ∈ FP := by
  have h := frame_fp (fieldAt_fp id_mem_FP (UnaryFn.const 2))
  exact Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false]))
    (Cobham.appendFn_mem_FP (constFn_mem_FP (frame [true]))
      (Cobham.appendFn_mem_FP h (constFn_mem_FP [])))

theorem rounds_fp : UnaryFn (fun w => rounds w.length) := by
  have h := (UnaryFn.length id_mem_FP).add (UnaryFn.const 1)
  exact h.mul ((h.mul h).add (UnaryFn.const 2))

theorem testState_length (I : Inst) (q : ℚ → Bool) (t : ℕ) (ht : t ≤ rounds (bits I)) :
    (testState I (probe I q t)).length ≤ stateBound (encode I) := by
  obtain ⟨hl, hr⟩ := probe_lengths I q t ht
  simp only [testState, pair_length, stateBound]
  unfold bits at *
  omega

theorem scanInit_exact (I : Inst) : scanInit (encode I) = scanState I 0 := by
  simp [scanInit, scanState, (partialDen_spec I).1, pow_word, bits]

theorem scanState_length (I : Inst) (t : ℕ) (ht : t ≤ scanCount (encode I)) :
    (scanState I t).length ≤ stateBound (encode I) := by
  have hb := grid_word_length (le_refl (2^rounds (bits I) : ℕ)) ((partialDen_spec I).2.2.2 t)
  push_cast at hb
  simp only [scanState, pair_length, List.length_replicate, stateBound]
  unfold bits at *
  omega

theorem scanCount_fp : UnaryFn scanCount := by
  have hv := withTarget_fp id_mem_FP (constFn_mem_FP (ratBits 0))
  exact (field_dimensions_fp.1.comp hv).mul (field_dimensions_fp.2.comp hv)

theorem scanCount_exact (I : Inst) : scanCount (encode I) = I.n * I.m := by
  simp only [scanCount, withTarget_exact, (access I 0).1, (access I 0).2.1]

theorem scanInit_fp : scanInit ∈ FP := by
  have h := Cobham.appendFn_mem_FP (rounds_fp.replicate_mem_FP false)
    (constFn_mem_FP [true])
  exact mem_FP_pair id_mem_FP (mem_FP_pair (constFn_mem_FP [])
    (Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false]))
      (Cobham.appendFn_mem_FP (frame_fp h) (constFn_mem_FP (frame [true] ++ [])))))

theorem scanStep_fp {mul : WordBin} (hmul : binaryFP mul) : scanStep mul ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hs := Cobham.sndBlock_mem_FP
  have hv := withTarget_fp hf (constFn_mem_FP (ratBits 0))
  have hm := field_dimensions_fp.2.comp hv
  have ht := UnaryFn.length (mem_FP_comp hs hf)
  have hq := fieldAt_fp (fieldAt_fp (fieldAt_fp (fieldAt_fp hv (UnaryFn.const 0))
    (UnaryFn.const 2)) (ht.div hm)) (ht.mod hm)
  have value := mem_FP_comp hq reciprocal_fp
  exact mem_FP_pair hf (mem_FP_pair (ht.add (UnaryFn.const 1)).mem_FP
    (hmul (mem_FP_comp hs hs) value))

theorem scanStep_exact {mul : WordBin} (hmul : computes mul (· * ·))
    (I : Inst) (t : ℕ) (ht : t < I.n * I.m) :
    scanStep mul (scanState I t) = scanState I (t+1) := by
  unfold computes at hmul
  let j : Fin (I.n * I.m) := ⟨t, ht⟩
  obtain ⟨_, hg, _, hv⟩ := access I 0
  have he := hv j.divNat j.modNat
  change valueField _ (t / I.m) (t % I.m) = _ at he
  have hD : partialDen I (t+1) = (I.v j.divNat j.modNat).den * partialDen I t :=
    (partialDen_spec I).2.2.1 j
  simp only [scanStep, scanState, pairFst_pair, pairSnd_pair, List.length_replicate,
    withTarget_exact, hg, he, reciprocal_exact, hmul, hD, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem testStep_exact {add mul : WordBin} (hadd : computes add (· + ·))
    (hmul : computes mul (· * ·)) (test : Word → Bool) (I : Inst) (s : ℚ × ℚ) :
    testStep add mul test (testState I s) =
      testState I (gridStep (fun T => test (queryWord I T)) s) := by
  unfold computes at hmul hadd
  simp only [testStep, testState, gridStep, pairFst_pair, pairSnd_pair,
    hmul, hadd, withTarget_exact]
  split <;> rfl

theorem testStep_fp {add mul : WordBin} (ha : binaryFP add) (hm : binaryFP mul)
    {test : Word → Bool} (ht : FPPred fun w => test w = true) :
    testStep add mul test ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hs := Cobham.sndBlock_mem_FP
  have hlo := mem_FP_comp hs hf
  have hd := hm (mem_FP_comp hs hs) (constFn_mem_FP (ratBits (1/2)))
  have mid := ha hlo hd
  have cond := ht.comp (withTarget_fp hf mid)
  exact mem_FP_pair hf (mem_FP_pair (cond.ite_mem_FP mid hlo) hd)

open FairDivision.Optimization.UniformBoundedLoop (run_mem_FP run_exact)

set_option maxHeartbeats 1000000 in
/-- Both bounded loops are polynomial on arbitrary words. -/
theorem thresholdWord_fp {add mul : WordBin} (ha : binaryFP add) (hm : binaryFP mul)
    {test : Word → Bool} (ht : FPPred fun w => test w = true) :
    thresholdWord add mul test ∈ FP := by
  have hb : UnaryFn stateBound := by
    exact (UnaryFn.const 40).mul (((rounds_fp.add (UnaryFn.length id_mem_FP)).add
      scanCount_fp).add (UnaryFn.const 1))
  have hscan := run_mem_FP (scanStep_fp hm) scanInit_fp scanCount_fp hb
  have hs := Cobham.sndBlock_mem_FP
  have hi : startWord mul ∈ FP := by
    unfold startWord
    simpa only [Function.comp_def, id_eq] using mem_FP_pair id_mem_FP (mem_FP_pair (constFn_mem_FP (ratBits 0))
      (mem_FP_comp (mem_FP_comp hscan hs) hs))
  have hout := run_mem_FP (testStep_fp ha hm ht) hi rounds_fp hb
  unfold thresholdWord
  simpa only [Function.comp_def] using mem_FP_comp (mem_FP_comp hout hs) Cobham.fstBlock_mem_FP

/-- The state bounds proved above remove both truncations on valid inputs.
Only nonnegative trial points need an exact LP test. -/
theorem thresholdWord_correct {add mul : WordBin} (ha : computes add (· + ·))
    (hm : computes mul (· * ·)) (test : Word → Bool) (I : Inst)
    (ht : ∀ T, 0 ≤ T → (test (queryWord I T) = true ↔ feasible I T)) :
    ∃ T, thresholdWord add mul test (encode I) = ratBits T ∧
      opt I ≤ T ∧ 0 ≤ T ∧ feasible I T := by
  have hscan (t : ℕ) (ht : t ≤ scanCount (encode I)) :
      (scanStep mul)^[t] (scanInit (encode I)) = scanState I t := by
    induction t with
    | zero => exact scanInit_exact I
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      rw [scanCount_exact] at ht
      exact scanStep_exact hm I t ht
  have hi : startWord mul (encode I) = testState I (startPoint I) := by
    unfold startWord
    rw [run_exact _ _ _ _ _ (fun t ht => by
      rw [hscan t ht]
      exact scanState_length I t ht), hscan _ le_rfl, scanCount_exact]
    simp [scanState, testState, startPoint, (partialDen_spec I).2.1]
  let q (T : ℚ) := test (queryWord I T)
  have htest (t : ℕ) : (testStep add mul test)^[t] (startWord mul (encode I)) =
      testState I (probe I q t) := by
    induction t with
    | zero => exact hi
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, testStep_exact ha hm]
      simp only [probe, q, Function.iterate_succ_apply']
  refine ⟨(probe I q (rounds (bits I))).1, ?_, grid_correct I q ht⟩
  unfold thresholdWord
  rw [run_exact _ _ _ _ _ (fun t ht => by
    rw [htest]
    exact testState_length I q t ht), htest]
  simp [testState, bits]

/-- Compose the bit-machine search with a table-producing LP test.
The final call retrieves the shares for the accepted threshold. -/
theorem search_from_oracle {add mul : WordBin}
    (ha : binaryFP add) (ea : computes add (· + ·))
    (hm : binaryFP mul) (em : computes mul (· * ·))
    (test : Word → Bool) (ht : FPPred fun w => test w = true)
    (table : Word → Word) (hs : table ∈ FP)
    (correct : ∀ (I : Inst) T, 0 ≤ T →
      (test (queryWord I T) = true ↔ feasible I T) ∧
      (feasible I T → ∃ x : SharesSC I, table (queryWord I T) = sharesBits I x ∧
        fractionalSC I x ∧ ∀ i, T ≤ ∑ g, x i g * min T (I.v i g))) :
    Poly encode (fun I w => ∃ (T : ℚ) (x : SharesSC I),
      w = pack [ratBits T, sharesBits I x] ∧ opt I ≤ T ∧ 0 ≤ T ∧ fractionalSC I x ∧
      ∀ i, T ≤ ∑ g, x i g * min T (I.v i g)) := by
  have hT := thresholdWord_fp ha hm ht
  have htable := mem_FP_comp (withTarget_fp id_mem_FP hT) hs
  refine poly_of_fp (withTarget_fp hT htable) ?_
  intro I
  obtain ⟨T, e, hopt, hn, hf⟩ :=
    thresholdWord_correct ea em test I (fun T h => (correct I T h).1)
  obtain ⟨x, ex, hx, hu⟩ := (correct I T hn).2 hf
  refine ⟨T, x, ?_, hopt, hn, hx, hu⟩
  simp only [Function.comp_apply, id_eq, e, withTarget_exact, ex]
  simp [withTarget, pack]

end SantaClaus.Capped
