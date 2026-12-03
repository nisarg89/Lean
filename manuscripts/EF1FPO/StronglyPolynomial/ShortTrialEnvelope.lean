import EF1FPO.StronglyPolynomial.SignSearch
import EF1FPO.StronglyPolynomial.EllipsoidSqrtBounds
import EF1FPO.StronglyPolynomial.TrialDriver
import EF1FPO.StronglyPolynomial.NativeGridCodec
import EF1FPO.StronglyPolynomial.ScalarEnvelope

/-! Short-trial all-state scalar width adapters. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.Optimization.LinearProgramming RAM RAM.Callable BitRAM EF1FPO.V5RamSize
open OAI.Optimization.LinearProgramming.RAM.Tape

namespace EF1FPO.V5ShortTrialEnvelope

abbrev SB := V5EllipsoidSqrtBounds.stateWidth

def budget (N : ℕ) : ℕ := 2 ^ 32 * N ^ 7

noncomputable def trialTerm (A : Polynomial ℕ) : Polynomial ℕ := Polynomial.C (2 ^ 32) * A ^ 7
noncomputable def Q (A : Polynomial ℕ) : Polynomial ℕ := V5ScalarEnvelope.withStages (trialTerm A) 0

/-- A bound for intermediate scalar sizes in the native matrix step. -/
def stepScratch (D M k : ℕ) : ℕ :=
  let E := V5EllipsoidSqrtBounds.gridExponent D (V5EllipsoidSqrtBounds.stepLimit D M)
  let H := 64 * (V5EllipsoidSqrtBounds.scalarBudget D M + (2 * D + 4) + D + E + 1)
  let R := 2 * (D * (2 * H + 1)) + 3 * H + 1
  10 * (R + (R + E + 1) + V5EllipsoidSqrtBounds.gridExponent D k + 1)

def normalizeReply (C b : ℕ) (y : ℚ) : ℚ :=
  ((1 - ((2 : ℚ) ^ b)⁻¹) * y + ((2 : ℚ) ^ b)⁻¹ * C) / C

def requestScalars (C p : ℕ) (a : ℤ) : List ℚ :=
  [0, 1, C, a, 2 ^ p, (2 ^ p)⁻¹, (a : ℚ) * (2 ^ p)⁻¹, C * ((a : ℚ) * (2 ^ p)⁻¹)]

def replyScalars (C b s : ℕ) (y : ℚ) : List ℚ :=
  let d : ℚ := (2 ^ b)⁻¹
  let u := (1 - d) * y
  let v := d * C
  let z := normalizeReply C b y * (2 : ℚ) ^ s
  [y, 2 ^ b, d, 1 - d, u, v, u + v, normalizeReply C b y, 2 ^ s, z, (⌊z⌋ : ℚ)]

structure Rescale (N C b p s : ℕ) (a : ℤ) (y : ℚ) : Prop where
  request : ∀ q ∈ requestScalars C p a, ratBits q ≤ budget N
  reply : ∀ q ∈ replyScalars C b s y, ratBits q ≤ budget N
  powers : ∀ j ≤ max b (max p s), ratBits ((2 : ℚ) ^ j) ≤ budget N
  nonzero : (C : ℚ) ≠ 0
  floorLower : -((2 : ℚ) ^ (24 * N + 1)) ≤ normalizeReply C b y * (2 : ℚ) ^ s
  floorUpper : normalizeReply C b y * (2 : ℚ) ^ s < (2 : ℚ) ^ (24 * N + 1)
  floorScratch : max 4 (3 + (24 * N + 1)) ≤ budget N

theorem budget_eval (A : Polynomial ℕ) (x : ℕ) :
    (trialTerm A).eval x = budget (A.eval x) := by
  simp [trialTerm, budget]

theorem sign_horizon (D M : ℕ) :
    V5SignSearch.queryBudget D M ≤ V5EllipsoidSqrtBounds.stepLimit D M := by
  apply (V5SignSearch.queryBudget_le D M).trans
  unfold V5EllipsoidSqrtBounds.stepLimit V5EllipsoidSqrtBounds.budgetExponent V5SignSearch.budgetExponent
  dsimp only
  have h := Nat.log2_le_self M
  gcongr

theorem sign_sizes {α : Type*} {D M : ℕ} (hD : 2 ≤ D) (r : Fin D → ℚ)
    (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hquery : ∀ q a, query q = .inr a → V5SignSearch.Failed r M q a) (k : ℕ) :
    (∀ i j, ((V5SignSearch.searchState query k).1 i j).num.natAbs.size +
        ((V5SignSearch.searchState query k).1 i j).den.size ≤ SB D k) ∧
      ∀ i, ((V5SignSearch.searchState query k).2 i).num.natAbs.size +
        ((V5SignSearch.searchState query k).2 i).den.size ≤ SB D k := by
  obtain ⟨ha, hc⟩ := V5SignSearch.searchState_encoding_size hD r query hquery k
  exact ⟨fun i j => (Lax109476Proofs.EncodingSize.rational_size_bounds _).2.trans (ha i j),
    fun i => (Lax109476Proofs.EncodingSize.rational_size_bounds _).2.trans (hc i)⟩

open V5EllipsoidSqrtBounds in
theorem dimension_bounds {D M N k : ℕ} (hN : 0 < N) (hD : D ≤ N) (hM : M ≤ N)
    (hk : k ≤ V5EllipsoidSqrtBounds.stepLimit D M) :
    SB D k ≤ 3200 * N ^ 4 ∧ V5EllipsoidSqrtBounds.scalarBudget D M ≤ budget N ∧
      stepScratch D M k ≤ budget N := by
  let h := 3 * D + 1
  let K := stepLimit D M
  let E := gridExponent D K
  let S := stateWidth D K
  let F := formHeight D M
  let R := rootExponent D M
  let W := scalarBudget D M
  let J := 64 * (W + (2 * D + 4) + D + E + 1)
  let raw := 2 * (D * (2 * J + 1)) + 3 * J + 1
  have pw {u v : ℕ} (h : u ≤ v) : N ^ u ≤ N ^ v := Nat.pow_le_pow_right hN h
  have n2 : N ≤ N ^ 2 := by simpa only [pow_one] using pw (show 1 ≤ 2 by decide)
  have n24 : N ^ 2 ≤ N ^ 4 := pw (by decide)
  have n23 : N ^ 2 ≤ N ^ 3 := pw (by decide)
  have n45 : N ^ 4 ≤ N ^ 5 := pw (by decide)
  have n46 : N ^ 4 ≤ N ^ 6 := pw (by decide)
  have n67 : N ^ 6 ≤ N ^ 7 := pw (by decide)
  have times {a b u v x y : ℕ} (hx : x ≤ a * N ^ u) (hy : y ≤ b * N ^ v) :
      x * y ≤ (a * b) * N ^ (u + v) := by
    calc
      _ ≤ (a * N ^ u) * (b * N ^ v) := Nat.mul_le_mul hx hy
      _ = _ := by rw [pow_add]; ac_rfl
  have d1 : D ≤ 1 * N ^ 1 := by simpa using hD
  have hh : h ≤ 4 * N ^ 1 := by dsimp [h]; rw [pow_one]; omega
  have hi : h + 2 * (M + 1) + 1 ≤ 9 * N ^ 1 := by rw [pow_one] at hh ⊢; omega
  have hh2 : h * h ≤ 16 * N ^ 2 := times hh hh
  have hhi : h * (h + 2 * (M + 1) + 1) ≤ 36 * N ^ 2 := times hh hi
  have hBE : budgetExponent D (M + 1) ≤ 60 * N ^ 2 := by
    change 5 + D + h * h + h * (h + 2 * (M + 1) + 1) + (M + 1) ≤ _
    omega
  have hcore : budgetExponent D (M + 1) * D ≤ 60 * N ^ 3 := times hBE d1
  have hcore' : budgetExponent D (M + 1) * D + 1 ≤ 61 * N ^ 3 := by omega
  have hpre : 4 * (D + 1) ≤ 8 * N ^ 1 := by rw [pow_one]; omega
  have hK' : K ≤ 488 * N ^ 4 := times hpre hcore'
  have hK : K ≤ 512 * N ^ 4 := by omega
  have hSk : SB D k ≤ 3200 * N ^ 4 := by
    have hkk := hk.trans hK
    change 60 + 6 * k + 14 * D ≤ 3200 * N ^ 4
    omega
  have hS : S ≤ 3200 * N ^ 4 := by
    dsimp [S, stateWidth]
    omega
  have hE : E ≤ 1040 * N ^ 4 := by
    dsimp [E, gridExponent]
    omega
  have hek : gridExponent D k ≤ E := by dsimp [E, gridExponent]; omega
  have sf : S + M + 1 ≤ 3202 * N ^ 4 := by omega
  have sf' : D * (S + M + 1) ≤ 3202 * N ^ 5 := times d1 sf
  have sf'' : D * (S + M + 1) + M + 1 ≤ 3204 * N ^ 5 := by omega
  have hf' : F ≤ 3204 * N ^ 6 := times d1 sf''
  have hf : F ≤ 3300 * N ^ 6 := by omega
  have hr : R ≤ 5500 * N ^ 6 := by
    change F + 2 * E + 1 ≤ _
    omega
  have hw : W ≤ 32768 * N ^ 6 := by
    change max (3 + 2 * (S + M)) (V5EllipsoidSqrt.width R E F) ≤ _
    unfold V5EllipsoidSqrt.width
    exact max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  have hj : J ≤ 4194304 * N ^ 6 := by dsimp [J]; omega
  have ht : 2 * J + 1 ≤ 8388609 * N ^ 6 := by omega
  have ht' : D * (2 * J + 1) ≤ 8388609 * N ^ 7 := times d1 ht
  have hraw : raw ≤ 33554432 * N ^ 7 := by dsimp [raw]; omega
  refine ⟨hSk, ?_, ?_⟩
  · change W ≤ 4294967296 * N ^ 7
    omega
  · change 10 * (raw + (raw + E + 1) + gridExponent D k + 1) ≤ 4294967296 * N ^ 7
    omega

theorem sign_scalars {α : Type*} {D M N : ℕ} (hN : 0 < N) (hD : 2 ≤ D)
    (hDN : D ≤ N) (hMN : M ≤ N) (r : Fin D → ℚ)
    (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hquery : ∀ q a, query q = .inr a → V5SignSearch.Failed r M q a)
    {k : ℕ} (hk : k ≤ V5SignSearch.queryBudget D M) :
    (∀ i j, ratBits ((V5SignSearch.searchState query k).1 i j) ≤ budget N) ∧
      ∀ i, ratBits ((V5SignSearch.searchState query k).2 i) ≤ budget N := by
  obtain ⟨ha, hc⟩ := sign_sizes hD r query hquery k
  have hs := (dimension_bounds hN hDN hMN (hk.trans (sign_horizon D M))).1
  have hp : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by decide)
  have h1 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN
  have lift {q : ℚ} (h : q.num.natAbs.size + q.den.size ≤ SB D k) : ratBits q ≤ budget N := by
    have hbits := (V5EllipsoidSqrtBounds.of_size h).ratBits
    change ratBits q ≤ 4294967296 * N ^ 7
    omega
  exact ⟨fun i j => lift (ha i j), fun i => lift (hc i)⟩

theorem bias_le {n C L : ℕ} (hC : C ≤ 2 ^ L) : V5TrialDriver.biasBits n C ≤ 4 + n + L := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add, show (2 : ℕ) ^ 4 = 16 by decide]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hC

theorem rescale_safety {N C n L B H p s : ℕ} (hN : 0 < N)
    (hn : n ≤ N) (hL : L ≤ N) (hB : B ≤ N) (hH : H ≤ N) (hC : 0 < C)
    (hscale : C ≤ 2 ^ L) (hp : p ≤ B) (hs : s ≤ B) (a : ℤ) (ha : a.natAbs ≤ 2 ^ (B + 1))
    (y : ℚ) (hy : Height H y) : Rescale N C (V5TrialDriver.biasBits n C) p s a y := by
  let b := V5TrialDriver.biasBits n C
  let d : ℚ := (2 ^ b)⁻¹
  let u := (1 - d) * y
  let v := d * (C : ℚ)
  let z := normalizeReply C b y * (2 : ℚ) ^ s
  have hb : b ≤ 6 * N := (bias_le hscale).trans (by omega)
  have powH (j : ℕ) : Height j ((2 : ℚ) ^ j) := by
    simpa only [one_mul] using (show Height 1 (2 : ℚ) by unfold Height; decide).pow j
  have zero : Height 0 (0 : ℚ) := by unfold Height; decide
  have one : Height 0 (1 : ℚ) := by unfold Height; decide
  have hscale' : Height L (C : ℚ) := by
    simpa only [Height, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast] using
      And.intro hscale (Nat.one_le_pow L 2 (by decide))
  have ha' : Height (B + 1) (a : ℚ) := by
    simpa [Height] using And.intro ha (Nat.one_le_pow (B + 1) 2 (by decide))
  have hd : Height b d := (powH b).inv
  have hd' : Height (b + 1) (1 - d) := by simpa only [zero_add] using one.sub hd
  have hu : Height (b + 1 + H) u := hd'.mul hy
  have hv : Height (b + L) v := hd.mul hscale'
  have hsum := hu.add hv
  have hnormalize : Height ((b + 1 + H) + (b + L) + 1 + L) (normalizeReply C b y) :=
    hsum.div hscale'
  have hz : Height (24 * N) z := (hnormalize.mul (powH s)).mono (by omega)
  have hfloor : Height (24 * N) ((⌊z⌋ : ℤ) : ℚ) := by
    refine ⟨?_, by simpa using Nat.one_le_pow (24 * N) 2 (by decide)⟩
    rw [Rat.num_intCast, Rat.floor_def']
    exact (Int.natAbs_ediv_le_natAbs _ _).trans hz.1
  have hpow : N ≤ N ^ 7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 7 by decide)
  have h1 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN
  have lift {q : ℚ} {h : ℕ} (hq : Height h q) (hh : h ≤ 24 * N) : ratBits q ≤ budget N := by
    have hbits := hq.ratBits
    change ratBits q ≤ 4294967296 * N ^ 7
    omega
  have haNorm := ha'.mul (powH p).inv
  have hReq := hscale'.mul haNorm
  have hmag : |z| ≤ (2 : ℚ) ^ (24 * N) := by
    calc
      _ = (z.num.natAbs : ℚ) / (z.den : ℚ) := by
        conv_lhs => rw [← z.num_div_den]
        rw [abs_div, abs_of_nonneg (Nat.cast_nonneg z.den : (0 : ℚ) ≤ (z.den : ℚ)),
          Nat.cast_natAbs, Int.cast_abs]
      _ ≤ (z.num.natAbs : ℚ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast z.den_pos)
      _ ≤ _ := by exact_mod_cast hz.1
  have hstrict : (2 : ℚ) ^ (24 * N) < (2 : ℚ) ^ (24 * N + 1) := by
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℚ) < 2) (24 * N)]
  refine ⟨?_, ?_, ?_, (Nat.cast_ne_zero.mpr hC.ne'),
    (neg_le_neg hstrict.le).trans (abs_le.mp hmag).1, (abs_le.mp hmag).2.trans_lt hstrict, ?_⟩
  · intro q hq
    simp only [requestScalars, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lift zero (by omega)
    · exact lift one (by omega)
    · exact lift hscale' (by omega)
    · exact lift ha' (by omega)
    · exact lift (powH p) (by omega)
    · exact lift (powH p).inv (by omega)
    · exact lift haNorm (by omega)
    · exact lift hReq (by omega)
  · intro q hq
    simp only [replyScalars, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lift hy (by omega)
    · exact lift (powH b) (by omega)
    · exact lift hd (by omega)
    · exact lift hd' (by omega)
    · exact lift hu (by omega)
    · exact lift hv (by omega)
    · exact lift hsum (by omega)
    · exact lift hnormalize (by omega)
    · exact lift (powH s) (by omega)
    · exact lift hz le_rfl
    · exact lift hfloor le_rfl
  · intro j hj
    have hm : max b (max p s) ≤ 6 * N := max_le hb (max_le (by omega) (by omega))
    exact lift (powH j) (by omega)
  · change max 4 (3 + (24 * N + 1)) ≤ 4294967296 * N ^ 7
    exact max_le (by omega) (by omega)

theorem trial_formula_width {N C n L B H p s : ℕ} (hN : 0 < N)
    (hn : n ≤ N) (hL : L ≤ N) (hB : B ≤ N) (hH : H ≤ N) (hC : 0 < C)
    (hscale : C ≤ 2 ^ L) (hp : p ≤ B) (hs : s ≤ B)
    (a : GridNumerator n) (ha : ∀ i, (a i).natAbs ≤ 2 ^ (B + 1))
    (F : (Fin n → ℚ) → Fin n → ℚ) (hy : ∀ i, Height H (F (V5TrialDriver.trialInput C p a) i)) :
    (∀ i, ratBits (V5TrialDriver.trialInput C p a i) ≤ budget N) ∧
      ∀ i, ratBits ((V5TrialDriver.replyGrid F C (V5TrialDriver.biasBits n C) p s a i : ℤ) : ℚ) ≤ budget N := by
  have calcH i := rescale_safety hN hn hL hB hH hC hscale hp hs (a i) (ha i) _ (hy i)
  constructor
  · intro i
    apply (calcH i).request
    simp [requestScalars, V5TrialDriver.trialInput]
  · intro i
    apply (calcH i).reply
    simp [replyScalars, normalizeReply, V5TrialDriver.replyGrid]

theorem codec_width {B N W : ℕ} (hN : 0 < N) (hB : B ≤ N) (hw : budget N ≤ W) :
    V5NativeGridCodec.IntSafe (V5NativeGridCodec.WidthPredicate W) (2 ^ (B + 1)) ∧
      V5NativeGridCodec.EncodingBound B W := by
  have hp : N ≤ N ^ 7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1 ≤ 7 by decide)
  have h1 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN
  have h : 4 + B ≤ budget N := by change _ ≤ 4294967296 * N ^ 7; omega
  exact ⟨V5NativeGridCodec.intSafe_width (B + 1) W (by have := h.trans hw; omega),
    V5NativeGridCodec.encodingBound B W (h.trans hw)⟩

theorem bounded_callback {n B N W factor : ℕ} {R : V5NativeCallback.GridReply n} {row : Fragment}
    {L : V5NativeCallback.Layout} {ref : Memory ℚ} (hN : 0 < N) (hB : B ≤ N) (hw : budget N ≤ W)
    (layout : V5NativeGridCodec.CodecLayout L ref n B)
    (service : V5NativeGridCodec.RowService R row W L ref factor) (p s : ℕ) (a : GridNumerator n)
    (cube : unitCube (dyadicPoint p a)) (room : L.send + (dyadicQuery p s a).length ≤ ref.index 72)
    (fit : V5NativeGridCodec.Fits (2 ^ (B + 1)) (List.ofFn a)) (replyFit : ∀ i, (R p s a i).natAbs ≤ 2 ^ B)
    (m : Memory ℚ) (safe : V5NativeGridCodec.CodecSafe W m) (ctx : V5NativeCallback.Persistent L ref m)
    (ready : V5NativeCallback.Ready L m (dyadicQuery p s a)) :
    ∃ t, (V5NativeGridCodec.fragment row).Run (V5NativeGridCodec.WidthPredicate W) m
      (V5NativeGridCodec.charge B factor * (1 + (dyadicQuery p s a).length +
        (V5NativeCallback.response R p s a).length)) t ∧
      V5NativeCallback.Persistent L ref t ∧ t.index 22 = (V5NativeCallback.response R p s a).length ∧
      ScalarPacket t L.recv (V5NativeCallback.response R p s a) ∧
      ∀ i, 31 ≤ i → i % 2 = 1 → t.index i = m.index i := by
  obtain ⟨hI, hR⟩ := codec_width hN hB hw
  exact V5NativeGridCodec.bounded_body layout hI hR service p s a cube room fit replyFit m safe ctx ready

theorem lift_run {n m N B k : ℕ} (a b : V5ScalarEnvelope.Table n m) (A : Polynomial ℕ)
    {f : Fragment} {s t : Memory ℚ} (run : f.Run (fun q => ratBits q ≤ B) s k t)
    (hB : B ≤ budget N) (hN : N ≤ A.eval (V5ScalarEnvelope.inputSize a b)) :
    f.Run (fun q => ratBits q ≤ V5ScalarEnvelope.width (Q A) a b) s k t := by
  apply V5ScalarEnvelope.run_weaken run
  have hm : budget N ≤ V5ScalarEnvelope.width (trialTerm A) a b := by
    unfold V5ScalarEnvelope.width budget
    rw [budget_eval, budget]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
  exact hB.trans (hm.trans (V5ScalarEnvelope.withStages_domination a b (trialTerm A) 0).2.1)

end EF1FPO.V5ShortTrialEnvelope
