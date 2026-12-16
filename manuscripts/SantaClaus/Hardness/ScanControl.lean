import Algorithms.SC.Frame
import Algorithms.SC.Search
import Algorithms.SC.Sources

/-! Read the source size and perform one integer threshold test. Capping
at one more than the right-hand side is exact even if the binary variable
count exceeds any polynomial in the length of a failed trial. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

/-- The actual integer test, using the bit length of y. -/
def ScanPass (K N y m : ℕ) : Prop :=
  K * N^3 * (m+1) ≤ (Nat.log 2 y)^4

def packedCount (w : Word) : ℕ :=
  ((Finset.range w.length).filter fun i => 0 < (frameRest^[i] w).length).card

def cnfWeight (w : Word) := packedCount w +
  ∑ i ∈ Finset.range (packedCount w), packedCount (fieldAt w i)

def sourceCap (w : Word) (c : ℕ) : ℕ :=
  let a := fieldAt (w.drop 1) 0
  let b := fieldAt (w.drop 1) 1
  min (cappedNat a c +
    if w[0]?.getD false then cappedNat b c + 2 * cappedNat b c else cnfWeight b) c

def searchBody (w : Word) := w.drop (frameSize w + 1)

def scanTest (K : ℕ) (w : Word) : Prop :=
  let y := frameSize (frameBody w)
  let c := (Nat.log 2 y)^4 + 1
  ScanPass K (sourceCap (searchBody (frameBody w)) c) y (cappedNat (frameRest w) c)

def scanGate (K : ℕ) (w : Word) : Word :=
  if scanTest K w then frameBody w else []

-- uses: frameRest_pack
theorem packedCount_pack (ws : List Word) : packedCount (pack ws) = ws.length := by
  have enough : ws.length ≤ (pack ws).length := by
    induction ws with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      change xs.length + 1 ≤ (frame x ++ pack xs).length
      simp only [frame, List.length_append, List.length_replicate, List.length_cons]
      omega
  have rest (i : ℕ) : 0 < (frameRest^[i] (pack ws)).length ↔ i < ws.length := by
    clear enough
    induction i generalizing ws with
    | zero =>
      cases ws with
      | nil => simp [pack]
      | cons x xs =>
        change 0 < (frame x ++ pack xs).length ↔ 0 < xs.length + 1
        simp [frame]
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      cases ws with
      | nil => exact (ih []).trans (by simp)
      | cons x xs =>
        rw [frameRest_pack, List.length_cons, Nat.succ_lt_succ_iff]
        exact ih xs
  unfold packedCount
  rw [show (Finset.range (pack ws).length).filter (fun i =>
      0 < (frameRest^[i] (pack ws)).length) = Finset.range ws.length by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, rest]
    omega, Finset.card_range]

-- uses: frameRest_fp
theorem packedCount_fp : UnaryFn packedCount := by
  have n := UnaryFn.index.mem_FP
  have step (z : Word) (i : ℕ) (_ : i < (List.replicate (pairSnd z).length true).length) :
      (frameRest^[i+1] (pairFst z)).length ≤ (frameRest^[i] (pairFst z)).length + 0 := by
    rw [Function.iterate_succ_apply']
    simp only [frameRest, List.length_drop]
    omega
  have it := iterate_mem_FP_of_step_le frameRest_fp Cobham.fstBlock_mem_FP n 0 step
  apply ((UnaryFn.length id_mem_FP).count (FPPred.lt (UnaryFn.const 0)
    (UnaryFn.length it))).of_eq
  intro w
  simp only [packedCount, id_eq, pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: packedCount_pack frameBody_pack frameRest_pack
theorem cnfWeight_pack (ws : List (List Word)) :
    cnfWeight (pack (ws.map pack)) = ws.length + (ws.map List.length).sum := by
  unfold cnfWeight
  rw [packedCount_pack, List.length_map]
  congr 1
  induction ws with
  | nil => simp
  | cons b ws ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.map_cons, List.sum_cons]
    have first : fieldAt (pack (pack b :: ws.map pack)) 0 = pack b := frameBody_pack _ _
    have next (i : ℕ) :
        fieldAt (pack (pack b :: ws.map pack)) (i+1) = fieldAt (pack (ws.map pack)) i := by
      rw [fieldAt, Function.iterate_succ_apply, frameRest_pack]
      rfl
    simp only [first, next, packedCount_pack, ih, Nat.add_comm]

-- uses: packedCount_fp fieldAt_fp
theorem cnfWeight_fp : UnaryFn cnfWeight := by
  have body := packedCount_fp.comp (fieldAt_fp Cobham.fstBlock_mem_FP UnaryFn.index)
  apply (packedCount_fp.add (packedCount_fp.sum body)).of_eq
  intro w
  simp only [cnfWeight, pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: cnfWeight_pack fieldAt_pack
theorem sourceCap_sat (s : SATInput) (c : ℕ) : sourceCap (satBits s) c = min (satSize s) c := by
  have head (b : Bool) (v : ℕ) (u : Word) (ws : List Word) :
      sourceCap (b :: pack (natBits v :: u :: ws)) c =
      min (min v c + if b then cappedNat u c + 2 * cappedNat u c else cnfWeight u) c := by
    unfold sourceCap
    simp only [List.drop_one, List.tail_cons, List.getElem?_cons_zero, Option.getD_some]
    rw [fieldAt_pack _ 0 (by simp), fieldAt_pack _ 1 (by simp)]
    simp [cappedNat, natBits, Nat.fromBitsLE_bits]
  cases s with
  | cnf v cs =>
    let literal (l : Fin v × Bool) : Word := l.2 :: natBits l.1.val
    have h := cnfWeight_pack (cs.map fun d => d.map literal)
    simp only [List.length_map, List.map_map, Function.comp_def] at h
    rw [satBits, head, satSize]
    change min (min v c + cnfWeight (pack (cs.map fun d => pack (d.map literal)))) c = _
    rw [h]
    change min (min v c + (cs.length + (cs.map List.length).sum)) c = _
    omega
  | circuit v g gates o =>
    rw [satBits, head, satSize]
    simp only [↓reduceIte, cappedNat, natBits, Nat.fromBitsLE_bits]
    omega

-- uses: cnfWeight_fp cappedNat_fp fieldAt_fp
theorem sourceCap_fp {f : Word → Word} {g : Word → ℕ} (hf : f ∈ FP) (hg : UnaryFn g) :
    UnaryFn (fun z => sourceCap (f z) (g z)) := by
  have rest := drop_mem_FP hf (UnaryFn.const 1)
  have a := cappedNat_fp (fieldAt_fp rest (UnaryFn.const 0)) hg
  have b := fieldAt_fp rest (UnaryFn.const 1)
  have g' := cappedNat_fp b hg
  have tail := UnaryFn.ite (FPPred.getBit hf (UnaryFn.const 0))
    (g'.add ((UnaryFn.const 2).mul g')) (cnfWeight_fp.comp b)
  exact (a.add tail).min hg

-- uses:
theorem scanPass_cap {K : ℕ} (hK : 1 ≤ K) (N y m : ℕ) :
    let c := (Nat.log 2 y)^4 + 1
    ScanPass K (min N c) y (min m c) ↔ ScanPass K N y m := by
  let c := (Nat.log 2 y)^4 + 1
  change K * min N c ^ 3 * (min m c + 1) ≤ (Nat.log 2 y)^4 ↔
    K * N^3 * (m+1) ≤ (Nat.log 2 y)^4
  constructor
  · intro h
    have hN : min N c < c := by
      have le := calc
        min N c ≤ min N c ^ 3 := Nat.le_self_pow (by decide) _
        _ ≤ K * min N c ^ 3 := Nat.le_mul_of_pos_left _ hK
        _ ≤ K * min N c ^ 3 * (min m c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        _ ≤ (Nat.log 2 y)^4 := h
      exact Nat.lt_succ_of_le le
    have hN' : N ≤ c := by omega
    rw [min_eq_left hN'] at h
    by_cases hzero : N = 0
    · simp [hzero]
    have hm := (Nat.le_mul_of_pos_left (min m c + 1)
      (show 0 < K * N^3 by positivity)).trans h
    rw [min_eq_left (show m ≤ c by unfold c at *; omega)] at h
    exact h
  · intro h
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (min_le_left N c) 3)) (Nat.succ_le_succ (min_le_left m c))) h

-- uses:
theorem searchBody_fp : searchBody ∈ FP := by
  exact drop_mem_FP id_mem_FP ((UnaryFn.leadingTrueLength id_mem_FP).add (UnaryFn.const 1))

-- uses:
theorem searchBody_input (x : Word) (y : ℕ) :
    frameSize (searchInput x y) = y ∧ searchBody (searchInput x y) = x := by
  have len : frameSize (searchInput x y) = y := by
    unfold frameSize searchInput
    rw [List.takeWhile_append_of_pos (by simp)]
    simp
  refine ⟨len, ?_⟩
  unfold searchBody
  rw [len, searchInput, ← List.drop_drop, List.drop_left' (by simp)]
  simp

-- uses: searchBody_input
theorem frame_split (x y : Word) :
    frameBody (frame x ++ y) = x ∧ frameRest (frame x ++ y) = y := by
  have e : frame x ++ y = searchInput (x ++ y) x.length := by simp [searchInput, frame]
  rw [e]
  obtain ⟨hlen, hbody⟩ := searchBody_input (x ++ y) x.length
  change (searchBody _).take (frameSize _) = x ∧ (searchBody _).drop (frameSize _) = y
  rw [hlen, hbody]
  simp

-- uses: searchBody_fp frameBody_fp frameRest_fp sourceCap_fp cappedNat_fp
theorem scanGate_fp (K : ℕ) : scanGate K ∈ FP := by
  have y := UnaryFn.leadingTrueLength frameBody_fp
  have r := ((UnaryFn.const 2).log y).pow_const 4
  have cap := r.add (UnaryFn.const 1)
  have size := sourceCap_fp (mem_FP_comp frameBody_fp searchBody_fp) cap
  have m := cappedNat_fp frameRest_fp cap
  have test : FPPred (scanTest K) := FPPred.le
    (((UnaryFn.const K).mul (size.pow_const 3)).mul (m.add (UnaryFn.const 1))) r
  exact test.ite_mem_FP frameBody_fp (constFn_mem_FP [])

-- uses: frame_split searchBody_input scanPass_cap sourceCap_sat
theorem scanGate_spec {K : ℕ} (hK : 1 ≤ K) (s : SATInput) (y m : ℕ) :
    let x := searchInput (satBits s) y
    scanGate K (frame x ++ natBits m) = if ScanPass K (satSize s) y m then x else [] := by
  let x := searchInput (satBits s) y
  obtain ⟨hbody, hrest⟩ := frame_split x (natBits m)
  obtain ⟨hy, hx⟩ := searchBody_input (satBits s) y
  change scanGate K (frame x ++ natBits m) = _
  have test : scanTest K (frame x ++ natBits m) ↔ ScanPass K (satSize s) y m := by
    unfold scanTest
    rw [hbody, hrest]
    change ScanPass K (sourceCap (searchBody x) _) (frameSize x) _ ↔ _
    simp only [x, hy, hx, sourceCap_sat, cappedNat, natBits, Nat.fromBitsLE_bits]
    exact scanPass_cap hK (satSize s) y m
  simp only [scanGate, test, hbody, x]

end SantaClaus
