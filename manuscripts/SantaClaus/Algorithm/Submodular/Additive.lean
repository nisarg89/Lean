import SantaClaus.Algorithm.Submodular.Uniform
import SantaClaus.Appendix.SlotWords
import SantaClaus.Hardness.ScanControl
import Algorithms.SC.Scale
import Algorithms.SC.SupportPermutation

/-! Compile exact subset summation into the same value-query algorithm. -/
noncomputable section
namespace SantaClaus.Submodular

open Complexity SlotWords FairDivision.Optimization.UniformLaxProgramFP

def answerInput (I : Inst) (i : Fin I.n) (S : Finset (Fin I.m)) : Word :=
  pack [encode I, valuePacket i S]

private def answerMask (w : Word) : Word := fieldAt (fieldAt w 1) 1

private def answerRows (w : Word) : Word := fieldAt (fieldAt w 0) 2

private def answerAgentRow (w : Word) : Word :=
  fieldAt (answerRows w) (cappedNat (fieldAt (fieldAt w 1) 0) (answerRows w).length)

private def answerEntry (w : Word) : Word :=
  if (answerMask (pairFst w))[(pairSnd w).length]?.getD false then
    fieldAt (answerAgentRow (pairFst w)) (pairSnd w).length
  else ratBits 0

private theorem answerMask_fp : answerMask ∈ FP :=
  fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 1)) (UnaryFn.const 1)

set_option maxHeartbeats 850000 in
private theorem answerEntry_fp : answerEntry ∈ FP := by
  have hrows : answerRows ∈ FP :=
    fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 0)) (UnaryFn.const 2)
  have hi := cappedNat_fp (fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 1)) (UnaryFn.const 0))
    (UnaryFn.length hrows)
  have hrow : answerAgentRow ∈ FP := fieldAt_fp hrows hi
  have hRowAt : (fun w => answerAgentRow (pairFst w)) ∈ FP :=
    mem_FP_comp (f := pairFst) (g := answerAgentRow) Cobham.fstBlock_mem_FP hrow
  have hcell : (fun w => fieldAt (answerAgentRow (pairFst w)) (pairSnd w).length) ∈ FP :=
    fieldAt_fp hRowAt UnaryFn.index
  exact (FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP answerMask_fp) UnaryFn.index).ite_mem_FP
    hcell (constFn_mem_FP (ratBits 0))

private theorem answerMask_exact (I : Inst) (i : Fin I.n) (S : Finset (Fin I.m)) :
    answerMask (answerInput I i S) = List.ofFn (fun g : Fin I.m => decide (g ∈ S)) := by
  simp [answerMask, answerInput, valuePacket, fieldAt_pack]

private theorem answerAgentRow_exact (I : Inst) (i : Fin I.n) (S : Finset (Fin I.m)) :
    answerAgentRow (answerInput I i S) = tab (fun g : Fin I.m => ratBits (I.v i g)) := by
  let row (j : Fin I.n) := tab (fun g : Fin I.m => ratBits (I.v j g))
  have hf : answerRows (answerInput I i S) = tab row := by
    simp [answerRows, answerInput, encode, row, fieldAt_pack]
  have hindex : fieldAt (fieldAt (answerInput I i S) 1) 0 = natBits i.val := by
    simp [answerInput, valuePacket, fieldAt_pack]
  have hcap : i.val ≤ (tab row).length := i.isLt.le.trans (table_width _)
  rw [answerAgentRow, hf, hindex, cappedNat_bits hcap, fieldAt_tab]

-- uses: valueOracle_reply
set_option maxHeartbeats 850000 in
theorem exactTableAnswer :
    ∃ answer : Word → Word, answer ∈ Complexity.FP ∧
      ∀ (I : Inst) (i : Fin I.n) (S : Finset (Fin I.m)),
        valueOracle (ofAdditive I) (valuePacket i S) = some (answer (answerInput I i S)) := by
  let count (w : Word) := (answerMask w).length
  refine ⟨sumWords count answerEntry, sumWords_fp (UnaryFn.length answerMask_fp) answerEntry_fp, ?_⟩
  intro I i S
  let input := answerInput I i S
  have hcount : count input = I.m := by simp [count, input, answerMask_exact]
  have hEntry (j : Fin I.m) :
      answerEntry (child input j.val) = ratBits (if j ∈ S then I.v i j else 0) := by
    have hmask := answerMask_exact I i S
    have hj : j.val < (answerMask input).length := by simpa only [← hcount] using j.isLt
    have hbit : (answerMask input)[j.val]?.getD false = decide (j ∈ S) := by
      rw [List.getElem?_eq_getElem hj]
      simp [input, hmask]
    simp only [answerEntry, child, pairFst_pair, pairSnd_pair, List.length_replicate, hbit,
      input, answerAgentRow_exact, fieldAt_tab, decide_eq_true_eq]
    split <;> rfl
  refine (valueOracle_reply (ofAdditive I) i S).trans (congrArg some ?_)
  change ratBits (∑ j ∈ S, I.v i j) = sumWords count answerEntry input
  rw [sumWords_exact count answerEntry input _ hcount hEntry]
  have hfilter : Finset.univ.filter (fun j : Fin I.m => j ∈ S) = S := by
    ext j
    simp
  have hsum := Finset.sum_filter (s := (Finset.univ : Finset (Fin I.m)))
    (fun j => j ∈ S) (I.v i)
  rw [hfilter] at hsum
  exact congrArg ratBits hsum

private inductive TableScanPhase where
  | header | first | second | bounded | unrestricted
  deriving DecidableEq

private instance : Fintype TableScanPhase :=
  ⟨{.header, .first, .second, .bounded, .unrestricted}, by intro x; cases x <;> simp⟩

private def tableScanStore {α : Type} (input count : α) : Bool → α
  | false => input
  | true => count

/-- The second payload bit determines whether the suffix must be copied. -/
private def tableScan : FiniteProgram TableScanPhase Bool where
  start := .header
  input := false
  step q top := match top false with
    | none => (none, tableScanStore .keep .keep, none)
    | some b => match q with
      | .header => if b then (some .header, tableScanStore .pop (.push true), some b)
          else (some .first, tableScanStore .pop .keep, some b)
      | .first => (some .second, tableScanStore .pop .pop, some b)
      | .second => (some (if b then .unrestricted else .bounded), tableScanStore .pop .pop, some b)
      | .bounded => match top true with
        | some _ => (some .bounded, tableScanStore .pop .pop, some b)
        | none => (none, tableScanStore .keep .keep, none)
      | .unrestricted => (some .unrestricted, tableScanStore .pop .keep, some b)

private theorem tableScan_bounded (x suffix r : Word) :
    tableScan.Done (some .bounded) (tableScanStore (x ++ suffix) (List.replicate x.length true)) r
      (r.reverse ++ x) (x.length + 1) := by
  induction x generalizing r with
  | nil =>
    cases suffix <;> exact .step (.halt (by simp [FiniteProgram.transition, tableScan, tableScanStore]))
  | cons a x ih =>
    apply FiniteProgram.Done.step
    have h := ih (a :: r)
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h
    convert h using 1
    all_goals try rfl
    · funext k
      cases k <;> simp [FiniteProgram.transition, tableScan, tableScanStore, StackAction.apply,
        List.replicate_succ]

private theorem tableScan_unrestricted (x count r : Word) :
    tableScan.Done (some .unrestricted) (tableScanStore x count) r
      (r.reverse ++ x) (x.length + 1) := by
  induction x generalizing r with
  | nil => exact .step (.halt (by simp [FiniteProgram.transition, tableScan, tableScanStore]))
  | cons a x ih =>
    apply FiniteProgram.Done.step
    have h := ih (a :: r)
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h
    convert h using 1
    all_goals try rfl
    · funext k
      cases k <;> simp [FiniteProgram.transition, tableScan, tableScanStore, StackAction.apply]

private theorem tableScan_header {u r output : Word} {t k : ℕ} (n : ℕ)
    (h : tableScan.Done (some .first) (tableScanStore u (List.replicate (k + n) true))
      (false :: (List.replicate n true ++ r)) output t) :
    tableScan.Done (some .header) (tableScanStore (List.replicate n true ++ false :: u)
      (List.replicate k true)) r output (t + 1 + n) := by
  induction n generalizing k r with
  | zero =>
    apply FiniteProgram.Done.step
    convert h using 1
    all_goals try rfl
    funext j
    cases j <;> rfl
  | succ n ih =>
    rw [List.replicate_succ]
    apply FiniteProgram.Done.step
    have h' := ih (k := k + 1) (r := true :: r) (by
      rw [show k + 1 + n = k + (n + 1) by omega]
      simpa only [List.replicate_succ' (n := n), List.append_assoc, List.singleton_append] using h)
    convert h' using 1
    all_goals try rfl
    funext j
    cases j <;> rfl

private theorem tableScan_runs (a flag : Bool) (body suffix : Word) :
    let x := a :: flag :: body
    Runs tableScan.compile (frame x ++ suffix) (frame x ++ if flag then suffix else [])
      (2 * (x.length : ℝ) + 2 + if flag then suffix.length else 0) := by
  let x := a :: flag :: body
  let header := List.replicate x.length true
  let revHeader := false :: header
  let times := body.length + 1 + (if flag then suffix.length else 0)
  have hlast : tableScan.Done (some (if flag then .unrestricted else .bounded))
      (tableScanStore (body ++ suffix) (List.replicate body.length true))
      (flag :: a :: revHeader) (frame x ++ if flag then suffix else []) times := by
    cases flag with
    | false =>
      simpa [x, frame, revHeader, header, times, List.append_assoc] using
        tableScan_bounded body suffix (false :: a :: revHeader)
    | true =>
      simpa [x, frame, revHeader, header, times, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using
        tableScan_unrestricted (body ++ suffix) (List.replicate body.length true) (true :: a :: revHeader)
  have hfirst : tableScan.Done (some .first)
      (tableScanStore (x ++ suffix) (List.replicate x.length true)) revHeader
      (frame x ++ if flag then suffix else []) (times + 1 + 1) := by
    apply FiniteProgram.Done.step
    apply FiniteProgram.Done.step
    cases flag <;> convert hlast using 1 <;> try rfl
    all_goals
      funext k
      cases k <;> simp [FiniteProgram.transition, tableScan, tableScanStore, StackAction.apply, x,
        List.replicate_succ]
  have hready := tableScan_header (k := 0) (r := []) x.length
    (by simpa [revHeader, header] using hfirst)
  apply Runs.mono (t := ((times + 1 + 1 + 1 + x.length : ℕ) : ℝ))
  · apply tableScan.runs
    convert hready using 1
    all_goals try rfl
    funext j
    cases j <;> simp [tableScan, tableScanStore, frame, x, List.append_assoc]
  · dsimp only [times, x]
    cases flag <;> simp <;> linarith

private theorem tablePayload (I : Inst) : ∃ body, encode I = true :: decide (I.n ≠ 1) :: body := by
  let rows := tab fun i : Fin I.n => tab fun g : Fin I.m => ratBits (I.v i g)
  by_cases hn : I.n = 1
  · have hbit : natBits I.n = [true] := by rw [hn]; decide
    refine ⟨true :: pack [natBits I.m, rows], ?_⟩
    change frame (natBits I.n) ++ pack [natBits I.m, rows] = _
    rw [hbit]
    simp [hn, frame]
  · have hlen : 2 ≤ (natBits I.n).length := by
      by_contra! h
      have h' : I.n.size ≤ 1 := by simpa [natBits, Nat.size_eq_bits_len] using h
      have hsmall : I.n < 2 := by simpa using Nat.size_le.mp h'
      have hn₀ := I.hn
      omega
    let k := (natBits I.n).length - 2
    refine ⟨(List.replicate k true ++ false :: natBits I.n) ++ pack [natBits I.m, rows], ?_⟩
    change frame (natBits I.n) ++ pack [natBits I.m, rows] = _
    have hk : (natBits I.n).length = k + 1 + 1 := by dsimp [k]; omega
    rw [frame, hk, List.replicate_succ, List.replicate_succ]
    simp [hn]

private def tableSuffix (I : Inst) (c : Clause) : Word :=
  if I.n = 1 then [] else pack c.mode.fields

private def scannedInput (I : Inst) (c : Clause) : Word := frame (encode I) ++ tableSuffix I c

private def scannedPublic (I : Inst) (c : Clause) : Word := pack [natBits I.n, natBits I.m] ++ tableSuffix I c

private theorem scanInput_runs (I : Inst) (c : Clause) :
    Runs tableScan.compile (tableInput I c.mode) (scannedInput I c)
      (2 * (bits I : ℝ) + 2 + (tableSuffix I c).length) := by
  obtain ⟨body, hbody⟩ := tablePayload I
  change Runs tableScan.compile (frame (encode I) ++ pack c.mode.fields)
    (frame (encode I) ++ tableSuffix I c) (2 * ((encode I).length : ℝ) + 2 + (tableSuffix I c).length)
  rw [hbody]
  by_cases hn : I.n = 1 <;>
    simpa [tableSuffix, hn] using tableScan_runs true (decide (I.n ≠ 1)) body (pack c.mode.fields)

private def tablePrepare (w : Word) : Word :=
  pack [frameBody w, pack [fieldAt (frameBody w) 0, fieldAt (frameBody w) 1] ++ frameRest w]

private theorem tablePrepare_fp : tablePrepare ∈ FP := by
  have hheader : (fun w => pack [fieldAt (frameBody w) 0, fieldAt (frameBody w) 1]) ∈ FP := by
    simpa [pack] using Cobham.appendFn_mem_FP (frame_fp (fieldAt_fp frameBody_fp (UnaryFn.const 0)))
      (frame_fp (fieldAt_fp frameBody_fp (UnaryFn.const 1)))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp frameBody_fp)
    (frame_fp (Cobham.appendFn_mem_FP hheader frameRest_fp))) ?_
  intro w
  simp [tablePrepare, pack, List.append_assoc]

private theorem tablePrepare_exact (I : Inst) (c : Clause) :
    tablePrepare (scannedInput I c) = pack [encode I, scannedPublic I c] := by
  rw [tablePrepare, scannedInput, (frame_split _ _).1, (frame_split _ _).2]
  simp [encode, scannedPublic, fieldAt_pack]

private theorem clauseExponent (c : Clause) (C n : ℕ) :
    c.exponent C n = (C : ℝ) * c.exponent 1 n := by
  cases c <;> simp [Clause.exponent] <;> ring

private theorem clauseExponent_nonneg (I : Inst) {c : Clause} (h : c.valid) :
    0 ≤ c.exponent 1 I.n := by
  cases c with
  | uniform b => simp [Clause.exponent]
  | fixed ε =>
    have hε : 0 < ε := h.1
    simp [Clause.exponent, hε.le]
  | quasi =>
    have hlog : 0 ≤ lg (2 * (I.n : ℝ)) := zero_le_one.trans (roundsLog_bounds I.hn).1
    exact div_nonneg (by simpa [Clause.exponent] using hlog)
      (zero_le_one.trans (le_max_left _ _))

private theorem natBits_bound (n : ℕ) : (natBits n).length ≤ n := by
  rw [natBits, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem suffix_size (I : Inst) (c : Clause) (hc : c.valid) :
    ((tableSuffix I c).length : ℝ) ≤ 8 * (I.n : ℝ) ^ c.exponent 1 I.n := by
  have hn : (1 : ℝ) ≤ I.n := by exact_mod_cast I.hn
  have hr : (1 : ℝ) ≤ (I.n : ℝ) ^ c.exponent 1 I.n :=
    Real.one_le_rpow hn (clauseExponent_nonneg I hc)
  by_cases hs : I.n = 1
  · simp [tableSuffix, hs]
  have hn2 : (2 : ℝ) ≤ I.n := by exact_mod_cast (show 2 ≤ I.n by have := I.hn; omega)
  have hmode (b : ℕ) : ((pack (Mode.depth b).fields).length : ℝ) ≤ 2 * (b : ℝ) + 4 := by
    simp [Mode.fields, pack, frame]
    linarith [show ((natBits b).length : ℝ) ≤ b by exact_mod_cast natBits_bound b]
  cases c with
  | uniform b =>
    have hb : (b : ℝ) ≤ (I.n : ℝ) ^ (b : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
        _ ≤ (I.n : ℝ) ^ (b : ℝ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow (by norm_num) hn2 (by positivity)
    simp only [tableSuffix, hs, ite_false, Clause.mode, Clause.exponent, Nat.cast_one, one_mul] at *
    exact (hmode b).trans (by linarith)
  | fixed ε =>
    have hε : 0 < ε := hc.1
    let b := ⌈1 / ε⌉₊
    have hb : (b : ℝ) ≤ 1 / ε + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ε)).le
    have hpow : (b : ℝ) ≤ 2 * (I.n : ℝ) ^ (1 / ε) := by
      calc
        _ ≤ (2 : ℝ) ^ b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
        _ = (2 : ℝ) ^ (b : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (1 / ε + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
        _ = 2 * (2 : ℝ) ^ (1 / ε) := by rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
        _ ≤ 2 * (I.n : ℝ) ^ (1 / ε) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hn2 (by positivity)) (by norm_num)
    have hr' : 1 ≤ (I.n : ℝ) ^ (1 / ε) := by simpa [Clause.exponent] using hr
    simpa [tableSuffix, hs, Clause.mode, Clause.exponent, b] using (hmode b).trans
      (show 2 * (b : ℝ) + 4 ≤ 8 * (I.n : ℝ) ^ (1 / ε) by linarith)
  | quasi =>
    have hw : ((tableSuffix I Clause.quasi).length : ℝ) = 3 := by
      simp [tableSuffix, hs, Clause.mode, Mode.fields, pack, frame]
    rw [hw]
    linarith

private def additiveScale (I : Inst) (c : Clause) : ℝ :=
  (I.n : ℝ) ^ c.exponent 1 I.n * (bits I + 1 : ℝ)

private theorem additiveScale_lowers (I : Inst) {c : Clause} (hc : c.valid) :
    (1 : ℝ) ≤ additiveScale I c ∧ (bits I : ℝ) + 1 ≤ additiveScale I c ∧
      (I.n : ℝ) ^ c.exponent 1 I.n ≤ additiveScale I c := by
  have hbits : 1 ≤ (bits I : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (bits I)]
  have hbase : 1 ≤ (I.n : ℝ) ^ c.exponent 1 I.n :=
    Real.one_le_rpow (by exact_mod_cast I.hn) (clauseExponent_nonneg I hc)
  have hB := le_mul_of_one_le_left (zero_le_one.trans hbits) hbase
  exact ⟨hbits.trans hB, hB, le_mul_of_one_le_right (zero_le_one.trans hbase) hbits⟩

private theorem additiveResource (I : Inst) (c : Clause) (h : c.valid) (C d : ℕ) :
    c.bound C d I.n (I.m + (ofAdditive I).B) ≤
      ((C * 26 ^ d : ℕ) : ℝ) * additiveScale I c ^ (C + 2 * d) := by
  obtain ⟨hL, hB, hN⟩ := additiveScale_lowers I h
  have hm : (I.m : ℝ) ≤ (bits I : ℝ) + 1 := by exact_mod_cast (Capped.dimensions I).1
  have hbits : 1 ≤ (bits I : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (bits I)]
  have hsize : ((I.m + (ofAdditive I).B : ℕ) : ℝ) + 1 ≤ 26 * additiveScale I c ^ 2 := by
    have hsq : ((bits I : ℝ) + 1) ^ 2 ≤ additiveScale I c ^ 2 := pow_le_pow_left₀ (by positivity) hB _
    change (((I.m + 24 * (bits I + 1) ^ 2 : ℕ) : ℝ)) + 1 ≤ _
    push_cast
    nlinarith
  have hpow : (I.n : ℝ) ^ c.exponent C I.n = ((I.n : ℝ) ^ c.exponent 1 I.n) ^ C := by
    rw [clauseExponent, ← Real.rpow_mul_natCast (by positivity), mul_comm]
  rw [Clause.bound, hpow]
  calc
    _ ≤ (C : ℝ) * additiveScale I c ^ C * (26 * additiveScale I c ^ 2) ^ d := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN C) (by positivity)
      · exact pow_le_pow_left₀ (by positivity) hsize d
      · positivity
      · positivity
    _ = _ := by push_cast; rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem answerRuns (answer : Word → Word) (A : Machine) (C d : ℕ)
    (hA : ∀ x : Word, Runs A x (answer x) ((C : ℝ) * (x.length + 1 : ℝ) ^ d))
    (hanswer : ∀ (I : Inst) (i : Fin I.n) (S : Finset (Fin I.m)),
      valueOracle (ofAdditive I) (valuePacket i S) = some (answer (answerInput I i S)))
    (I : Inst) (packet reply : Word) (h : valueOracle (ofAdditive I) packet = some reply) :
    Runs A (pack [encode I, packet]) reply
      (((C * 3 ^ d : ℕ) : ℝ) * ((encode I).length + packet.length + 1 : ℝ) ^ d) := by
  have hex : ∃ p : Fin I.n × Finset (Fin I.m), valuePacket p.1 p.2 = packet := by
    by_contra hcontra
    have hnone : valueOracle (ofAdditive I) packet = none := dite_eq_right hcontra
    rw [hnone] at h
    contradiction
  obtain ⟨⟨i, S⟩, hp⟩ := hex
  have hr : answer (pack [encode I, packet]) = reply := by
    rw [← hp] at h ⊢
    exact Option.some.inj ((hanswer I i S).symm.trans h)
  rw [← hr]
  apply (hA _).mono
  have hlen : ((pack [encode I, packet]).length : ℝ) + 1 ≤
      3 * ((encode I).length + packet.length + 1 : ℝ) := by
    simp [pack, frame]
    linarith [Nat.cast_nonneg (α := ℝ) (encode I).length, Nat.cast_nonneg (α := ℝ) packet.length]
  push_cast
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlen d) (by positivity)

set_option maxHeartbeats 3300000 in
/-- The compiler uses the fast initial table prefix at a single agent. -/
-- uses: exactTableAnswer
theorem simulateTable (P : OracleProgram) (C d : ℕ)
    (hu : Uniform P C d) (hf : Fixed P C d) (hq : Quasi P C d)
    (hfast : SingleAgentFast P C d) :
    ∃ (M : Machine) (C' d' : ℕ), 0 < C' ∧ TableSimulation P M C' d' := by
  obtain ⟨answer, hfp, hanswer⟩ := exactTableAnswer
  obtain ⟨A, B, b, hA⟩ := runs_of_fp hfp
  obtain ⟨Search, S, s, hSearch⟩ := OracleProgram.compileTable P A (B * 3 ^ b) b
  let X := { x : Inst × Clause // x.2.valid }
  let inst (x : X) := x.val.1
  let clause (x : X) := x.val.2
  let T : Scale X := ⟨fun x => additiveScale (inst x) (clause x),
    fun x => (additiveScale_lowers (inst x) x.property).1⟩
  let source (x : X) := tableInput (inst x) (clause x).mode
  let scanned (x : X) := scannedInput (inst x) (clause x)
  let publicWord (x : X) := scannedPublic (inst x) (clause x)
  let prepared (x : X) := pack [encode (inst x), publicWord x]
  let scanTime (x : X) := 2 * (bits (inst x) : ℝ) + 2 + (tableSuffix (inst x) (clause x)).length
  have hscanTime : T.Small scanTime := by
    refine ⟨10, 1, fun x => ?_⟩
    have hs := suffix_size (inst x) (clause x) x.property
    obtain ⟨_, hb, hn⟩ := additiveScale_lowers (inst x) x.property
    dsimp only [scanTime, T]
    simp only [Nat.cast_ofNat, pow_one]
    linarith
  obtain ⟨Normalize, J, j, hNormalize⟩ := runs_of_fp tablePrepare_fp
  let Prep := compose tableScan.compile Normalize
  let scanSize (x : X) := ((scanned x).length : ℝ)
  let normalizeTime (x : X) := (J : ℝ) * (scanSize x + 1) ^ j
  let preTime (x : X) := scanTime x + scanSize x + 1 + normalizeTime x
  have hscan (x : X) : Runs tableScan.compile (source x) (scanned x) (scanTime x) :=
    scanInput_runs (inst x) (clause x)
  have hscanSize : T.Small scanSize := hscanTime.mono (fun x => (hscan x).length_le)
  have hnormalTime : T.Small normalizeTime := hscanSize.poly (fun _ => by dsimp [scanSize]; positivity) J j
  have hpreTime : T.Small preTime := by
    simpa only [Nat.cast_one] using ((hscanTime.add hscanSize).add (T.const 1)).add hnormalTime
  have hPrep (x : X) : Runs Prep (source x) (prepared x) (preTime x) := by
    have hnorm := hNormalize (scanned x)
    have hword : tablePrepare (scanned x) = prepared x := tablePrepare_exact (inst x) (clause x)
    rw [hword] at hnorm
    exact (hscan x).comp hnorm
  have hpreWidth : T.Small (fun x => (prepared x).length) := hpreTime.mono (fun x => (hPrep x).length_le)
  have hpublic : T.Small (fun x => (publicWord x).length) := hpreWidth.mono fun x => by
    have h : (publicWord x).length ≤ (prepared x).length := by simp [prepared, pack, frame]; omega
    exact_mod_cast h
  have hbits : T.Small (fun x => (bits (inst x) : ℝ)) := T.self.mono fun x => by
    have h := (additiveScale_lowers (inst x) x.property).2.1
    dsimp only [T]
    linarith
  have hgoods : T.Small (fun x => ((inst x).m : ℝ)) := T.self.mono fun x =>
    (by exact_mod_cast (Capped.dimensions (inst x)).1 : ((inst x).m : ℝ) ≤ (bits (inst x) : ℝ) + 1).trans
      (additiveScale_lowers (inst x) x.property).2.1
  let regular (x : X) := (clause x).bound C d (inst x).n ((inst x).m + (ofAdditive (inst x)).B)
  let single (x : X) := (C : ℝ) * (((inst x).m : ℝ) + 1) ^ d
  let runTime (x : X) := regular x + single x
  have hregular : T.Small regular := ⟨C * 26 ^ d, C + 2 * d, fun x =>
    additiveResource (inst x) (clause x) x.property C d⟩
  have hsingle : T.Small single := hgoods.poly (fun _ => by positivity) C d
  have hrunTime : T.Small runTime := hregular.add hsingle
  have hregNon (x : X) : 0 ≤ regular x := by dsimp [regular, Clause.bound]; positivity
  have hsNon (x : X) : 0 ≤ single x := by dsimp [single]; positivity
  let modelTime (x : X) := (S : ℝ) * (runTime x + bits (inst x) + (publicWord x).length + 1) ^ s
  have hmodelTime : T.Small modelTime := ((hrunTime.add hbits).add hpublic).poly
    (fun x => add_nonneg (add_nonneg (add_nonneg (hregNon x) (hsNon x)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) S s
  obtain ⟨K, e, hK⟩ := ((hpreTime.add hpreWidth).add (T.const 1)).add hmodelTime
  let C' := C + K + e + 1
  let d' := d + e
  refine ⟨compose Prep Search, C', d', by dsimp [C']; omega, ?_⟩
  intro I c hc
  let x : X := ⟨(I, c), hc⟩
  have hcC : (C : ℝ) ≤ C' := by exact_mod_cast (show C ≤ C' by dsimp [C']; omega)
  have hcK : (K : ℝ) ≤ C' := by exact_mod_cast (show K ≤ C' by dsimp [C']; omega)
  have hcE : (e : ℝ) ≤ C' := by exact_mod_cast (show e ≤ C' by dsimp [C']; omega)
  have hn : (1 : ℝ) ≤ I.n := by exact_mod_cast I.hn
  have hre := clauseExponent_nonneg I hc
  have hexP : c.exponent C I.n ≤ c.exponent C' I.n := by
    rw [clauseExponent c C, clauseExponent c C']
    exact mul_le_mul_of_nonneg_right hcC hre
  have expe : c.exponent e I.n ≤ c.exponent C' I.n := by
    rw [clauseExponent c e, clauseExponent c C']
    exact mul_le_mul_of_nonneg_right hcE hre
  have bound (size : ℕ) : c.bound C d I.n size ≤ c.bound C' d' I.n size := by
    unfold Clause.bound
    apply mul_le_mul
    · exact mul_le_mul hcC (Real.rpow_le_rpow_of_exponent_le hn hexP) (by positivity) (by positivity)
    · exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) size]) (Nat.le_add_right _ _)
    · positivity
    · positivity
  have factor : c.factor C I.n ≤ c.factor C' I.n := by
    have hg : 0 ≤ lg I.n := Real.logb_nonneg (by norm_num) hn
    have htwo : 0 ≤ lg (2 * (I.n : ℝ)) := zero_le_one.trans (roundsLog_bounds I.hn).1
    cases c with
    | uniform b => exact mul_le_mul_of_nonneg_right hcC (by positivity)
    | fixed ε =>
      have hp : 0 < ε := hc.1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcC (by positivity)) (by positivity)
    | quasi => exact mul_le_mul_of_nonneg_right hcC (by positivity)
  have approximation : c.oracleGuarantee P C d := by
    cases c with
    | uniform b => exact hu b hc
    | fixed ε => exact hf ε hc.1 hc.2
    | quasi => exact hq
  obtain ⟨a, q, hq, horacle, hvalue⟩ := approximation (ofAdditive I)
  change Alloc I at a
  rw [ofAdditive_out] at horacle
  rw [ofAdditive_score, ofAdditive_opt] at hvalue
  have hwords (suffix : Word) (he : suffix = pack c.mode.fields) :
      pack [natBits I.n, natBits I.m] ++ suffix = publicInput I.n I.m c.mode := by
    rw [he]
    simp [publicInput, pack]
  have hsim : OracleRuns P (valueOracle (ofAdditive I)) (publicWord x) (out I a) q (runTime x) := by
    by_cases hon : I.n = 1
    · have fullFast := hfast (ofAdditive I) hon (pack c.mode.fields)
      rw [show (ofAdditive I).n = I.n from rfl, show (ofAdditive I).m = I.m from rfl, hwords _ rfl] at fullFast
      obtain ⟨hout, hzero⟩ := horacle.unique fullFast
      have shortFast := hfast (ofAdditive I) hon []
      have hpub : publicWord x = pack [natBits I.n, natBits I.m] := by
        change scannedPublic I c = _
        simp [scannedPublic, tableSuffix, hon]
      have shortRun : OracleRuns P (valueOracle (ofAdditive I)) (pack [natBits I.n, natBits I.m])
          (smOut (ofAdditive I) (singleAllocation (ofAdditive I))) 0 (single x) := by
        change OracleRuns P _ _ _ _ ((C : ℝ) * ((I.m : ℝ) + 1) ^ d)
        rw [show (ofAdditive I).n = I.n from rfl, show (ofAdditive I).m = I.m from rfl,
          List.append_nil] at shortFast
        exact shortFast
      rw [hpub, hout, hzero]
      apply shortRun.mono
      exact le_add_of_nonneg_left (hregNon x)
    · have hpub : publicWord x = publicInput I.n I.m c.mode := by
        change scannedPublic I c = _
        unfold scannedPublic tableSuffix
        rw [ite_eq_right hon]
        exact hwords _ rfl
      rw [hpub]
      exact horacle.mono (le_add_of_nonneg_right (hsNon x))
  have hSearch' : Runs Search (prepared x) (out I a) (modelTime x) :=
    hSearch (encode I) (publicWord x) (out I a) (valueOracle (ofAdditive I)) q (runTime x)
      (answerRuns answer A B b hA hanswer I) hsim
  have hrun := (hPrep x).comp hSearch'
  have hnum : (K : ℝ) * T.bound x ^ e ≤ c.bound C' d' I.n (bits I) := by
    have hscalePower : T.bound x ^ e = (I.n : ℝ) ^ c.exponent e I.n * (bits I + 1 : ℝ) ^ e := by
      change additiveScale I c ^ e = _
      rw [additiveScale, mul_pow, ← Real.rpow_mul_natCast (by positivity), clauseExponent c e, mul_comm (e : ℝ)]
    rw [hscalePower, Clause.bound]
    calc
      _ = (K : ℝ) * (I.n : ℝ) ^ c.exponent e I.n * (bits I + 1 : ℝ) ^ e := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul hcK (Real.rpow_le_rpow_of_exponent_le hn expe) (by positivity) (by positivity))
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (bits I)]) (Nat.le_add_left _ _))
        (by positivity) (by positivity)
  have htime : preTime x + (prepared x).length + 1 + modelTime x ≤ c.bound C' d' I.n (bits I) := by
    simpa only [Nat.cast_one] using (hK x).trans hnum
  refine ⟨a, q, hq.trans (bound I.m), horacle.mono (bound _), hrun.mono htime, ?_⟩
  exact hvalue.trans (mul_le_mul_of_nonneg_right factor (by exact_mod_cast score_nonnegative I a))

end SantaClaus.Submodular
