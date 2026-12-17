import SantaClaus.Algorithm.Submodular.Candidate
import SantaClaus.Algorithm.Submodular.Feasibility
import SantaClaus.Algorithm.ExchangeDeadline
import Algorithms.SC.Scale

/-! Lemma exchange from the callback and the implicit feasibility search. -/
noncomputable section
namespace SantaClaus.Submodular
open Complexity ExchangeTree.Writer

def exchangeReply {s : SMExchangeInput} : Option (SMExchange s) → Word
  | none => pack [[false]]
  | some e => pack [[true], e.word]

def stageScale (s : SMExchangeInput) : ℕ :=
  s.projection.I.n ^ s.projection.h * (s.projection.I.m + 1)

namespace SearchStartup

private def scale : Scale SMExchangeInput where
  bound s := ((stageScale s : ℝ) + 1) * (s.word.length + 1)
  one s := by
    apply one_le_mul_of_one_le_of_one_le
    · linarith [Nat.cast_nonneg (α := ℝ) (stageScale s)]
    · linarith [Nat.cast_nonneg (α := ℝ) s.word.length]

private def tape (s : SMExchangeInput) : Word :=
  frame s.word ++ exchangeExpanded s.projection

private theorem input_length : scale.Small (fun s => s.word.length) := by
  apply scale.self.mono
  intro s
  have hLarge : (1 : ℝ) ≤ (stageScale s : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (stageScale s)]
  exact (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans
    (le_mul_of_one_le_left (by positivity) hLarge)

private theorem expansion_bound (s : SMExchangeInput) :
    (exchangeWeight s.projection + 1 : ℝ) ≤ scale.bound s := by
  rw [exchangeWeight_exact]
  have h₁ : bits s.projection.I ≤ (request s.projection.I s.projection.h).length :=
    (Estimate.pair_length_le (encode s.projection.I) (natBits s.projection.h)).1
  have h₂ : (request s.projection.I s.projection.h).length ≤ (exchangeBits s.projection).length := by
    simp [exchangeBits, pack, frame]
  have h₃ : (exchangeBits s.projection).length ≤ s.word.length :=
    (Estimate.pair_length_le (exchangeBits s.projection) (ratBits s.target)).1
  have hw : (bits s.projection.I + 1 : ℝ) ≤ s.word.length + 1 := by
    exact_mod_cast Nat.add_le_add_right (h₁.trans (h₂.trans h₃)) 1
  have hn : (s.projection.I.n : ℝ) ^ s.projection.h ≤ (stageScale s : ℝ) + 1 := by
    rw [stageScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_succ]
    nlinarith only [mul_nonneg (show 0 ≤ (s.projection.I.n : ℝ) ^ s.projection.h by positivity)
      (Nat.cast_nonneg (α := ℝ) s.projection.I.m)]
  exact mul_le_mul hn hw (by positivity) (by positivity)

-- uses: exchange_expansion Scale.Call.retain
private theorem padding : scale.Call SMExchangeInput.word tape := by
  have hExtract : scale.Call SMExchangeInput.word (fun s => exchangeBits s.projection) :=
    scale.fp input_length frameBody_fp (fun s => by simp [SMExchangeInput.word, frameBody_pack])
  obtain ⟨M, C, d, hM⟩ := exchange_expansion
  have hExpansion : scale.Call (fun s => exchangeBits s.projection)
      (fun s => exchangeExpanded s.projection) := by
    refine ⟨M, _, ⟨C, d, fun s => ?_⟩, fun s => hM s.projection⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (expansion_bound s) _) (by positivity)
  exact (hExtract.trans hExpansion).retain input_length

private theorem reader : ExchangeTree.Writer.Source tape SMExchangeInput.projection :=
  ⟨frameRest, frameRest_fp, fun s => (frame_split s.word (exchangeExpanded s.projection)).2⟩

private theorem raw_word : ExchangeTree.Writer.W tape SMExchangeInput.word :=
  ⟨frameBody, frameBody_fp, fun s => (frame_split s.word (exchangeExpanded s.projection)).1⟩

private theorem columns : N tape Layout.cols := by
  refine (reader.count.mul (reader.width.add reader.goods)).congr fun s => ?_
  simp [Layout.cols, ExchangeTree.Layout.cols, Nat.mul_add]

private theorem coefficients : N tape Layout.rowBound :=
  (((N.const 128).mul (reader.goods.add (N.const 1))).mul
    (reader.agents.add (N.const 1))).mul (reader.loss.add (N.const 1))

private theorem dimension : ExchangeTree.Writer.W tape (fun s => List.replicate (Layout.cols s) false) := by
  refine (ForestWords.gather columns (fun _ _ => [false])
    ⟨_, constFn_mem_FP [false], fun _ => rfl⟩).congr fun s => ?_
  simp [List.ofFn_eq_map]

private theorem header : ExchangeTree.Writer.W tape (fun s => (Layout.system s).publicWord) :=
  ForestWords.append (ForestWords.framed dimension) (reader.agents.bits.pair coefficients.bits)

set_option maxHeartbeats 650000 in
theorem run :
    ∃ (M : Machine) (C d : ℕ), ∀ s : SMExchangeInput,
      Runs M s.word (pack [s.word, (Layout.system s).publicWord])
        ((C : ℝ) * ((stageScale s + 1 : ℕ) : ℝ) ^ d * (s.word.length + 1 : ℝ) ^ d) := by
  obtain ⟨f, hf, he⟩ := raw_word.pair header
  obtain ⟨M, C, d, hM⟩ := (padding.map hf he).time
  refine ⟨M, C, d, fun s => ?_⟩
  simpa only [scale, Nat.cast_add, Nat.cast_one, mul_pow, mul_assoc] using hM s

end SearchStartup

theorem dimensions_le_stage (s : SMExchangeInput) :
    s.projection.I.n ≤ stageScale s ∧ s.projection.I.m + 1 ≤ stageScale s := by
  have hn : 1 ≤ s.projection.I.n := s.projection.I.hn
  have hp : s.projection.I.n ≤ s.projection.I.n ^ s.projection.h := by
    simpa only [pow_one] using pow_le_pow_right₀ hn s.projection.depth.1
  exact ⟨hp.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.le_mul_of_pos_left _ (pow_pos s.projection.I.hn _)⟩

theorem exchange_infeasible {p : SearchInput} (hf : p.val.augmentationFails)
    (h : ¬ ∃ x, (Layout.system p.val).Feasible x) : smOpt p.val.rawInstance < p.val.target := by
  by_contra! hT
  have hm : 0 < p.val.projection.I.m := Nat.zero_lt_of_lt p.property
  obtain ⟨t,ht⟩ := feasible p.val hT hm hf
  exact h (Layout.system_feasible p.val hm ht)

theorem stage_numeric_bounds (p : SearchInput) :
    Layout.cols p.val ≤ 16 * (stageScale p.val + 1)^3 ∧
    (Layout.system p.val).publicSize ≤ 300 * (stageScale p.val + 1)^3 ∧
    candidateQueryBound p.val ≤ (stageScale p.val + 1)^3 := by
  let s := p.val
  let z := stageScale s + 1
  have hz : 1 ≤ z := Nat.succ_pos _
  have ⟨hn,hm⟩ := dimensions_le_stage s
  have hn' : s.projection.I.n + 1 ≤ z := Nat.succ_le_succ hn
  have hm' : s.projection.I.m + 1 ≤ z := hm.trans (Nat.le_succ _)
  have hL : Layout.lossNat s + 1 ≤ z := (Nat.succ_le_of_lt p.property).trans
    ((Nat.le_succ _).trans hm')
  have hpower : s.projection.I.n ^ s.projection.h ≤ z :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos s.projection.I.m)).trans (Nat.le_succ _)
  have hcount : ExchangeTree.Layout.count s.projection.I.n s.projection.h ≤ 2*z := by
    have h := ExchangeTree.Layout.count_bound s.projection.I.n s.projection.h s.projection.hn
    omega
  have hwidth : ExchangeTree.Layout.width s.projection ≤ 7*z^2 := calc
    _ ≤ 2 + (2*z + (2*(z*z) + z)) := by
      unfold ExchangeTree.Layout.width
      gcongr <;> omega
    _ ≤ _ := by nlinarith
  have hcols : Layout.cols s ≤ 16*z^3 := calc
    _ ≤ 2*z * (7*z^2) + 2*z*z := by
      unfold Layout.cols ExchangeTree.Layout.cols
      gcongr
      omega
    _ ≤ _ := by
      have hpow : z^2 ≤ z^3 := pow_le_pow_right₀ hz (by decide)
      nlinarith
  have hbound : Layout.rowBound s ≤ 128*z^3 := by
    calc
      _ ≤ 128*z*z*z := by unfold Layout.rowBound; gcongr
      _ = _ := by ring
  have hbits (k : ℕ) : (natBits k).length ≤ k := by
    rw [natBits, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (Nat.lt_two_pow_self)
  have frameLength (word : Word) : (frame word).length = 2 * word.length + 1 := by
    simp [frame]
    omega
  have hpub : (Layout.system s).publicSize ≤ 300*z^3 := by
    have hlen : (Layout.system s).publicSize = 2 * Layout.cols s + 1 +
        (2 * (natBits s.projection.I.n).length + 1 +
          (2 * (natBits (Layout.rowBound s)).length + 1)) + 1 := by
      simp [Oracle.ShortSystem.publicSize, Oracle.ShortSystem.publicWord, Layout.system, pack, frameLength]
    rw [hlen]
    have hs := pow_le_pow_right₀ hz (by decide : 1 ≤ 3)
    rw [pow_one] at hs
    linarith [hbits s.projection.I.n, hbits (Layout.rowBound s)]
  refine ⟨hcols,hpub,?_⟩
  calc
    candidateQueryBound s ≤ z*z*z := by
      unfold candidateQueryBound
      gcongr <;> omega
    _ = z^3 := by ring

private def exchangeQueryScale : Scale SearchInput where
  bound p := (stageScale p.val + 1 : ℕ)
  one p := by
    exact_mod_cast Nat.succ_pos (stageScale p.val)

private theorem exchangeBits_nonempty (p : SearchInput) :
    1 ≤ ((p.val.bits + p.val.word.length + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_pos (p.val.bits + p.val.word.length)

private def exchangeTimeScale : Scale SearchInput where
  bound p := exchangeQueryScale.bound p * ((p.val.bits + p.val.word.length + 1 : ℕ) : ℝ)
  one p := one_le_mul_of_one_le_of_one_le (exchangeQueryScale.one p) (exchangeBits_nonempty p)

private theorem query_to_time {f : SearchInput → ℝ} (hf : exchangeQueryScale.Small f) :
    exchangeTimeScale.Small f := by
  obtain ⟨C,d,h⟩ := hf
  refine ⟨C,d,fun p => (h p).trans ?_⟩
  have hq : 0 ≤ exchangeQueryScale.bound p := zero_le_one.trans (exchangeQueryScale.one p)
  have hb : exchangeQueryScale.bound p ≤ exchangeTimeScale.bound p :=
    le_mul_of_one_le_right hq (exchangeBits_nonempty p)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hb _) (Nat.cast_nonneg _)

private theorem size_small : exchangeQueryScale.Small
    (fun p => ((Layout.system p.val).publicSize : ℝ)) :=
  ⟨300, 3, fun p => by
    dsimp only [exchangeQueryScale]
    exact_mod_cast (stage_numeric_bounds p).2.1⟩

private theorem cap_small (C k : ℕ) : exchangeQueryScale.Small
    (fun p => ((C * (Layout.system p.val).publicSize ^ k : ℕ) : ℝ)) := by
  simp only [Nat.cast_mul, Nat.cast_pow]
  exact (exchangeQueryScale.const C).mul ((size_small).pow (fun _ => by positivity) k)
    (fun _ => by positivity) (fun _ => by positivity)

private theorem exchange_calls_small (C k : ℕ) : exchangeQueryScale.Small
    (fun p => ((C * (Layout.system p.val).publicSize ^ k * candidateQueryBound p.val : ℕ) : ℝ)) := by
  have hQ : exchangeQueryScale.Small (fun p => (candidateQueryBound p.val : ℝ)) :=
    ⟨1, 3, fun p => by
      simp only [Nat.cast_one, one_mul, exchangeQueryScale]
      exact_mod_cast (stage_numeric_bounds p).2.2⟩
  simpa only [Nat.cast_mul] using (cap_small C k).mul hQ (fun _ => by positivity) (fun _ => by positivity)

private theorem exchange_bits_small :
    exchangeTimeScale.Small (fun p => ((p.val.bits + p.val.word.length + 1 : ℕ) : ℝ)) :=
  exchangeTimeScale.self.mono fun p =>
    le_mul_of_one_le_left (Nat.cast_nonneg _) (exchangeQueryScale.one p)

private theorem exchange_word_small :
    exchangeTimeScale.Small (fun p => (p.val.word.length : ℝ)) :=
  exchange_bits_small.mono fun p => by
    exact_mod_cast (show p.val.word.length ≤ p.val.bits + p.val.word.length + 1 by omega)

private theorem exchange_B_small :
    exchangeTimeScale.Small (fun p => (p.val.bits : ℝ)) :=
  exchange_bits_small.mono fun p => by
    exact_mod_cast (show p.val.bits ≤ p.val.bits + p.val.word.length + 1 by omega)

private theorem callback_clock_small (A d C k : ℕ) :
    exchangeTimeScale.Small (fun p => (candidateTime A d p.val
      (C * (Layout.system p.val).publicSize ^ k) : ℝ)) := by
  have hCols : exchangeQueryScale.Small (fun p => (Layout.cols p.val : ℝ)) :=
    ⟨16, 3, fun p => by
      dsimp only [exchangeQueryScale]
      exact_mod_cast (stage_numeric_bounds p).1⟩
  have h := ((((query_to_time hCols).add exchange_B_small).add exchange_word_small).add
    (query_to_time (cap_small C k))).add (exchangeTimeScale.const 1)
  have hp := (exchangeTimeScale.const A).mul (h.pow (fun p => by positivity) d)
    (fun _ => by positivity) (fun _ => by positivity)
  simpa only [candidateTime, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hp

private theorem search_input_small (decidePoint : ∀ p : SearchInput, CandidateDecision p) :
    exchangeTimeScale.Small (fun p => ((searchFamily decidePoint).searchInput p).length) := by
  have h := (exchangeTimeScale.const 2).mul (exchange_word_small.add (query_to_time (size_small)))
    (fun _ => by positivity) (fun p => by positivity)
  apply (h.add (exchangeTimeScale.const 2)).mono
  intro p
  have hframe (w : Word) : (frame w).length = 2*w.length + 1 := by simp [frame]; omega
  simp only [Oracle.SearchFamily.searchInput, searchFamily, pack, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append, hframe, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  change 2 * (p.val.word.length : ℝ) + 1 + (2 * ((Layout.system p.val).publicWord.length : ℝ) + 1) ≤ _
  unfold Oracle.ShortSystem.publicSize
  push_cast
  linarith

private theorem search_clock_small (decidePoint : ∀ p : SearchInput, CandidateDecision p)
    (A d C k : ℕ) :
    exchangeTimeScale.Small (fun p => (C : ℝ) * (((searchFamily decidePoint).searchInput p).length +
      candidateTime A d p.val (C * (Layout.system p.val).publicSize ^ k) + 1 : ℝ) ^ k) :=
  ((search_input_small decidePoint).add (callback_clock_small A d C k)).poly (fun _ => by positivity) C k

set_option maxHeartbeats 950000 in
private theorem tagged_search_input (decidePoint : ∀ p : SearchInput, CandidateDecision p) :
    exchangeTimeScale.Call (fun p => p.val.word)
      (fun p => branchInput true ((searchFamily decidePoint).searchInput p)) := by
  have h : exchangeTimeScale.Call (fun p => p.val.word)
      (fun p => (searchFamily decidePoint).searchInput p) := by
    obtain ⟨M,C,d,hM⟩ := SearchStartup.run
    let runTime (p : SearchInput) := (C : ℝ) * ((stageScale p.val + 1 : ℕ) : ℝ) ^ d *
      (p.val.word.length + 1 : ℝ) ^ d
    refine ⟨M, runTime, ⟨C, d, ?_⟩, ?_⟩
    · intro p
      unfold runTime exchangeTimeScale exchangeQueryScale
      simp only [mul_pow, ← mul_assoc]
      have hw : (p.val.word.length + 1 : ℝ) ≤ ((p.val.bits + p.val.word.length + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) p.val.bits]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw _) (by positivity)
    · intro p
      simpa only [Oracle.SearchFamily.searchInput, searchFamily, runTime] using hM p.val
  have htag : branchInput true ∈ FP := by
    have hframe : (fun w => frame w) ∈ FP := frame_fp id_mem_FP
    have happend := Cobham.appendFn_mem_FP (constFn_mem_FP (frame [true])) hframe
    refine mem_FP_of_eq (g := branchInput true) happend ?_
    intro w
    simp only [branchInput, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact h.map htag fun _ => rfl


private theorem exchange_of_search (decidePoint : ∀ p : SearchInput, CandidateDecision p)
    (solve : OracleProgram) (A a C k : ℕ)
    (hsolve : ∀ p : SearchInput,
      let family := searchFamily decidePoint
      let size := (Layout.system p.val).publicSize
      let cap := C * size ^ k
      ∃ q ≤ cap * candidateQueryBound p.val,
        OracleRuns solve (valueOracle p.val.rawInstance) (family.searchInput p)
          ((Oracle.boundedSearch (decidePoint p)).1.word SMExchange.word) q
          ((C : ℝ) * ((family.searchInput p).length + candidateTime A a p.val cap + 1 : ℝ) ^ k)) :
    ∃ (P : OracleProgram) (D degree : ℕ), ∀ p : SearchInput, p.val.augmentationFails →
      let s := p.val
      ∃ e : Option (SMExchange s),
        (e = none → smOpt s.rawInstance < s.target) ∧
        StageRuns P s.rawInstance s.word (exchangeReply e)
          (D * (stageScale s + 1) ^ degree)
          ((D : ℝ) * ((stageScale s + 1 : ℕ) : ℝ) ^ degree *
            ((s.bits + s.word.length + 1 : ℕ) : ℝ) ^ degree) := by
  obtain ⟨M, preTime, hpreTime, hpre⟩ := tagged_search_input decidePoint
  obtain ⟨P, K, kBranch, hP⟩ := OracleProgram.branch M solve solve
  let family := searchFamily decidePoint
  let searchTime (p : SearchInput) : ℝ :=
    (C : ℝ) * ((family.searchInput p).length +
      candidateTime A a p.val (C * (Layout.system p.val).publicSize ^ k) + 1 : ℝ) ^ k
  have hs : exchangeTimeScale.Small searchTime := search_clock_small decidePoint A a C k
  have hclock : exchangeTimeScale.Small (fun p => (K : ℝ) * (preTime p + searchTime p + 1) ^ kBranch) := by
    apply (hpreTime.add hs).poly
    intro p
    have h₀ := (hpre p).length_le
    exact add_nonneg ((by positivity : (0 : ℝ) ≤ _).trans h₀) (by dsimp [searchTime]; positivity)
  obtain ⟨Ct, dt, ht⟩ := hclock
  obtain ⟨Cq, dq, hQ⟩ := exchange_calls_small C k
  let D := Ct + Cq
  let degree := dt + dq
  refine ⟨P, D, degree, ?_⟩
  intro p hf
  let answer := (Oracle.boundedSearch (decidePoint p)).1
  let output := answer.word SMExchange.word
  obtain ⟨q, hq, hsearch⟩ := hsolve p
  have hCall : OracleRuns (if true then solve else solve) (valueOracle p.val.rawInstance)
      (family.searchInput p) output q (searchTime p) := by
    simpa only [ite_true, family, output, answer, searchTime] using hsearch
  have hRun := hP (valueOracle p.val.rawInstance) p.val.word (family.searchInput p)
    output true q (preTime p) (searchTime p) (hpre p) hCall
  have hqCast : (q : ℝ) ≤
      ((C * (Layout.system p.val).publicSize ^ k * candidateQueryBound p.val : ℕ) : ℝ) := by
    exact_mod_cast hq
  have hq' : q ≤ D * (stageScale p.val + 1) ^ degree := by
    have hbound : (q : ℝ) ≤ (D : ℝ) * exchangeQueryScale.bound p ^ degree :=
      hqCast.trans ((hQ p).trans (mul_le_mul
        (by exact_mod_cast Nat.le_add_left Cq Ct)
        (pow_le_pow_right₀ (exchangeQueryScale.one p) (Nat.le_add_left dq dt))
        (pow_nonneg (by linarith [exchangeQueryScale.one p]) _)
        (Nat.cast_nonneg _)))
    dsimp only [exchangeQueryScale] at hbound
    exact_mod_cast hbound
  have ht' :
      (K : ℝ) * (preTime p + searchTime p + 1) ^ kBranch ≤
        (D : ℝ) * ((stageScale p.val + 1 : ℕ) : ℝ) ^ degree *
          ((p.val.bits + p.val.word.length + 1 : ℕ) : ℝ) ^ degree := by
    calc
      _ ≤ (Ct : ℝ) * exchangeTimeScale.bound p ^ dt := ht p
      _ ≤ (D : ℝ) * exchangeTimeScale.bound p ^ degree :=
        mul_le_mul (by exact_mod_cast Nat.le_add_right Ct Cq)
          (pow_le_pow_right₀ (exchangeTimeScale.one p) (Nat.le_add_right dt dq))
          (pow_nonneg (by linarith [exchangeTimeScale.one p]) _)
          (Nat.cast_nonneg _)
      _ = _ := by
        dsimp only [exchangeTimeScale, exchangeQueryScale]
        rw [mul_pow, mul_assoc]
  have hRun' := hRun.mono ht'
  cases h : answer with
  | output e =>
    refine ⟨some e, by simp, q, hq', ?_⟩
    simpa only [output, h, Oracle.SearchResult.word, exchangeReply] using hRun'
  | infeasible hinf =>
    refine ⟨none, fun _ => exchange_infeasible hf hinf, q, hq', ?_⟩
    simpa only [output, h, Oracle.SearchResult.word, exchangeReply] using hRun'

-- uses: candidate Oracle.runSearch feasible Layout.system_feasible
theorem submodularExchange :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ p : SearchInput, p.val.augmentationFails →
      let s := p.val
      ∃ e : Option (SMExchange s),
        (e = none → smOpt s.rawInstance < s.target) ∧
        StageRuns P s.rawInstance s.word (exchangeReply e)
          (C * (stageScale s + 1) ^ d)
          ((C : ℝ) * ((stageScale s + 1 : ℕ) : ℝ) ^ d *
            ((s.bits + s.word.length + 1 : ℕ) : ℝ) ^ d) := by
  obtain ⟨decidePoint, callback, A, a, hcallback⟩ := candidate
  obtain ⟨solve, C, k, hsolve⟩ := Oracle.runSearch (searchFamily decidePoint) callback
    (fun p => candidateQueryBound p.val) (fun p cap => candidateTime A a p.val cap) hcallback
  exact exchange_of_search decidePoint solve A a C k hsolve.2

end SantaClaus.Submodular
