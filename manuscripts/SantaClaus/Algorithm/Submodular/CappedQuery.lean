import SantaClaus.Algorithm.Submodular.AttemptWords
import SantaClaus.Algorithm.ForestWords

/-! Retain the working state around one exact capped-marginal request. -/
noncomputable section
open scoped Classical

namespace SantaClaus.Submodular.AttemptWords
open ExchangeTree.Writer

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {i : ∀ a, Agent (s a)} {S : ∀ a, Finset (Good (s a))}

private theorem read_mask (hSrc : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hSet : ExchangeTree.Writer.W e (fun a => setBitsSC (S a))) :
    ExchangeTree.Writer.W e (fun a => List.ofFn (fun g : Good (s a) => decide (g ∈ S a))) := by
  let m := fun a => (s a).projection.I.m
  let b := fun a (g : Good (s a)) => decide (g ∈ S a)
  have bit : ExchangeTree.Writer.W (ask e m) (fun z : Index m => [b z.1 z.2]) :=
    ((hSet.pull Sigma.fst (ask_outer e m)).field (ask_inner e m)).congr
      (fun z => by simp [b, setBitsSC, fieldAt_tab])
  refine (ForestWords.gather hSrc.goods (fun a g => [b a g]) bit).congr fun a => ?_
  rw [show (List.ofFn (fun g => [b a g])) = (List.ofFn (b a)).map List.singleton from by
    simp [List.map_ofFn, Function.comp_def, List.singleton]]
  rw [← List.flatMap_def]
  exact List.flatMap_singleton' _

private def marginalRequest (s : SMExchangeInput) (i : Agent s) (S : Finset (Good s)) : Word :=
  pack [natBits s.projection.I.n, natBits s.projection.I.m, valuePacket i S]

private theorem read_request (hSrc : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hAgent : N e (fun a => (i a).val))
    (hSet : ExchangeTree.Writer.W e (fun a => setBitsSC (S a))) :
    ExchangeTree.Writer.W e (fun a => marginalRequest (s a) (i a) (S a)) := by
  exact ForestWords.append (ForestWords.framed hSrc.agents.bits)
    (hSrc.goods.bits.pair (hAgent.bits.pair (read_mask hSrc hSet)))

private theorem read_capped_reply
    (hSrc : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hTarget : Q e (fun a => (s a).target)) :
    let held := fun a => pack [e a, gainWord ((s a).raw (i a)) (S a)]
    ExchangeTree.Writer.W held (fun a => pack [e a, gainWord ((s a).valuation (i a)) (S a)]) := by
  dsimp only
  let held := fun a => pack [e a, gainWord ((s a).raw (i a)) (S a)]
  have hw := ExchangeTree.Writer.W.self held
  have hCarry : ExchangeTree.Writer.W held e :=
    (hw.field (N.const 0)).congr (fun a => by simp [held, fieldAt_pack])
  have hRaw : ExchangeTree.Writer.W held (fun a => gainWord ((s a).raw (i a)) (S a)) :=
    (hw.field (N.const 1)).congr (fun a => by simp [held, fieldAt_pack])
  exact hCarry.pair (capMarginals (hSrc.goods.pull id hCarry) (hTarget.pull id hCarry)
    (fun a => (s a).target_pos) (fun a => (s a).raw (i a)) S hRaw)

private theorem output_length_le {P : OracleProgram} {oracle : WordOracle}
    {input output : Word} {q : ℕ} {t : ℝ} (h : OracleRuns P oracle input output q t) :
    (output.length : ℝ) ≤ t := by
  have traceBound {M : Machine} {u v : Word} {calls : List OracleCall} {elapsed : ℕ}
      (trace : OracleTrace P oracle M u v calls elapsed) : v.length ≤ elapsed := by
    induction trace with
    | done hr => omega
    | ask hr reply tail ih => omega
  obtain ⟨calls, elapsed, trace, _, ht⟩ := h
  exact (by exact_mod_cast traceBound trace : (output.length : ℝ) ≤ elapsed).trans ht

-- uses: queryMarginals AttemptWords.capMarginals OracleProgram.retain OracleProgram.seq
theorem queryCappedMarginals
    (hSrc : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hAgent : N e (fun a => (i a).val))
    (hSet : ExchangeTree.Writer.W e (fun a => setBitsSC (S a)))
    (hTarget : Q e (fun a => (s a).target)) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ a,
      StageRuns P (s a).rawInstance (e a) (pack [e a, gainWord ((s a).valuation (i a)) (S a)])
        ((s a).projection.I.m + 1)
        (wordBudget C d (s a).projection.I.n (s a).projection.I.m (s a).bits (e a).length) := by
  let req := fun a => marginalRequest (s a) (i a) (S a)
  let raw := fun a => gainWord ((s a).raw (i a)) (S a)
  let held := fun a => pack [e a, raw a]
  let out := fun a => pack [e a, gainWord ((s a).valuation (i a)) (S a)]
  let base : α → ℝ := fun a => ((s a).projection.I.n : ℝ) + (s a).projection.I.m + (s a).bits
  let T : Scale α := ⟨fun a => base a + (e a).length + 1, fun a => by
    dsimp [base]
    linarith [Nat.cast_nonneg (α := ℝ) (s a).projection.I.n,
      Nat.cast_nonneg (α := ℝ) (s a).projection.I.m, Nat.cast_nonneg (α := ℝ) (s a).bits,
      Nat.cast_nonneg (α := ℝ) (e a).length]⟩
  have hIn : T.Small (fun a => (e a).length) := T.self.mono (fun a => by
    dsimp [T, base]
    linarith [Nat.cast_nonneg (α := ℝ) (s a).projection.I.n,
      Nat.cast_nonneg (α := ℝ) (s a).projection.I.m, Nat.cast_nonneg (α := ℝ) (s a).bits])
  have hBase : T.Small base := T.self.mono (fun a => by
    dsimp [T]
    linarith [Nat.cast_nonneg (α := ℝ) (e a).length])
  obtain ⟨readReq, hReadReq, hReq⟩ := read_request hSrc hAgent hSet
  have hReqSmall : T.Small (fun a => (req a).length) := (T.fp hIn hReadReq hReq).size
  have hPrep : ExchangeTree.Writer.W e (fun a => pack [e a, req a]) :=
    (ExchangeTree.Writer.W.self e).pair ⟨readReq, hReadReq, hReq⟩
  obtain ⟨prep, hPrepFP, hPrepExact⟩ := hPrep
  obtain ⟨A, cA, dA, hA⟩ := OracleProgram.implementPure hPrepFP
  obtain ⟨B, cB, dB, hB⟩ := queryMarginals
  obtain ⟨D, cD, dD, hD⟩ := OracleProgram.retain B
  obtain ⟨finish, hFinishFP, hFinishExact⟩ := read_capped_reply (i := i) (S := S) hSrc hTarget
  obtain ⟨F, cF, dF, hF⟩ := OracleProgram.implementPure hFinishFP
  obtain ⟨G, cG, dG, hG⟩ := OracleProgram.seq A D
  obtain ⟨P, cP, dP, hP⟩ := OracleProgram.seq G F
  let prepTime (a : α) := (cA : ℝ) * ((e a).length + 1) ^ dA
  let rawTime (a : α) := (cB : ℝ) * (base a + (req a).length + 1) ^ dB
  let heldTime (a : α) := (cD : ℝ) * (rawTime a + (e a).length + (req a).length + 1) ^ dD
  let finishTime (a : α) := (cF : ℝ) * ((held a).length + 1) ^ dF
  let firstTime (a : α) := (cG : ℝ) * (prepTime a + heldTime a + 1) ^ dG
  let totalTime (a : α) := (cP : ℝ) * (firstTime a + finishTime a + 1) ^ dP
  have hPrepTime : T.Small prepTime := hIn.poly (fun _ => by positivity) cA dA
  have hRawTime : T.Small rawTime := (hBase.add hReqSmall).poly
    (fun a => by dsimp [base]; positivity) cB dB
  have hHeldTime : T.Small heldTime := ((hRawTime.add hIn).add hReqSmall).poly
    (fun a => by dsimp [rawTime, base]; positivity) cD dD
  have hHeld (a : α) : StageRuns D (s a).rawInstance (pack [e a, req a]) (held a)
      ((s a).projection.I.m + 1) (heldTime a) := by
    obtain ⟨q, hq, hr⟩ := hB (s a).rawInstance (i a) (S a)
    exact ⟨q, hq, hD _ _ _ _ _ _ hr⟩
  have hHeldSmall : T.Small (fun a => (held a).length) := hHeldTime.mono (fun a => by
    obtain ⟨q, hq, hr⟩ := hHeld a
    exact output_length_le hr)
  have hFinishTime : T.Small finishTime := hHeldSmall.poly (fun _ => by positivity) cF dF
  have hFirstTime : T.Small firstTime := (hPrepTime.add hHeldTime).poly
    (fun a => by dsimp [prepTime, heldTime, rawTime, base]; positivity) cG dG
  have hTotalTime : T.Small totalTime := (hFirstTime.add hFinishTime).poly
    (fun a => by dsimp [firstTime, prepTime, heldTime, rawTime, finishTime, base]; positivity) cP dP
  obtain ⟨C, d, hTime⟩ := hTotalTime
  refine ⟨P, C, d, fun a => ?_⟩
  let oracle := valueOracle (s a).rawInstance
  have hPre := hA oracle (e a)
  rw [hPrepExact] at hPre
  obtain ⟨q, hq, hMid⟩ := hHeld a
  have hPost := hF oracle (held a)
  change OracleRuns F oracle (held a) (finish (pack [e a, raw a])) 0 (finishTime a) at hPost
  rw [hFinishExact] at hPost
  have hFirst := hG oracle _ _ _ _ _ _ _ hPre hMid
  have hFinal := hP oracle _ _ _ _ _ _ _ hFirst hPost
  rw [Nat.zero_add, Nat.add_zero] at hFinal
  exact ⟨q, hq, hFinal.mono (hTime a)⟩

end SantaClaus.Submodular.AttemptWords
