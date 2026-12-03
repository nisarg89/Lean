import CutEvalTradeoff.Statements
import FairDivision.Cake.Algorithms.LateEarly
import CutEvalTradeoff.Upper.IntervalProgramReplay
import CutEvalTradeoff.Upper.CopiesReplay
import CutEvalTradeoff.DeterministicReplay
import FairDivision.Cake.Algorithms.Copies
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Deterministic batched exact proportionality at each fixed exponent. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper

open FairDivision.Cake MeasureTheory Set
open FairDivision.Cake.LateEarly

private def wholeInstance (n : ℕ) : Subsistence n :=
  ⟨(0, 1, true, true), 1, Finset.univ, ∅⟩

private theorem wholeInstance_valid {n : ℕ} (hn : 0 < n) (profile : NormalizedProfile n) :
    (wholeInstance n).Valid profile (1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfull : (wholeInstance n).full.Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hnormalized (i : Agent n) : (profile i).value (0 : Point) 1 = 1 := by
    simpa using (profile i).value_cake
  refine ⟨by positivity, hfull, by simp [wholeInstance], by simp [wholeInstance], ?_, ?_⟩
  · intro i _
    rw [show (wholeInstance n).roster.card = n by simp [Subsistence.roster, wholeInstance]]
    change (n : ℝ) * (1 / (n : ℝ)) ≤ (profile i).value (0 : Point) 1 ∧
      1 / (n : ℝ) ≤ (profile i).value (0 : Point) 1
    rw [hnormalized]
    refine ⟨by field_simp; rfl, (div_le_iff₀ hn').2 ?_⟩
    simpa using (show (1 : ℝ) ≤ n from by exact_mod_cast hn)
  · simp [wholeInstance]

private theorem whole_complete {n : ℕ} {D : Division n}
    (hD : LocalDivision (wholeInstance n).roster (wholeInstance n).interval D) : D.Complete := by
  intro x
  have hx : x ∈ (wholeInstance n).interval.points := by
    change (0 : Point) ≤ x ∧ x ≤ 1
    exact ⟨x.2.1, x.2.2⟩
  exact hD.2.2 x hx

/-- The quadratic-evaluation exact cake protocol supplied by Late–Early. -/
theorem lateEarly_cake :
    ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, 2 ≤ n →
      DetUpper (n := n) (fun _ => True) .cake 0 true (33*n) (E*(n : ℝ)^2) := by
  obtain ⟨E, hLate⟩ := lateEarly_spec
  refine ⟨(E : ℝ)+1, by positivity, ?_⟩
  intro n hn
  let S := wholeInstance n
  let share := 1 / (n : ℝ)
  apply IntervalProgram.detUpper_of_spec (lateEarly S share)
  intro profile _ policy hp
  obtain ⟨ht, hd, hm, hk, hc, he⟩ := hLate S share profile (wholeInstance_valid (by omega) profile)
    (detOracle profile policy) (detOracle_valid profile policy hp) []
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have hs : S.roster = Finset.univ := by simp [S, wholeInstance, Subsistence.roster]
  have hsize : S.roster.card = n := by simp [hs]
  rw [hsize] at hc he
  refine ⟨ht, whole_complete hd, ?_, fun _ => hd.1, hk, ?_, ?_⟩
  · intro i
    have hi : i ∈ S.roster := by simp [hs]
    simpa [ApproxProportional, cakeProfile, share] using hm i hi
  · have hN : AddedCuts [] ((lateEarly S share).run (detOracle profile policy) []).2 ≤ 33 * n := by
      omega
    exact_mod_cast hN
  · have hE : (AddedEvals [] ((lateEarly S share).run (detOracle profile policy) []).2 : ℝ) ≤
        (E : ℝ) * (n : ℝ)^2 := by exact_mod_cast he
    exact hE.trans (by gcongr; linarith)

/-- A stage traverses its forest depth first, calling the continuation on
each group once it fits the target size. -/
def runStage {n : ℕ} (share : ℝ) (target : ℕ)
    (finish : Subsistence n → IntervalProgram n (Division n)) :
    ℕ → Subsistence n → IntervalProgram n (Division n)
  | 0, S => finish S
  | fuel + 1, S =>
    if S.roster.card ≤ target then finish S else
    let batch := target / 8
    let divide (T : Subsistence n) :=
      (splitSubsistence T share batch).bind fun (left, right) =>
        (runStage share target finish fuel left).bind fun a =>
          (runStage share target finish fuel right).bind fun b =>
            .done (Concatenation.append a b)
    if 2 * batch + 1 ≤ S.full.card then divide S
    else (allocatePrefix S share).bind fun
      | none => .done ⟨0, Fin.elim0⟩
      | some (i, I, rest) => (divide rest).bind fun D =>
        .done (Concatenation.append (LocalDivision.singleton i I) D)

/-- Stage targets are M^r, M^(r-1), …, M. -/
def runStages {n : ℕ} (M : ℕ) (share : ℝ) :
    ℕ → Subsistence n → IntervalProgram n (Division n)
  | 0, S => lateEarly S share
  | r+1, S => runStage share (M^(r+1)) (runStages M share r) S.roster.card S

private theorem batch_arithmetic (P : ℕ) (hP : 16 ≤ P) :
    1 ≤ P/8 ∧ P ≤ 16*(P/8) ∧ 2*(P/8)+1 ≤ P := by
  omega

private theorem stage_log_bound (P s : ℕ) (hs : s ≤ P^2) :
    Nat.clog 2 (s+1) ≤ 2*P := by
  have hp (m : ℕ) : m+1 ≤ 2^m := by
    induction m with
    | zero => decide
    | succ P ih => rw [pow_succ]; omega
  have hpow : (P+1)^2 ≤ (2^P)^2 := Nat.pow_le_pow_left (hp P) 2
  have hE : (2^P)^2 = 2^(2*P) := by rw [← pow_mul, Nat.mul_comm]
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [← hE]
  exact (Nat.add_le_add_right hs 1).trans
    ((Nat.le_add_right (P^2+1) (2*P)).trans_eq (by ring) |>.trans hpow)

private theorem stage_cuts_charge (P b p q k : ℕ) (hb : 0 < b)
    (hp : b ≤ p) (hq : b ≤ q) (hsum : p+q ≤ k) :
    64*P + 64*P*(p/b-1) + 64*P*(q/b-1) ≤ 64*P*(k/b-1) := by
  have hp' : 1 ≤ p/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hp)
  have hq' : 1 ≤ q/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hq)
  have hs : p/b+q/b ≤ k/b := Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right hsum)
  have ht : 1+(p/b-1)+(q/b-1) ≤ k/b-1 := by omega
  have hm := Nat.mul_le_mul_left (64*P) ht
  nlinarith

private theorem stage_evals_charge (L b p q k : ℕ) (hb : 0 < b)
    (hp : b ≤ p) (hq : b ≤ q) (hsum : p+q ≤ k) :
    101*k*L + 101*p*(p/b)*L + 101*q*(q/b)*L ≤ 101*k*(k/b)*L := by
  let d := k/b
  have hp' : p/b+1 ≤ d := by
    rw [← Nat.add_div_right _ hb]
    exact Nat.div_le_div_right (by omega)
  have hq' : q/b+1 ≤ d := by
    rw [← Nat.add_div_right _ hb]
    exact Nat.div_le_div_right (by omega)
  have hm₁ : p*(p/b) ≤ p*(d-1) := Nat.mul_le_mul_left _ (by omega)
  have hm₂ : q*(q/b) ≤ q*(d-1) := Nat.mul_le_mul_left _ (by omega)
  have hm₃ : (p+q)*(d-1) ≤ k*(d-1) := Nat.mul_le_mul_right _ hsum
  have hdPos : 1 ≤ d := (Nat.le_add_left _ _).trans hp'
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel hdPos
  have hk : k + p*(p/b) + q*(q/b) ≤ k*d := by nlinarith [congrArg (k*·) hd]
  have H := Nat.mul_le_mul_right (101*L) hk
  dsimp [d] at H
  nlinarith

private structure Completion {n : ℕ} (profile : NormalizedProfile n) (share : ℝ)
    (S : Subsistence n) (h : DetHistory n) (result : Division n × DetHistory n)
    (cuts evals : ℕ) : Prop where
  trace : PrefixTrace profile h result.2
  division : LocalDivision S.roster S.interval result.1
  share_le : MeetsShare profile share S.roster result.1
  known : DivisionKnown result.1 result.2
  cut_le : AddedCuts h result.2 ≤ cuts
  eval_le : AddedEvals h result.2 ≤ evals

private theorem Completion.weaken {n : ℕ} {profile : NormalizedProfile n} {share : ℝ}
    {S : Subsistence n} {h : DetHistory n} {result : Division n × DetHistory n}
    {c e C E : ℕ} (this : Completion profile share S h result c e) (hc : c ≤ C) (he : e ≤ E) :
    Completion profile share S h result C E :=
  ⟨this.trace, this.division, this.share_le, this.known, this.cut_le.trans hc, this.eval_le.trans he⟩

private theorem Completion.join {n : ℕ} {profile : NormalizedProfile n} {share : ℝ}
    {S L R : Subsistence n} {h : DetHistory n} {a b : Division n × DetHistory n}
    {c e c' e' : ℕ} (left : Completion profile share L h a c e)
    (right : Completion profile share R a.2 b c' e')
    (disj : Disjoint L.roster R.roster) (roster : L.roster ∪ R.roster = S.roster)
    (sep : Disjoint L.interval.points R.interval.points)
    (cover : L.interval.points ∪ R.interval.points = S.interval.points) :
    Completion profile share S h (Concatenation.append a.1 b.1, b.2) (c+c') (e+e') := by
  refine ⟨left.trace.trans right.trace, roster ▸ left.division.append right.division disj sep cover,
    roster ▸ append_meets disj left.division right.division left.share_le right.share_le,
    append_known right.trace left.known right.known, ?_, ?_⟩
  · simpa only [PrefixTrace.addedCuts_trans left.trace right.trace] using
      Nat.add_le_add left.cut_le right.cut_le
  · simpa only [PrefixTrace.addedEvals_trans left.trace right.trace] using
      Nat.add_le_add left.eval_le right.eval_le

private theorem Completion.withTrace {n : ℕ} {profile : NormalizedProfile n} {share : ℝ}
    {S : Subsistence n} {h g : DetHistory n} {result : Division n × DetHistory n}
    {c e c' e' : ℕ} (this : Completion profile share S g result c' e')
    (ht : PrefixTrace profile h g) (hc : AddedCuts h g ≤ c) (he : AddedEvals h g ≤ e) :
    Completion profile share S h result (c+c') (e+e') := by
  refine ⟨ht.trans this.trace, this.division, this.share_le, this.known, ?_, ?_⟩
  · rw [ht.addedCuts_trans this.trace]
    exact Nat.add_le_add hc this.cut_le
  · rw [ht.addedEvals_trans this.trace]
    exact Nat.add_le_add he this.eval_le

private def stageLog (n : ℕ) : ℕ := Nat.clog 2 (n+1)

private def StageCutBudget (continuation P k : ℕ) : ℕ :=
  continuation*k + 64*P*(k/(P/8)-1)

private def StageEvalBudget (continuation P k n : ℕ) : ℕ :=
  continuation*k + 101*k*(k/(P/8))*stageLog n

set_option maxHeartbeats 1000000 in
private theorem runStage_spec {n : ℕ} (share : ℝ) (P : ℕ) (hP : 16 ≤ P)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (finish : Subsistence n → IntervalProgram n (Division n))
    (C E : ℕ)
    (hfinish : ∀ S : Subsistence n, S.Valid profile share → S.roster.card ≤ P →
      ∀ h : DetHistory n, BoundaryKnown h S.interval.1 → BoundaryKnown h S.interval.2.1 →
      BoundaryKnown h S.separator →
      Completion profile share S h ((finish S).run oracle h) (C*S.roster.card) (E*S.roster.card))
    (fuel : ℕ) (S : Subsistence n) (hS : S.Valid profile share)
    (hf : S.roster.card ≤ fuel) (hk : S.roster.card ≤ P^2)
    (h : DetHistory n) (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hw : BoundaryKnown h S.separator) :
    Completion profile share S h ((runStage share P finish fuel S).run oracle h)
      (StageCutBudget C P S.roster.card) (StageEvalBudget E P S.roster.card n) := by
  let batch := P/8
  obtain ⟨hbatch, hPbatch, hsmall⟩ := batch_arithmetic P hP
  have hn (T : Subsistence n) (hv : T.Valid profile share) : 0 < T.roster.card :=
    Finset.card_pos.mpr (hv.2.1.mono Finset.subset_union_left)
  induction fuel generalizing S h with
  | zero => have := hn S hS; omega
  | succ fuel ih =>
    by_cases hstop : S.roster.card ≤ P
    · simp only [runStage, ite_eq_left hstop]
      exact (hfinish S hS hstop h hl hr hw).weaken
        (by simp [StageCutBudget]) (by simp [StageEvalBudget])
    let k := S.roster.card
    let L := stageLog n
    have hkn : k ≤ n := by simpa using Finset.card_le_univ S.roster
    have hL : 1 ≤ L := by
      have hn' : 0 < n := (hn S hS).trans_le hkn
      have hh := (Nat.clog_le_iff_le_pow (x := n+1) (y := 0) (by decide : 1 < 2))
      norm_num at hh
      dsimp [L, stageLog]
      omega
    let divide (T : Subsistence n) : IntervalProgram n (Division n) :=
      (splitSubsistence T share batch).bind fun (left, right) =>
        (runStage share P finish fuel left).bind fun a =>
          (runStage share P finish fuel right).bind fun b =>
            .done (Concatenation.append a b)
    have hdivide (T : Subsistence n) (hT : T.Valid profile share) (hcard : T.roster.card ≤ k)
        (hsmallT : 2*batch+1 ≤ T.full.card) (g : DetHistory n)
        (ht0 : PrefixTrace profile h g) (hc0 : AddedCuts h g ≤ P) (he0 : AddedEvals h g ≤ k)
        (hgL : BoundaryKnown g T.interval.1) (hgR : BoundaryKnown g T.interval.2.1)
        (hgW : BoundaryKnown g T.separator) :
        Completion profile share T h ((divide T).run oracle g)
          (StageCutBudget C P k) (StageEvalBudget E P k n) ∧
        PrefixTrace profile g ((divide T).run oracle g).2 := by
      let cut := (splitSubsistence T share batch).run oracle g
      let A := cut.1.1
      let B := cut.1.2
      obtain ⟨ht, hA, hB, hdis, hunion, hsep, hcover, hmin, hcut, heval,
        hAL, hAR, hBL, hBR, hAW, hBW⟩ :=
        splitSubsistence_spec T share batch profile hT hbatch hsmallT oracle ho g hgL hgR hgW
      let p := A.roster.card
      let q := B.roster.card
      have hbmin : batch ≤ min p q := hmin
      obtain ⟨hp, hq⟩ := Nat.le_min.mp hbmin
      have hsum : p + q = T.roster.card := by
        change A.roster.card + B.roster.card = _
        rw [← Finset.card_union_of_disjoint hdis, hunion]
      have hsum' : p+q ≤ k := hsum.trans_le hcard
      have hp' : p ≤ fuel := by have : k ≤ fuel+1 := hf; omega
      have hq' : q ≤ fuel := by have : k ≤ fuel+1 := hf; omega
      let a := (runStage share P finish fuel A).run oracle cut.2
      have outputA := ih A hA hp' (by change p ≤ P^2; omega) cut.2 hAL hAR hAW
      let b := (runStage share P finish fuel B).run oracle a.2
      have outputB := ih B hB hq' (by change q ≤ P^2; omega) a.2
        (outputA.trace.preservesKnown hBL) (outputA.trace.preservesKnown hBR)
        (outputA.trace.preservesKnown hBW)
      have merged := Completion.join (S := T) outputA outputB hdis hunion hsep hcover
      have hlog : Nat.clog 2 (min p q+1) ≤ 2*P :=
        stage_log_bound P (min p q) (by omega)
      have hBatchP : batch ≤ P := by dsimp [batch]; omega
      have hcut' : AddedCuts h cut.2 ≤ 64*P := by
        have hsplit : AddedCuts g cut.2 ≤ 3*batch + 6*Nat.clog 2 (min p q+1) + 18 := hcut
        have htraceAdd : AddedCuts h cut.2 = AddedCuts h g + AddedCuts g cut.2 :=
          ht0.addedCuts_trans ht
        omega
      have hlogB : Nat.clog 2 (batch+1) ≤ L := Nat.clog_mono_right _ (by omega)
      have hlogS : Nat.clog 2 (min p q+1) ≤ L := Nat.clog_mono_right _ (by omega)
      have heval' : AddedEvals h cut.2 ≤ 101*k*L := by
        have hsplit : AddedEvals g cut.2 ≤ 50*T.roster.card*
            (Nat.clog 2 (batch+1)+Nat.clog 2 (min p q+1)) := heval
        have hscore := Nat.mul_le_mul (Nat.mul_le_mul_left 50 hcard)
          (Nat.add_le_add hlogB hlogS)
        have hkL : k ≤ k*L := by simpa using Nat.mul_le_mul_left k hL
        have htraceAdd : AddedEvals h cut.2 = AddedEvals h g + AddedEvals g cut.2 :=
          ht0.addedEvals_trans ht
        nlinarith
      have final := merged.withTrace (ht0.trans ht) hcut' heval'
      have hstageC := stage_cuts_charge P batch p q k (by omega) hp hq hsum'
      have hstageE := stage_evals_charge L batch p q k (by omega) hp hq hsum'
      have hcommonC := Nat.mul_le_mul_left C hsum'
      have hcommonE := Nat.mul_le_mul_left E hsum'
      have outCut : 64*P+(StageCutBudget C P p+StageCutBudget C P q) ≤ StageCutBudget C P k := by
        dsimp [StageCutBudget, batch] at *
        nlinarith
      have outEval : 101*k*L+(StageEvalBudget E P p n+StageEvalBudget E P q n) ≤ StageEvalBudget E P k n := by
        dsimp [StageEvalBudget, batch] at *
        nlinarith
      have hresult : (divide T).run oracle g = (Concatenation.append a.1 b.1, b.2) := by
        simp only [divide, IntervalProgram.run_bind, IntervalProgram.run]
        rfl
      rw [hresult]
      exact ⟨final.weaken outCut outEval, ht.trans merged.trace⟩
    simp only [runStage, ite_eq_right hstop]
    by_cases hs : 2*batch+1 ≤ S.full.card
    · rw [ite_eq_left hs]
      have H := hdivide S hS le_rfl hs h (.nil h) (by simp [AddedCuts]) (by simp [AddedEvals])
        hl hr hw
      exact H.1
    · rw [ite_eq_right hs, IntervalProgram.run_bind]
      let first := (allocatePrefix S share).run oracle h
      have hbig : 2 ≤ S.roster.card := by omega
      obtain ⟨i, I, T, hresult, ht, hi, ha, hb, hsep, hcover, hval, hT,
        hiL, hiR, hTL, hTR, hTW, hc, he⟩ :=
        allocatePrefix_spec S share profile hS hbig oracle ho h hl hr hw
      have hiS : i ∈ S.roster := Finset.mem_union_left _ hi
      have hTc : T.roster.card = k-1 := by rw [ha, Finset.card_erase_of_mem hiS]
      have hTfull : T.full.card = k-1 := by
        change (T.full ∪ T.remaining).card = k-1 at hTc
        simpa [hb] using hTc
      have hTbatch : 2*batch+1 ≤ T.full.card := by
        have hlarge : P < k := lt_of_not_ge hstop
        omega
      have hC0 : AddedCuts h first.2 ≤ P := hc.trans (by omega)
      have hE0 : AddedEvals h first.2 ≤ k := he.trans
        (Finset.card_le_card (Finset.subset_union_left : S.full ⊆ S.roster))
      obtain ⟨output, tailTrace⟩ := hdivide T hT (by omega) hTbatch first.2 ht hC0 hE0 hTL hTR hTW
      let b := (divide T).run oracle first.2
      let a := LocalDivision.singleton i I
      have hdis : Disjoint ({i} : Finset (Agent n)) T.roster := by rw [ha]; simp
      have hunion : ({i} : Finset (Agent n)) ∪ T.roster = S.roster := by
        rw [ha, Finset.singleton_union, Finset.insert_erase hiS]
      have haDiv := LocalDivision.singleton_spec i I
      have haShare := singleton_meets hval
      have haKnown : DivisionKnown a first.2 := fun _ => ⟨hiL, hiR⟩
      rw [hresult]
      dsimp only
      change Completion profile share S h
        (((divide T).bind fun D => .done (Concatenation.append a D)).run oracle first.2)
        (StageCutBudget C P k) (StageEvalBudget E P k n)
      rw [IntervalProgram.run_bind]
      change Completion profile share S h (Concatenation.append a b.1, b.2)
        (StageCutBudget C P k) (StageEvalBudget E P k n)
      exact ⟨output.trace, hunion ▸ haDiv.append output.division hdis hsep hcover,
        hunion ▸ append_meets hdis haDiv output.division haShare output.share_le,
        append_known tailTrace haKnown output.known, output.cut_le, output.eval_le⟩

private theorem cuts_per_stage (C P k : ℕ) (hP : 16 ≤ P) :
    StageCutBudget C P k ≤ (C+1024)*k := by
  let b := P/8
  have hP' : P ≤ 16*b := (batch_arithmetic P hP).2.1
  have hd : b*(k/b-1) ≤ k := by
    calc
      b*(k/b-1) ≤ b*(k/b) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (k/b)*b := Nat.mul_comm _ _
      _ ≤ k := Nat.div_mul_le_self _ _
  have hfirst := Nat.mul_le_mul_right (k/b-1) hP'
  have hsecond := Nat.mul_le_mul_left 16 hd
  have ht : P*(k/b-1) ≤ 16*k := by nlinarith
  have hc := Nat.mul_le_mul_left 64 ht
  change C*k + 64*P*(k/b-1) ≤ _
  nlinarith

private theorem evals_per_stage (E P k n M : ℕ) (hP : 16 ≤ P) (hk : k ≤ M*P) :
    StageEvalBudget E P k n ≤ (E+1616*M*stageLog n)*k := by
  let b := P/8
  have hb : 0 < b := (batch_arithmetic P hP).1
  have hP' : P ≤ 16*b := (batch_arithmetic P hP).2.1
  have hk' : k ≤ (16*M)*b := by
    exact (hk.trans (Nat.mul_le_mul_left M hP')).trans_eq (by ring)
  have hdiv : k/b ≤ 16*M := by
    simpa only [Nat.mul_div_cancel _ hb] using Nat.div_le_div_right (c := b) hk'
  have hm := Nat.mul_le_mul_right (101*k*stageLog n) hdiv
  change E*k + 101*k*(k/b)*stageLog n ≤ _
  nlinarith

set_option maxHeartbeats 1000000 in
private theorem runStages_spec {n : ℕ} (M : ℕ) (hM : 16 ≤ M) (share : ℝ)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (d : ℕ) (S : Subsistence n) (hS : S.Valid profile share)
    (hk : S.roster.card ≤ M^(d+1))
    (h : DetHistory n) (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hw : BoundaryKnown h S.separator) :
    Completion profile share S h ((runStages M share d S).run oracle h)
      ((33+1024*d)*S.roster.card) ((100*M+1616*d*M*stageLog n)*S.roster.card) := by
  induction d generalizing S h with
  | zero =>
    obtain ⟨ht, hd, hm, hw, hc, he⟩ := lateEarly_bound S share profile hS oracle ho h hl hr hw
    simp only [runStages, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    refine ⟨ht, hd, hm, hw, hc.trans ?_, he.trans ?_⟩
    · exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · have hk' : S.roster.card ≤ M := by simpa using hk
      calc
        100*S.roster.card^2 = (100*S.roster.card)*S.roster.card := by ring
        _ ≤ (100*S.roster.card)*M := Nat.mul_le_mul_left _ hk'
        _ = 100*M*S.roster.card := by ring
  | succ d ih =>
    let P := M^(d+1)
    have hpM : M ≤ P := by
      change M ≤ M^(d+1)
      rw [pow_succ]
      have hpos : 0 < M^d := by positivity
      exact Nat.le_mul_of_pos_left _ hpos
    have hP := hM.trans hpM
    have hk' : S.roster.card ≤ M*P := by
      change S.roster.card ≤ M^(d+1+1) at hk
      rw [pow_succ, Nat.mul_comm] at hk
      exact hk
    have hsq : S.roster.card ≤ P^2 := hk'.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hpM)
    let C := 33+1024*d
    let E := 100*M+1616*d*M*stageLog n
    have H := runStage_spec share P hP profile oracle ho (runStages M share d) C E
      (fun T hT hcard g hL hR hW => ih T hT hcard g hL hR hW)
      S.roster.card S hS le_rfl hsq h hl hr hw
    simp only [runStages]
    exact H.weaken
      ((cuts_per_stage C P S.roster.card hP).trans_eq (by dsimp [C]; ring))
      ((evals_per_stage E P S.roster.card n M hP hk').trans_eq (by dsimp [E]; ring))

private def dyadicBase (n d : ℕ) : ℕ := 16 * 2 ^ (Nat.clog 2 n / d + 1)

private theorem dyadicBase_spec {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    let M := dyadicBase n d
    16 ≤ M ∧ n ≤ M^d ∧ M^d ≤ 64^d*n ∧ stageLog n ≤ M*d := by
  let t := Nat.clog 2 n
  let a := t/d+1
  let M := dyadicBase n d
  have hpower : 0 < 2^a := by positivity
  have hM : 16 ≤ M := by dsimp [M, dyadicBase]; nlinarith
  have hnPow : n ≤ 2^t := Nat.le_pow_clog (by decide) _
  have ht : 0 < t := Nat.clog_pos (by decide) (by omega)
  have hTwo : 2^t ≤ 2*n := by
    have hp := (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < n by omega)).le
    have ht' : t.pred+1 = t := Nat.succ_pred_eq_of_pos ht
    rw [← ht', pow_succ']
    exact Nat.mul_le_mul_left _ hp
  have htLow : t+1 ≤ a*d := by
    have rem := Nat.mod_lt t (by omega : 0 < d)
    have hsum := Nat.mod_add_div' t d
    dsimp [a]
    rw [Nat.add_mul, one_mul]
    omega
  have htUp : a*d ≤ t+d := by
    have h := Nat.div_mul_le_self t d
    dsimp [a]
    rw [Nat.add_mul, one_mul]
    omega
  have hnM : n ≤ M^d := by
    calc
      n ≤ 2^t := hnPow
      _ ≤ 2^(a*d) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      _ = (2^a)^d := by rw [pow_mul]
      _ ≤ M^d := Nat.pow_le_pow_left (by change 2^a ≤ 16*2^a; nlinarith) _
  have hMd : M^d ≤ 64^d*n := by
    have htwo : 2 ≤ 2^d := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
    calc
      M^d = 16^d * 2^(a*d) := by change (16*2^a)^d = _; rw [mul_pow, pow_mul]
      _ ≤ 16^d * 2^(t+d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) htUp)
      _ = 32^d * 2^t := by rw [pow_add, show (32 : ℕ) = 16*2 by decide, mul_pow]; ring
      _ ≤ 32^d * (2*n) := Nat.mul_le_mul_left _ hTwo
      _ ≤ 32^d * (2^d*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htwo)
      _ = 64^d * n := by rw [← mul_assoc, ← mul_pow]; rfl
  have hlog : stageLog n ≤ t+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]
    omega
  have ha : a ≤ M := (Nat.le_of_lt a.lt_two_pow_self).trans (by change 2^a ≤ 16*2^a; nlinarith)
  exact ⟨hM, hnM, hMd, (hlog.trans htLow).trans (Nat.mul_le_mul_right _ ha)⟩

private theorem stage_eval_real_bound {n d M : ℕ} {δ : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hMd : M^d ≤ 64^d*n) (hlog : stageLog n ≤ M*d) (hM : 16 ≤ M)
    (hδ : 2 * (d⁻¹ : ℝ) ≤ δ) :
    ((((100*M+1616*(d-1)*M*stageLog n)*n : ℕ) : ℝ)) ≤
      ((100+1616*(d : ℝ)^2)*64^2)*(n : ℝ)^(1+δ) := by
  have hnat : (100*M+1616*(d-1)*M*stageLog n)*n ≤ (100+1616*d^2)*M^2*n := by
    have hmul : 1616*(d-1)*M*stageLog n ≤ 1616*d*M*(M*d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) hlog
    have hx : 100*M ≤ 100*M^2 := by nlinarith
    have h := Nat.mul_le_mul_right n (Nat.add_le_add hx hmul)
    nlinarith
  have hreal : ((M : ℝ)^d) ≤ (64 : ℝ)^d*(n : ℝ) := by exact_mod_cast hMd
  have hMbase : (M : ℝ) ≤ 64*(n : ℝ)^(d⁻¹ : ℝ) := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ (M : ℝ)^d) hreal
      (by positivity : 0 ≤ (d⁻¹ : ℝ))
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg M) (by omega),
      Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast (by norm_num : 0 ≤ (64 : ℝ)) (by omega)] at H
    exact H
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsq : (M : ℝ)^2*(n : ℝ) ≤ 64^2*(n : ℝ)^(1+δ) := by
    calc
      _ ≤ (64*(n : ℝ)^(d⁻¹ : ℝ))^2*n := by gcongr
      _ = 64^2*(n : ℝ)^(1+2*(d⁻¹ : ℝ)) := by
        rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast (Nat.cast_nonneg n) (d⁻¹ : ℝ) 2]
        congr 1
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
        congr 1
        norm_num
        ring
      _ ≤ _ := by gcongr
  exact (by exact_mod_cast hnat : (_ : ℝ) ≤ (100+1616*(d : ℝ)^2)*(M : ℝ)^2*(n : ℝ)).trans
    (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (by positivity))

private theorem exact_raw_family (δ : ℝ) (hδ : 0 < δ) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ tree : IntervalProgram n (Division n),
        CopiesReplay.RawCakeCorrect tree (C*n) (E*(n : ℝ)^(1+δ)) := by
  let d := max 1 ⌈2 / δ⌉₊
  have hd : 1 ≤ d := le_max_left _ _
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hexp : 2 * (d⁻¹ : ℝ) ≤ δ := by
    have hD : (2 : ℝ)/δ ≤ d := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right 1 ⌈2 / δ⌉₊))
    have hh := (div_le_iff₀ hδ).1 hD
    rw [← div_eq_mul_inv, div_le_iff₀ hdR, mul_comm]
    exact hh
  let C : ℝ := 33+1024*(d : ℝ)
  let E : ℝ := (100+1616*(d : ℝ)^2)*64^2
  refine ⟨C, E, by positivity, by positivity, ?_⟩
  intro n hn
  let M := dyadicBase n d
  obtain ⟨hM, hsize, hMpow, hlog⟩ := dyadicBase_spec hn hd
  let S := wholeInstance n
  let share := 1 / (n : ℝ)
  have hcard : S.roster.card = n := by simp [S, wholeInstance, Subsistence.roster]
  have hsize' : S.roster.card ≤ M^(d-1+1) := by
    rw [hcard, Nat.sub_add_cancel hd]
    exact hsize
  refine ⟨runStages M share (d-1) S, ?_⟩
  intro profile oracle ho
  have out := runStages_spec M hM share profile oracle
    ho (d-1) S (wholeInstance_valid (by omega) profile)
    hsize' [] (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have hk := out.known
  have hsol := out.division
  refine ⟨out.trace, whole_complete hsol, ?_, hsol.1, hk, ?_, ?_⟩
  · intro i
    exact by simpa [ApproxProportional, cakeProfile, share] using
      out.share_le i (by simp [S, wholeInstance, Subsistence.roster])
  · have hc := out.cut_le
    rw [hcard] at hc
    have hcost := hc.trans (show (33+1024*(d-1))*n ≤ (33+1024*d)*n from by gcongr; omega)
    dsimp [C]
    exact_mod_cast hcost
  · have he := out.eval_le
    rw [hcard] at he
    have hf := stage_eval_real_bound hn hd hMpow hlog hM hexp
    exact (by exact_mod_cast he : (_ : ℝ) ≤ _).trans hf

theorem exact_cake_tradeoff (δ : ℝ) (hδ : 0 < δ) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ n : ℕ, 2 ≤ n →
      DetUpper (n := n) (fun _ => True) .cake 0 true (C*n) (E*(n : ℝ)^(1+δ)) := by
  obtain ⟨C, E, hC, hE, H⟩ := exact_raw_family δ hδ
  refine ⟨C,E,hC,hE,?_⟩
  intro n hn
  obtain ⟨_, spec⟩ := H n hn
  exact CopiesReplay.cakeUpper spec

theorem exact_tradeoff : ExactTradeoff := by
  intro δ hδ kind
  obtain ⟨C,E,hC,hE,H⟩ := exact_raw_family δ hδ
  refine ⟨C,E,hC,hE,?_⟩
  intro n hn
  obtain ⟨_, spec⟩ := H n hn
  cases kind with
  | cake => exact CopiesReplay.cakeUpper spec
  | burntCake => exact CopiesReplay.burntUpper hn spec

end CutEvalTradeoff.Upper
