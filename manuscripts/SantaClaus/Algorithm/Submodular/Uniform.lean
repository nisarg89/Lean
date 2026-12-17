import SantaClaus.Algorithm.Submodular.Iteration
import Algorithms.SC.FiniteProgram
import Algorithms.SC.Padding
import SantaClaus.Algorithm.Uniform
import SantaClaus.Algorithm.Rates
import SantaClaus.Algorithm.Depth

/-! One compiled value-query program for all parameter choices. -/
noncomputable section
namespace SantaClaus.Submodular

def Mode.valid : Mode → Prop
  | .depth b => 1 ≤ b
  | .automatic => True

def Mode.actualDepth (n : ℕ) : Mode → ℕ
  | .depth b => min b (roundsLog n)
  | .automatic => min (chosenDepth n) (roundsLog n)


/-- A program reading the unary header of the binary-parameter frame can stop
once it has seen more digits than the agent count contains. -/
theorem depth_saturates_past_agent_bits {n b : ℕ} (hn : 2 ≤ n)
    (longer : (natBits n).length < (natBits b).length) :
    (Mode.depth b).actualDepth n = (Mode.depth n).actualDepth n := by
  have ordered : n ≤ b := by
    by_contra! reverse
    simp only [natBits, Nat.size_eq_bits_len] at longer
    exact (not_le_of_gt longer) (Nat.size_le_size reverse.le)
  have cap := roundsLog_le_agents hn
  change min b (roundsLog n) = min n (roundsLog n)
  rw [min_eq_right (cap.trans ordered), min_eq_right cap]

def singleAllocation (I : SMInst) : SMAlloc I := fun _ => some ⟨0, I.hn⟩

/-- The single-agent branch ignores the full suffix, including the binary parameter. -/
def SingleAgentFast (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ (I : SMInst), I.n = 1 → ∀ suffix : Word,
    OracleRuns P (valueOracle I) (pack [natBits I.n, natBits I.m] ++ suffix)
      (smOut I (singleAllocation I)) 0 ((C : ℝ) * ((I.m : ℝ) + 1) ^ d)

def OracleCore (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ (I : SMInst) (mode : Mode), mode.valid →
    let h := mode.actualDepth I.n
    let e := d * h
    OracleApprox P I (publicInput I.n I.m mode) (2 * (lossSC I.n h : ℝ))
      ((C : ℝ) * (I.n : ℝ) ^ e * ((I.m : ℝ) + 1) ^ d)
      ((C : ℝ) * (I.n : ℝ) ^ e * ((I.m : ℝ) + I.B + 1) ^ d)

/-- When there is one agent, giving that agent every item attains the optimum
for any monotone valuation. -/
theorem singleAllocation_opt (I : SMInst) (hn : I.n = 1) :
    smScore I (singleAllocation I) = smOpt I := by
  obtain ⟨best, optimum⟩ := smOpt_attained I
  apply le_antisymm (smScore_le_smOpt I _)
  rw [← optimum, le_smScore_iff]
  intro i
  have index : i = ⟨0, I.hn⟩ := Fin.ext (show i.val = 0 from by omega)
  have bundle : smBundle I (singleAllocation I) i = Finset.univ := by
    unfold smBundle
    ext g
    simp [singleAllocation, index]
  rw [bundle]
  exact (smScore_le I best i).trans ((I.valuation i).monotone (Finset.subset_univ _))

/-- Any allocation dominating all successful trial replies has the uniform
factor, including the instance on which the empty schedule suffices. -/
theorem verifiedTrialFactor (I : SMInst) (h : ℕ)
    (loss : (0 : ℚ) < lossSC I.n h) (selected : SMAlloc I)
    (results : ℚ → Option (SMAlloc I))
    (guaranteed : ∀ T ∈ targetTrials I, targetGuarantee I h T (results T))
    (best : ∀ T ∈ targetTrials I, ∀ a, results T = some a → smScore I a ≤ smScore I selected) :
    (smOpt I : ℝ) ≤ 2 * (lossSC I.n h : ℝ) * (smScore I selected : ℝ) := by
  have selected_nonneg : 0 ≤ smScore I selected :=
    (le_smScore_iff I selected 0).mpr fun i => (I.valuation i).nonneg _
  by_cases positive : 0 < smOpt I
  · obtain ⟨T, member, near, admissible⟩ := trial_good I positive
    have good := guaranteed T member
    cases result : results T with
    | none =>
      rw [result] at good
      exact ((not_lt_of_ge admissible) good).elim
    | some a =>
      rw [result] at good
      change T / (lossSC I.n h : ℚ) ≤ smScore I a at good
      have improvement := good.trans (best T member a result)
      have score := (div_le_iff₀ loss).mp improvement
      have expected : smOpt I ≤ 2 * (lossSC I.n h : ℚ) * smScore I selected := by
        nlinarith only [near, score]
      exact_mod_cast expected
  · have hz : (smOpt I : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt positive
    have hscore : (0 : ℝ) ≤ smScore I selected := by exact_mod_cast selected_nonneg
    exact hz.trans (by positivity)

theorem targetTrials_pos (I : SMInst) {T : ℚ} (member : T ∈ targetTrials I) : 0 < T := by
  unfold targetTrials at member
  split at member
  · simp at member
  · rename_i nonzero
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    have positive : 0 < singletonThreshold I :=
      lt_of_le_of_ne (singletonThreshold_bounds I).1 (Ne.symm nonzero)
    exact mul_pos (by positivity) positive

private theorem oracleApprox_mono {P : OracleProgram} {I : SMInst} {input : Word}
    {factor queries time factor' queries' time' : ℝ}
    (h : OracleApprox P I input factor queries time)
    (hf : factor ≤ factor') (hq : queries ≤ queries') (ht : time ≤ time') :
    OracleApprox P I input factor' queries' time' := by
  obtain ⟨a, calls, bounded, runs, approximation⟩ := h
  have score_nonneg : (0 : ℝ) ≤ smScore I a := by
    exact_mod_cast (le_smScore_iff I a 0).mpr (fun i => (I.valuation i).nonneg _)
  exact ⟨a, calls, bounded.trans hq, runs.mono ht,
    approximation.trans (mul_le_mul_of_nonneg_right hf score_nonneg)⟩

private theorem loss_factor_all {n b : ℕ} (hn : 0 < n) (hb : 1 ≤ b) :
    2 * (lossSC n (min b (roundsLog n)) : ℝ) ≤
      2^40 * ((n : ℝ) ^ (1 / (b : ℝ)) + lg n ^ 3) := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with eq | hn'
  · subst n
    have rounds : roundsLog 1 = 1 := by rw [roundsLog_eq]; decide
    rw [rounds, min_eq_right hb]
    norm_num [lossSC, congestionSC, rounds, lg]
  · exact loss_factor hn' hb

private theorem resource_bound {n C d h K s : ℕ} {exponent : ℝ} (hn : 0 < n)
    (constant : C ≤ K) (power : ((d * h : ℕ) : ℝ) ≤ exponent) :
    (C : ℝ) * (n : ℝ) ^ (d * h) * ((s : ℝ) + 1) ^ d ≤
      (K : ℝ) * (n : ℝ) ^ exponent * ((s : ℝ) + 1) ^ d := by
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by exact_mod_cast constant)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) power)
      (by positivity) (by positivity)) (by positivity)

theorem oracleUniform (P : OracleProgram) (C d : ℕ) (hc : OracleCore P C d) :
    ∃ C' d' : ℕ, 0 < C' ∧ Uniform P C' d' := by
  let K := C + d + 2 ^ 40
  refine ⟨K, d, by positivity, fun b hb I => ?_⟩
  have run := hc I (.depth b) hb
  have hn : (1 : ℝ) ≤ I.n := by exact_mod_cast I.hn
  have hl : 0 ≤ lg I.n := Real.logb_nonneg (by norm_num) hn
  have scaled : ((d * min b (roundsLog I.n) : ℕ) : ℝ) ≤ (K : ℝ) * b := by
    exact_mod_cast (Nat.mul_le_mul (show d ≤ K by dsimp [K]; omega) (min_le_left _ _))
  have constant : C ≤ K := by dsimp [K]; omega
  have factor :
      2 * (lossSC I.n (min b (roundsLog I.n)) : ℝ) ≤ (Clause.uniform b).factor K I.n := by
    apply (loss_factor_all I.hn hb).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have bound : 2 ^ 40 ≤ K := by dsimp [K]; omega
    exact_mod_cast bound
  refine oracleApprox_mono run factor ?_ ?_
  · exact resource_bound (s := I.m) I.hn constant scaled
  · simpa only [Mode.actualDepth, Clause.bound, Clause.exponent, Nat.cast_add, add_assoc] using
      resource_bound (s := I.m + I.B) I.hn constant scaled

-- uses: oracleUniform fixed_accuracy_rates
theorem oracleFixed (P : OracleProgram) (C d : ℕ) (hc : OracleCore P C d) :
    ∃ C' d' : ℕ, 0 < C' ∧ Fixed P C' d' := by
  obtain ⟨coef, power, positive, uniform⟩ := oracleUniform P C d hc
  let K := 217 * coef
  refine ⟨K, power, by positivity, fun ε εpos εle I => ?_⟩
  obtain ⟨depth_pos, depth_le, approximation⟩ := fixed_accuracy_rates εpos εle I.hn
  let b := ⌈1 / ε⌉₊
  have run := uniform b depth_pos I
  have coefficient : (coef : ℝ) ≤ K := by exact_mod_cast (show coef ≤ K by dsimp [K]; omega)
  have exponent : (Clause.uniform b).exponent coef I.n ≤ (Clause.fixed ε).exponent K I.n := by
    calc
      _ ≤ (coef : ℝ) * (2 / ε) := mul_le_mul_of_nonneg_left depth_le (by positivity)
      _ = (2 * (coef : ℝ)) / ε := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (by exact_mod_cast (show 2 * coef ≤ K by dsimp [K]; omega)) εpos.le
  have factor : (Clause.uniform b).factor coef I.n ≤ (Clause.fixed ε).factor K I.n := by
    calc
      _ ≤ (coef : ℝ) * (217 * (1 / ε) ^ 3 * (I.n : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left approximation (by positivity)
      _ = _ := by simp only [Clause.factor, K, Nat.cast_mul, Nat.cast_ofNat]; ring
  have bound (size : ℕ) : (Clause.uniform b).bound coef power I.n size ≤
      (Clause.fixed ε).bound K power I.n size :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul coefficient (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast I.hn) exponent) (by positivity) (by positivity)) (by positivity)
  exact oracleApprox_mono run factor (bound _) (bound _)

-- uses: chosenDepth_rates
theorem oracleQuasi (P : OracleProgram) (C d : ℕ) (hc : OracleCore P C d) :
    ∃ C' d' : ℕ, 0 < C' ∧ Quasi P C' d' := by
  let K := C + 4 * d + 5 * 2 ^ 40
  refine ⟨K, d, by positivity, fun I => ?_⟩
  obtain ⟨depth_pos, depth_factor, depth_exponent⟩ := chosenDepth_rates I.hn
  have run := hc I .automatic trivial
  let L := lg (2 * (I.n : ℝ))
  let denominator := max 1 (lg L)
  have log_pos : 1 ≤ L := (roundsLog_bounds I.hn).1
  have ratio_nonneg : 0 ≤ L / denominator :=
    div_nonneg (by linarith) (le_trans zero_le_one (le_max_left _ _))
  have scaled : ((d * min (chosenDepth I.n) (roundsLog I.n) : ℕ) : ℝ) ≤
      (Clause.quasi).exponent K I.n := by
    calc
      _ ≤ (d : ℝ) * (chosenDepth I.n : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left d (min_le_left (chosenDepth I.n) (roundsLog I.n))
      _ ≤ (d : ℝ) * (4 * L / denominator) :=
        mul_le_mul_of_nonneg_left depth_exponent (by positivity)
      _ = (4 * (d : ℝ)) * (L / denominator) := by ring
      _ ≤ (K : ℝ) * (L / denominator) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 4 * d ≤ K by dsimp [K]; omega)) ratio_nonneg
      _ = _ := by change _ = (K : ℝ) * L / denominator; ring
  have constant : C ≤ K := by dsimp [K]; omega
  have factor : 2 * (lossSC I.n (min (chosenDepth I.n) (roundsLog I.n)) : ℝ) ≤
      (Clause.quasi).factor K I.n := by
    calc
      _ ≤ 2 ^ 40 * ((I.n : ℝ) ^ (1 / (chosenDepth I.n : ℝ)) + lg I.n ^ 3) :=
        loss_factor_all I.hn depth_pos
      _ ≤ 2 ^ 40 * (5 * L ^ 3) := mul_le_mul_of_nonneg_left depth_factor (by positivity)
      _ = (5 * 2 ^ 40) * L ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 5 * 2 ^ 40 ≤ K by dsimp [K]; omega)) (by positivity)
  refine oracleApprox_mono run factor ?_ ?_
  · exact resource_bound (s := I.m) I.hn constant scaled
  · simpa only [Mode.actualDepth, Clause.bound, Nat.cast_add, add_assoc] using
      resource_bound (s := I.m + I.B) I.hn constant scaled


namespace NativePrefix

set_option backward.isDefEq.respectTransparency false in
private inductive Lane
  | agentSingle | agentMany | goodsSingle | goodsMany | accuracy
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
private inductive Phase
  | start | afterFirst
  | header (lane : Lane) | body (lane : Lane)
  | flagStart | flagDelimiter | flagValue
  deriving DecidableEq, Fintype

private def stackState {α : Type} (source pending limit : α) : Fin 3 → α :=
  ![source, pending, limit]

private def afterBody : Lane → Option Phase
  | .agentSingle => some (.header .goodsSingle)
  | .agentMany => some (.header .goodsMany)
  | .goodsSingle => none
  | .goodsMany => some .flagStart
  | .accuracy => none

private def updateLimit : Lane → StackAction
  | .agentMany => .push true
  | .accuracy => .pop
  | _ => .keep

private def program : FiniteProgram Phase (Fin 3) where
  start := .start
  input := 0
  step phase top :=
    match phase with
    | .start =>
      if top 0 = some true then
        (some .afterFirst, stackState .pop (.push true) (.push true), some true)
      else
        (none, stackState .keep .keep .keep, none)
    | .afterFirst =>
      match top 0 with
      | some true => (some (.header .agentMany), stackState .pop (.push true) (.push true), some true)
      | some false => (some (.body .agentSingle), stackState .pop .keep .keep, some false)
      | none => (none, stackState .keep .keep .keep, none)
    | .header lane =>
      match top 0 with
      | some true =>
        if lane = .accuracy ∧ top 2 = none then
          (none, stackState .pop .keep .keep, some true)
        else
          (some (.header lane), stackState .pop (.push true) (updateLimit lane), some true)
      | some false => (some (.body lane), stackState .pop .keep .keep, some false)
      | none => (none, stackState .keep .keep .keep, none)
    | .body lane =>
      match top 1, top 0 with
      | none, _ => (afterBody lane, stackState .keep .keep .keep, none)
      | some _, some bit => (some (.body lane), stackState .pop .pop .keep, some bit)
      | _, _ => (none, stackState .keep .keep .keep, none)
    | .flagStart => (some .flagDelimiter, stackState .pop .keep .keep, top 0)
    | .flagDelimiter => (some .flagValue, stackState .pop .keep .keep, top 0)
    | .flagValue =>
      (if top 0 = some true then some (.header .accuracy) else none, stackState .pop .keep .keep, top 0)

def clipInput : Machine := program.compile

private theorem stacks_congr {α : Type} (source pending : Fin 3 → α)
    (h₀ : source 0 = pending 0) (h₁ : source 1 = pending 1) (h₂ : source 2 = pending 2) :
    source = pending := by
  funext i
  fin_cases i <;> assumption

private theorem readBody (lane : Lane) (body rest r cap : Word) {result : Word} {t : ℕ}
    (next : program.Done (afterBody lane) (stackState rest [] cap) (body.reverse ++ r) result t) :
    program.Done (some (.body lane)) (stackState (body ++ rest) (List.replicate body.length true) cap)
      r result (t + body.length + 1) := by
  induction body generalizing r with
  | nil =>
    apply FiniteProgram.Done.step
    convert next using 1
    all_goals try (simp [FiniteProgram.transition, program, stackState, StackAction.apply])
    apply stacks_congr <;> rfl
  | cons bit body ih =>
    have tail := ih (r := bit :: r) (by simpa [List.reverse_cons, List.append_assoc] using next)
    rw [show t + (bit :: body).length + 1 = t + body.length + 1 + 1 by simp; omega]
    apply FiniteProgram.Done.step
    convert tail using 1
    all_goals try (simp [FiniteProgram.transition, program, stackState, StackAction.apply,
      List.replicate_succ])
    apply stacks_congr <;> rfl

private def countAfter (lane : Lane) (steps cap : ℕ) : ℕ :=
  match lane with
  | .agentMany => cap + steps
  | .accuracy => cap - steps
  | _ => cap

private theorem readTrue (lane : Lane) (steps pending cap : ℕ) (rest r : Word)
    {result : Word} {t : ℕ} (permit : lane = .accuracy → steps ≤ cap)
    (next : program.Done (some (.header lane))
      (stackState rest (List.replicate (pending + steps) true) (List.replicate (countAfter lane steps cap) true))
      (List.replicate steps true ++ r) result t) :
    program.Done (some (.header lane)) (stackState (List.replicate steps true ++ rest)
      (List.replicate pending true) (List.replicate cap true)) r result (t + steps) := by
  induction steps generalizing pending cap r with
  | zero =>
    cases lane <;> simpa [countAfter] using next
  | succ steps ih =>
    have perm : lane = .accuracy → steps + 1 ≤ cap := permit
    have capPositive (accuracy : lane = .accuracy) : 0 < cap :=
      (Nat.succ_pos steps).trans_le (perm accuracy)
    let cap' := countAfter lane 1 cap
    have remaining : lane = .accuracy → steps ≤ cap' := by
      intro h
      subst lane
      simp only [cap', countAfter]
      have := perm rfl
      omega
    have counter : countAfter lane steps cap' = countAfter lane (steps+1) cap := by
      cases lane <;> simp [cap', countAfter] <;> omega
    have tail := ih (pending + 1) cap' (true :: r) remaining (by
      simpa only [counter, show pending+1+steps = pending+(steps+1) by omega,
        List.replicate_succ', List.append_assoc, List.singleton_append] using next)
    rw [show t + Nat.succ steps = t+steps+1 by omega]
    apply FiniteProgram.Done.step
    have permitted : ¬ (lane = .accuracy ∧ cap = 0) := fun h =>
      (capPositive h.1).ne' h.2
    convert tail using 1
    · simp [FiniteProgram.transition, program, stackState, List.replicate_succ, permitted]
    · apply stacks_congr
      · simp [FiniteProgram.transition, program, stackState, List.replicate_succ, permitted,
          StackAction.apply]
      · simp [FiniteProgram.transition, program, stackState, List.replicate_succ, permitted,
          StackAction.apply]
      · cases lane <;> simp [FiniteProgram.transition, program, stackState, List.replicate_succ,
          StackAction.apply, updateLimit, cap', countAfter]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (capPositive rfl).ne'
        simp [List.replicate_succ]
    · simp [FiniteProgram.transition, program, stackState, List.replicate_succ, permitted]


private theorem reverse_frame (bits r : Word) :
    (frame bits).reverse ++ r = bits.reverse ++ false :: (List.replicate bits.length true ++ r) := by
  simp [frame, List.reverse_append, List.append_assoc]

private theorem readField (lane : Lane) (bits rest r : Word) (cap : ℕ) {result : Word} {t : ℕ}
    (permit : lane = .accuracy → bits.length ≤ cap)
    (next : program.Done (afterBody lane)
      (stackState rest [] (List.replicate (countAfter lane bits.length cap) true))
        ((frame bits).reverse ++ r) result t) :
    program.Done (some (.header lane))
      (stackState (frame bits ++ rest) [] (List.replicate cap true)) r result (t + 2 * bits.length + 2) := by
  let buffer := List.replicate bits.length true
  let remaining := List.replicate (countAfter lane bits.length cap) true
  have body : program.Done (some (.body lane)) (stackState (bits ++ rest) buffer remaining)
      (false :: (buffer ++ r)) result (t + bits.length + 1) :=
    readBody lane bits rest _ remaining (by simpa only [reverse_frame, buffer, remaining] using next)
  have delimiter : program.Done (some (.header lane)) (stackState (false :: (bits ++ rest)) buffer remaining)
      (buffer ++ r) result ((t + bits.length + 1) + 1) := by
    apply FiniteProgram.Done.step
    convert body using 1
    all_goals try (simp [FiniteProgram.transition, program, stackState, StackAction.apply])
    apply stacks_congr <;> rfl
  convert readTrue lane bits.length 0 cap (false :: (bits ++ rest)) r permit
    (by simpa only [Nat.zero_add, buffer, remaining] using delimiter) using 1
  · simp [frame, List.append_assoc]
  · omega

private theorem readOverflow (bits rest r : Word) (cap : ℕ) (long : cap < bits.length) :
    program.Done (some (.header .accuracy)) (stackState (frame bits ++ rest) [] (List.replicate cap true))
      r (r.reverse ++ List.replicate (cap+1) true) (cap+1) := by
  obtain ⟨extra, hsize⟩ : ∃ extra, bits.length = cap + 1 + extra :=
    ⟨bits.length-(cap+1), by omega⟩
  let leftover := List.replicate extra true ++ false :: (bits ++ rest)
  have stop : program.Done (some (.header .accuracy))
      (stackState (true :: leftover) (List.replicate cap true) [])
      (List.replicate cap true ++ r) (r.reverse ++ List.replicate (cap+1) true) 1 := by
    apply FiniteProgram.Done.step
    apply FiniteProgram.Done.halt
    simp [FiniteProgram.transition, program, stackState, List.reverse_append, List.append_assoc,
      List.replicate_succ']
  convert readTrue .accuracy cap 0 cap (true :: leftover) r (fun _ => le_rfl)
    (by simpa [countAfter] using stop) using 1
  · rw [frame, hsize, show cap + 1 + extra = cap + (extra + 1) by omega, List.replicate_add]
    simp only [List.replicate_succ, List.append_assoc, List.cons_append, List.replicate_zero, leftover]
  · omega

private theorem readFlag (flag : Bool) (rest r : Word) {result : Word} {t : ℕ} {cap : ℕ}
    (next : program.Done (if flag then some (.header .accuracy) else none)
      (stackState rest [] (List.replicate cap true)) ((frame [flag]).reverse ++ r) result t) :
    program.Done (some .flagStart) (stackState (frame [flag] ++ rest) [] (List.replicate cap true))
      r result (t+3) := by
  show program.Done (some .flagStart) (stackState (true :: false :: flag :: rest) [] (List.replicate cap true))
    r result (t+1+1+1)
  apply FiniteProgram.Done.step
  apply FiniteProgram.Done.step
  apply FiniteProgram.Done.step
  convert next using 1
  · cases flag <;> rfl
  · apply stacks_congr <;> rfl
  · cases flag <;> rfl



private theorem readAgentsMany (bits rest r : Word) {result : Word} {t : ℕ}
    (many : 2 ≤ bits.length)
    (next : program.Done (some (.header .goodsMany))
      (stackState rest [] (List.replicate bits.length true))
      ((frame bits).reverse ++ r) result t) :
    program.Done (some .start) (stackState (frame bits ++ rest) [] []) r result
      (t + 2 * bits.length + 2) := by
  let cap := List.replicate bits.length true
  let payload := bits ++ rest
  let more := bits.length - 2
  have count : bits.length = more + 2 := by dsimp [more]; omega
  have body : program.Done (some (.body .agentMany)) (stackState payload cap cap)
      (false :: (cap ++ r)) result (t + bits.length + 1) :=
    readBody Lane.agentMany bits rest _ cap (by simpa only [reverse_frame, cap, afterBody] using next)
  have delimiter : program.Done (some (.header .agentMany)) (stackState (false :: payload) cap cap)
      (cap ++ r) result ((t + bits.length + 1) + 1) := by
    apply FiniteProgram.Done.step
    convert body using 1
    all_goals try (simp [FiniteProgram.transition, program, stackState, StackAction.apply])
    apply stacks_congr <;> rfl
  have extra := readTrue .agentMany more 2 2 (false :: payload) (true :: true :: r)
      (fun never => Lane.noConfusion never) (t := (t + bits.length + 1) + 1) (by
        have hc : 2 + more = bits.length := by omega
        simpa only [countAfter, hc, ← List.append_assoc, ← List.replicate_add,
          show (true :: true :: r) = List.replicate 2 true ++ r from rfl, count, cap]
          using delimiter)
  rw [show t + 2 * bits.length + 2 = (t + bits.length + 1 + 1 + more) + 1 + 1 by omega]
  have assembled : frame bits ++ rest = true :: true :: (List.replicate more true ++ false :: payload) := by
    rw [frame, count]
    simp only [List.replicate_succ, List.cons_append, List.append_assoc, payload]
  rw [assembled]
  apply FiniteProgram.Done.step
  apply FiniteProgram.Done.step
  convert extra using 1 <;> first | rfl | (apply stacks_congr <;> rfl)

private theorem input_ranks (n : ℕ) : (natBits n).length ≤ n := by
  rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem readSingle (m : ℕ) (suffix : Word) :
    Runs clipInput (pack [natBits 1, natBits m] ++ suffix)
      (pack [natBits 1, natBits m]) (2 * (m : ℝ) + 6) := by
  let bytes := natBits m
  let rest := frame bytes ++ suffix
  let result := pack [natBits 1, bytes]
  have one : natBits 1 = [true] := by decide
  have oneFrame : frame (natBits 1) = [true, false, true] := by decide
  have done : program.Done (afterBody .goodsSingle) (stackState suffix [] [true])
      ((frame bytes).reverse ++ (frame (natBits 1)).reverse) result 0 :=
    .halt (by simp [result, pack, List.reverse_append])
  have goods := readField .goodsSingle bytes suffix (frame (natBits 1)).reverse 1
    (fun h => Lane.noConfusion h) (result := result) (t := 0)
    (by simpa only [countAfter, List.replicate_one] using done)
  have body := readBody .agentSingle (natBits 1) rest [false,true] [true]
    (result := result) (t := 0 + 2 * bytes.length + 2) (by
      have mirror : (frame [true]).reverse = [true,false,true] := by decide
      simpa [afterBody, one, mirror, rest] using goods)
  have source : program.Done (some .start)
      (stackState (true :: false :: true :: rest) [] []) [] result
      (((0 + 2 * bytes.length + 2) + (natBits 1).length + 1) + 1 + 1) := by
    apply FiniteProgram.Done.step
    apply FiniteProgram.Done.step
    convert body using 1
    all_goals try (simp [FiniteProgram.transition, program, stackState, one, StackAction.apply])
    apply stacks_congr <;> rfl
  apply Runs.mono (t := ((2 * bytes.length + 6 : ℕ) : ℝ))
  · apply program.runs
    have duration : ((0 + 2 * bytes.length + 2) + (natBits 1).length + 1) + 1 + 1 =
        2 * bytes.length + 6 := by simp [one]
    rw [duration] at source
    convert source using 1
    · rfl
    · funext i
      fin_cases i <;> simp [program, stackState, pack, rest, oneFrame, bytes]
  · have bits : ((natBits m).length : ℝ) ≤ m := by exact_mod_cast input_ranks m
    push_cast
    dsimp [bytes]
    linarith


private def clippedMode (cap : ℕ) : Mode → Word
  | .automatic => frame [false]
  | .depth b =>
    frame [true] ++ if (natBits b).length ≤ cap then frame (natBits b)
      else List.replicate (cap + 1) true

private theorem readMode (mode : Mode) (cap : ℕ) (r : Word) :
    ∃ t ≤ 2 * cap + 5, program.Done (some .flagStart)
      (stackState (pack mode.fields) [] (List.replicate cap true))
      r (r.reverse ++ clippedMode cap mode) t := by
  cases mode with
  | automatic =>
    have finish : program.Done (if false then some (.header .accuracy) else none)
        (stackState [] [] (List.replicate cap true)) ((frame [false]).reverse ++ r)
        (r.reverse ++ frame [false]) 0 := .halt (by simp)
    refine ⟨3, by omega, ?_⟩
    simpa only [Mode.fields, pack, List.flatMap_cons, List.flatMap_nil, clippedMode] using
      readFlag false [] r finish
  | depth b =>
    let digits := natBits b
    let pre := (frame [true]).reverse ++ r
    by_cases fits : digits.length ≤ cap
    · have finish : program.Done (afterBody .accuracy)
          (stackState [] [] (List.replicate (countAfter .accuracy digits.length cap) true))
          ((frame digits).reverse ++ pre) (r.reverse ++ frame [true] ++ frame digits) 0 :=
        .halt (by simp [pre, List.reverse_append, List.append_assoc])
      have read := readField .accuracy digits [] pre cap (fun _ => fits) finish
      have flag := readFlag true (frame digits ++ []) r read
      refine ⟨(0 + 2 * digits.length + 2) + 3, by omega, ?_⟩
      simpa [Mode.fields, pack, clippedMode, digits, fits, List.append_assoc] using flag
    · have read := readOverflow digits [] pre cap (by omega)
      have flag := readFlag true (frame digits ++ []) r read
      refine ⟨(cap + 1) + 3, by omega, ?_⟩
      simpa [Mode.fields, pack, clippedMode, digits, pre, fits, List.reverse_append,
        List.append_assoc] using flag

def clippedPublicInput (n m : ℕ) (mode : Mode) : Word :=
  pack [natBits n, natBits m] ++ clippedMode (natBits n).length mode

theorem clipInput_many (n m : ℕ) (mode : Mode) (many : 2 ≤ n) :
    Runs clipInput (publicInput n m mode) (clippedPublicInput n m mode)
      (4 * (n : ℝ) + 2 * (m : ℝ) + 9) := by
  let a := natBits n
  let b := natBits m
  have width : 2 ≤ a.length := by
    change 2 ≤ (natBits n).length
    rw [natBits, Nat.size_eq_bits_len]
    exact Nat.size_le_size many
  obtain ⟨t, bound, modeDone⟩ := readMode mode a.length ((frame b).reverse ++ (frame a).reverse)
  have mDone := readField .goodsMany b (pack mode.fields) (frame a).reverse a.length
    (fun h => Lane.noConfusion h) (by simpa only [afterBody, countAfter] using modeDone)
  have all := readAgentsMany a (frame b ++ pack mode.fields) [] width
    (by simpa only [List.append_nil] using mDone)
  let time := ((t + 2 * b.length + 2) + 2 * a.length + 2)
  have run : Runs clipInput (publicInput n m mode) (clippedPublicInput n m mode) time := by
    apply program.runs
    convert all using 1
    · rfl
    · funext i
      fin_cases i <;> simp [program, stackState, a, b, publicInput, pack]
    · simp [clippedPublicInput, a, b, pack, List.reverse_append, List.append_assoc]
  apply run.mono
  have ha : (a.length : ℝ) ≤ n := by exact_mod_cast input_ranks n
  have hb : (b.length : ℝ) ≤ m := by exact_mod_cast input_ranks m
  have bt : (t : ℝ) ≤ 2 * a.length + 5 := by exact_mod_cast bound
  dsimp [time]
  push_cast
  linarith



open Complexity FairDivision.Optimization.UniformLaxProgramFP

private theorem initialHeader_length (m : ℕ) :
    (pack [natBits 1, natBits m]).length = 2 * (natBits m).length + 4 := by
  have one : (natBits 1).length = 1 := by decide
  simp [pack, frame, one]
  omega

private theorem singleFinish :
    ∃ (M : Machine) (C d : ℕ), 1 ≤ d ∧ ∀ I : SMInst,
      Runs M (pack [natBits 1, natBits I.m])
        (OracleStep.done (smOut I (singleAllocation I))).encode
        ((C : ℝ) * ((I.m : ℝ) + 1) ^ d) := by
  let getM (w : Word) := fieldAt w 1
  have getM_fp : getM ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  let all (w : Word) := emit List.length (fun _ => frame (natBits 1)) w
  have packAll_fp : all ∈ FP := emit_fp (UnaryFn.length id_mem_FP) (constFn_mem_FP _)
  let finish (w : Word) := (OracleStep.done (all w)).encode
  have finish_fp : finish ∈ FP := by
    unfold finish OracleStep.encode
    apply mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false]))
      (frame_fp packAll_fp))
    intro w
    simp [pack]
  obtain ⟨Read, A, a, read⟩ := runs_of_fp getM_fp
  obtain ⟨Finish, B, b, hFinish⟩ := runs_of_fp finish_fp
  let D := max (max a b) 1
  refine ⟨compose (compose Read decodeUnary) Finish, A * 5 ^ a + B + 13, D,
    le_max_right _ _, fun I => ?_⟩
  let header := pack [natBits 1, natBits I.m]
  let unary := List.replicate I.m true
  let L := (I.m : ℝ) + 1
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) I.m]
  have r := read header
  have hf := hFinish unary
  rw [show getM header = natBits I.m by simp [getM, header, fieldAt_pack]] at r
  have correct : all unary = smOut I (singleAllocation I) := by
    simpa only [all, unary, smOut, singleAllocation, Option.elim_some, Fin.val_mk, zero_add] using
      emit_frames List.length (fun _ => natBits 1) unary
        (fun _ : Fin I.m => natBits 1) (by simp [unary]) (fun _ => rfl)
  rw [show finish unary = (OracleStep.done (smOut I (singleAllocation I))).encode by
    simp only [finish, correct]] at hf
  apply ((r.comp (decodeUnary_bits I.m)).comp hf).mono
  have bits : ((natBits I.m).length : ℝ) ≤ I.m := by exact_mod_cast input_ranks I.m
  have headerLen : (header.length : ℝ) ≤ 4*L := by
    change ((pack [natBits 1, natBits I.m]).length : ℝ) ≤ 4 * L
    rw [initialHeader_length]
    push_cast
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) I.m]
  have decodeTime : (A : ℝ) * (↑header.length + 1) ^ a ≤
      (A : ℝ) * 5 ^ a * L ^ D := by
    calc
      _ ≤ (A : ℝ) * (5 * L) ^ a := by gcongr; linarith
      _ = _ * _ * L ^ a := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  have postTime : (B : ℝ) * L ^ b ≤ (B : ℝ) * L ^ D := by
    gcongr
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hPow : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (le_max_right (max a b) 1)
  have extra := mul_le_mul_of_nonneg_left hPow (show (0 : ℝ) ≤ 13 by norm_num)
  push_cast
  change _ ≤ ((A : ℝ) * 5 ^ a + B + 13) * L ^ D
  simp only [unary, List.length_replicate]
  dsimp [L] at *
  linarith only [bits, decodeTime, postTime, extra, Nat.cast_nonneg (α := ℝ) I.m]

theorem singleAgentPrefixProgram : ∃ (P : OracleProgram) (C d : ℕ), SingleAgentFast P C d := by
  obtain ⟨Finish, C, d, dp, finish⟩ := singleFinish
  let M := compose clipInput Finish
  refine ⟨⟨M, Finish⟩, 3*(C+11), d, fun I one suffix => ?_⟩
  let out := smOut I (singleAllocation I)
  let header := pack [natBits 1, natBits I.m]
  let L := (I.m : ℝ) + 1
  have read := readSingle I.m suffix
  have full := read.comp (finish I)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) I.m]
  have extraPower : L ≤ L ^ d := by simpa only [pow_one] using pow_le_pow_right₀ hL dp
  have htime : (2 * (I.m : ℝ) + 6) + header.length + 1 + (C : ℝ) * L ^ d ≤
      ((C : ℝ) + 11) * L ^ d := by
    have bits : ((natBits I.m).length : ℝ) ≤ I.m := by exact_mod_cast input_ranks I.m
    have sz : (header.length : ℝ) = 2 * (natBits I.m).length + 4 := by
      exact_mod_cast initialHeader_length I.m
    have extra := mul_le_mul_of_nonneg_left extraPower (show (0 : ℝ) ≤ 11 by norm_num)
    dsimp [L] at *
    linarith only [sz, bits, extra, Nat.cast_nonneg (α := ℝ) I.m]
  have hRun : Runs M (header ++ suffix) (OracleStep.done out).encode
      (((C : ℝ) + 11) * L ^ d) := full.mono htime
  obtain ⟨steps, time, exactRun⟩ := hRun.exact
  have output_len : (out.length : ℝ) ≤ (OracleStep.done out).encode.length := by
    exact_mod_cast (show out.length ≤ (OracleStep.done out).encode.length by
      simp [OracleStep.encode, pack, frame]
      omega)
  rw [one]
  refine ⟨[], _, OracleTrace.done exactRun, rfl, ?_⟩
  push_cast
  linarith only [time, output_len, hRun.length_le]



open scoped Classical

private theorem prefixFields (x y : Word) :
    frameBody (frame x ++ y) = x ∧ frameRest (frame x ++ y) = y := by
  have size : frameSize (frame x ++ y) = x.length := by
    unfold frameSize frame
    rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
    simp
  unfold frameBody frameRest
  rw [size, frame, List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
  simp

private def parsedAgents (w : Word) := (frameRest w).length
private def parsedRounds (w : Word) := Nat.clog 2 (2 * parsedAgents w)
private def binaryMode (w : Word) : Prop := (fieldAt (frameBody w) 2)[0]?.getD false = true
private def parsedParameter (w : Word) : ℕ :=
  let bits := fieldAt (frameBody w) 3
  if bits = [] then parsedAgents w else cappedNat bits (parsedRounds w)

private def parsedDepth (w : Word) : ℕ :=
  min (if binaryMode w then parsedParameter w
    else parsedRounds w / max 1 (Nat.clog 2 (parsedRounds w)) + 1) (parsedRounds w)

private theorem parsedDepth_fp : UnaryFn parsedDepth := by
  have agents : UnaryFn parsedAgents := UnaryFn.length frameRest_fp
  have rounds : UnaryFn parsedRounds := (UnaryFn.const 2).clog ((UnaryFn.const 2).mul agents)
  have mode : FPPred binaryMode :=
    FPPred.getBit (fieldAt_fp frameBody_fp (UnaryFn.const 2)) (UnaryFn.const 0)
  let bits (w : Word) := fieldAt (frameBody w) 3
  have bitCode : bits ∈ FP := fieldAt_fp frameBody_fp (UnaryFn.const 3)
  have empty : FPPred (fun w => bits w = []) := by
    obtain ⟨g, fp, exactG⟩ := FPPred.eq (UnaryFn.length bitCode) (UnaryFn.const 0)
    exact ⟨g, fp, fun w => List.length_eq_zero_iff.symm.trans (exactG w)⟩
  have parameter : UnaryFn parsedParameter := UnaryFn.ite empty agents (cappedNat_fp bitCode rounds)
  have auto := (rounds.div ((UnaryFn.const 1).max ((UnaryFn.const 2).clog rounds))).add (UnaryFn.const 1)
  exact (UnaryFn.ite mode parameter auto).min rounds

private theorem framedClipped_mode (n m : ℕ) (mode : Mode) : ∃ tail,
    clippedPublicInput n m mode = frame (natBits n) ++ frame (natBits m) ++
      (frame (if mode = .automatic then [false] else [true]) ++ tail) ∧
    (∀ b, mode = .depth b → tail =
      if (natBits b).length ≤ (natBits n).length then frame (natBits b)
        else List.replicate ((natBits n).length + 1) true) := by
  cases mode with
  | automatic => exact ⟨[], by simp [clippedPublicInput, clippedMode, pack], by simp⟩
  | depth b =>
    let tail := if (natBits b).length ≤ (natBits n).length then frame (natBits b)
      else List.replicate ((natBits n).length + 1) true
    refine ⟨tail, ?_, fun b' eq => ?_⟩
    · simp [clippedPublicInput, clippedMode, pack, tail]
    · cases eq
      rfl

private theorem parsedDepth_exact (n m : ℕ) (mode : Mode) (valid : mode.valid) (many : 2 ≤ n) :
    parsedDepth (frame (clippedPublicInput n m mode) ++ List.replicate n true) =
      mode.actualDepth n := by
  let w := frame (clippedPublicInput n m mode) ++ List.replicate n true
  have full : frameBody w = clippedPublicInput n m mode := (prefixFields _ _).1
  have agents : parsedAgents w = n := by
    unfold parsedAgents
    rw [show frameRest w = List.replicate n true from (prefixFields _ _).2, List.length_replicate]
  have rounds : parsedRounds w = roundsLog n := by unfold parsedRounds; rw [agents, roundsLog_eq]
  obtain ⟨tail, shape, contents⟩ := framedClipped_mode n m mode
  have flag : fieldAt (frameBody w) 2 = if mode = .automatic then [false] else [true] := by
    rw [full, shape]
    simp only [fieldAt, Function.iterate_succ_apply, Function.iterate_zero_apply, List.append_assoc]
    rw [(prefixFields _ _).2, (prefixFields _ _).2, (prefixFields _ _).1]
  have parameter : fieldAt (frameBody w) 3 = frameBody tail := by
    rw [full, shape]
    simp only [fieldAt, Function.iterate_succ_apply, Function.iterate_zero_apply, List.append_assoc]
    rw [(prefixFields _ _).2, (prefixFields _ _).2, (prefixFields _ _).2]
  change parsedDepth w = _
  cases mode with
  | automatic =>
    simp [parsedDepth, binaryMode, flag, rounds, Mode.actualDepth, chosenDepth]
  | depth b =>
    unfold parsedDepth
    rw [rounds]
    have flag' : binaryMode w := by simp [binaryMode, flag]
    rw [ite_eq_left flag', parsedParameter, parameter, contents b rfl, agents, rounds]
    by_cases fits : (natBits b).length ≤ (natBits n).length
    · rw [ite_eq_left fits, show frameBody (frame (natBits b)) = natBits b from
        by simpa only [List.append_nil] using (prefixFields (natBits b) []).1]
      have nonempty : natBits b ≠ [] := by
        have hb : 1 ≤ b := valid
        intro h
        have l := congrArg List.length h
        simp only [natBits, Nat.size_eq_bits_len, List.length_nil, Nat.size_eq_zero] at l
        omega
      rw [ite_eq_right nonempty]
      simp [cappedNat, natBits, Nat.fromBitsLE_bits, Mode.actualDepth]
    · rw [ite_eq_right fits]
      have empty : frameBody (List.replicate ((natBits n).length + 1) true) = [] := by
        simp [frameBody, frameSize, List.drop_replicate]
      rw [empty, ite_eq_left rfl]
      exact (depth_saturates_past_agent_bits many (lt_of_not_ge fits)).symm


private def parsedHeader (w : Word) : Word :=
  pack [fieldAt (frameBody w) 0, fieldAt (frameBody w) 1, natBits (parsedDepth w)]

private def nativeSelect (w : Word) : Word :=
  if parsedAgents w = 1 then branchInput false (frameBody w)
  else branchInput true (parsedHeader w)

private theorem nativeSelect_fp : nativeSelect ∈ FP := by
  have n := fieldAt_fp frameBody_fp (UnaryFn.const 0)
  have m := fieldAt_fp frameBody_fp (UnaryFn.const 1)
  have d : (fun w => natBits (parsedDepth w)) ∈ FP := bits_mem_FP parsedDepth_fp
  have h : parsedHeader ∈ FP := by
    change (fun w => pack [fieldAt (frameBody w) 0, fieldAt (frameBody w) 1, natBits (parsedDepth w)]) ∈ FP
    simpa [pack] using Cobham.appendFn_mem_FP (frame_fp n)
      (Cobham.appendFn_mem_FP (frame_fp m) (frame_fp d))
  have fpYes : (fun w => branchInput false (frameBody w)) ∈ FP := by
    simpa [branchInput, pack] using Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false]))
      (frame_fp frameBody_fp)
  have fpNo : (fun w => branchInput true (parsedHeader w)) ∈ FP := by
    simpa [branchInput, pack] using Cobham.appendFn_mem_FP (constFn_mem_FP (frame [true])) (frame_fp h)
  have fpSingle : FPPred fun w => parsedAgents w = 1 :=
    FPPred.eq (UnaryFn.length frameRest_fp) (UnaryFn.const 1)
  exact fpSingle.ite_mem_FP fpYes fpNo

private theorem clippedAgents (n m : ℕ) (mode : Mode) :
    fieldAt (clippedPublicInput n m mode) 0 = natBits n ∧
    fieldAt (clippedPublicInput n m mode) 1 = natBits m := by
  obtain ⟨tail, shape, _⟩ := framedClipped_mode n m mode
  rw [shape]
  simp only [fieldAt, Function.iterate_succ_apply, Function.iterate_zero_apply, List.append_assoc]
  rw [(prefixFields _ _).1, (prefixFields _ _).2, (prefixFields _ _).1]
  exact ⟨rfl,rfl⟩

private theorem nativeSelect_many (n m : ℕ) (mode : Mode) (valid : mode.valid) (many : 2 ≤ n) :
    nativeSelect (frame (clippedPublicInput n m mode) ++ List.replicate n true) =
      branchInput true (pack [natBits n,natBits m,natBits (mode.actualDepth n)]) := by
  have main := (prefixFields (clippedPublicInput n m mode) (List.replicate n true)).1
  have tail := (prefixFields (clippedPublicInput n m mode) (List.replicate n true)).2
  have notOne : ¬ n = 1 := by omega
  simp only [nativeSelect, parsedAgents, tail, List.length_replicate, ite_eq_right notOne,
    parsedHeader, main, (clippedAgents n m mode).1, (clippedAgents n m mode).2,
    parsedDepth_exact n m mode valid many]

private theorem nativeSelect_single (m : ℕ) :
    nativeSelect (frame (pack [natBits 1,natBits m]) ++ List.replicate 1 true) =
      branchInput false (pack [natBits 1,natBits m]) := by
  simp only [nativeSelect, parsedAgents, (prefixFields _ _).1, (prefixFields _ _).2,
    List.length_replicate, ite_true]

private structure SelectorCase where
  n : ℕ
  m : ℕ
  positive : 0 < n
  mode : Mode
  valid : mode.valid
  extra : Word

private def selectInput (c : SelectorCase) : Word :=
  if c.n = 1 then pack [natBits 1,natBits c.m] ++ c.extra else publicInput c.n c.m c.mode

private def selectMiddle (c : SelectorCase) : Word :=
  if c.n = 1 then pack [natBits 1,natBits c.m] else clippedPublicInput c.n c.m c.mode

private def selectOutput (c : SelectorCase) : Word :=
  if c.n = 1 then branchInput false (pack [natBits 1,natBits c.m])
  else branchInput true (pack [natBits c.n,natBits c.m,natBits (c.mode.actualDepth c.n)])

private def selectorScale : Scale SelectorCase :=
  ⟨fun c => c.n + c.m + 1, fun _ =>
    le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩

private theorem selectorCall : selectorScale.Call selectInput selectOutput := by
  let rtime (c : SelectorCase) : ℝ := 4 * c.n + 2 * c.m + 9
  have small : selectorScale.Small rtime := by
    refine ⟨9,1,fun c => ?_⟩
    simp only [rtime, selectorScale, pow_one, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) c.n, Nat.cast_nonneg (α := ℝ) c.m]
  have readRun (c : SelectorCase) : Runs clipInput (selectInput c) (selectMiddle c) (rtime c) := by
    by_cases one : c.n = 1
    · rw [selectInput, selectMiddle, ite_eq_left one, ite_eq_left one]
      apply (readSingle c.m c.extra).mono
      simp only [rtime, one, Nat.cast_one]
      linarith
    · have many : 2 ≤ c.n := by have := c.positive; omega
      simpa only [selectInput, selectMiddle, ite_eq_right one, rtime] using
        clipInput_many c.n c.m c.mode many
  have clip : selectorScale.Call selectInput selectMiddle := ⟨clipInput,rtime,small,readRun⟩
  let getN (w : Word) := fieldAt w 0
  have getNfp : getN ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have getNexact (c : SelectorCase) : getN (selectMiddle c) = natBits c.n := by
    by_cases one : c.n = 1
    · simp [getN, selectMiddle, one, fieldAt_pack]
    · simpa only [getN, selectMiddle, ite_eq_right one] using (clippedAgents c.n c.m c.mode).1
  obtain ⟨Read, A, a, read⟩ := runs_of_fp getNfp
  let numeric (c : SelectorCase) : ℝ := 9 * c.n + 3
  have numericSmall : selectorScale.Small numeric := by
    refine ⟨9,1,fun c => ?_⟩
    simp only [numeric, selectorScale, pow_one, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) c.n, Nat.cast_nonneg (α := ℝ) c.m]
  let decodeTime (c : SelectorCase) : ℝ :=
    (A : ℝ) * ((selectMiddle c).length + 1 : ℝ)^a + (natBits c.n).length + 1 + numeric c
  have decode : selectorScale.Call selectMiddle (fun c => List.replicate c.n true) := by
    refine ⟨compose Read decodeUnary, decodeTime, ?_,fun c => ?_⟩
    · simpa only [decodeTime, Nat.cast_one] using (((clip.size.poly (fun _ => by positivity) A a).add
        (selectorScale.self.mono (fun c => by
          have h : ((natBits c.n).length : ℝ) ≤ c.n := by exact_mod_cast input_ranks c.n
          dsimp [selectorScale]
          linarith [Nat.cast_nonneg (α := ℝ) c.m]))).add (selectorScale.const 1)).add numericSmall
    · have source := read (selectMiddle c)
      rw [getNexact] at source
      have natTime : Runs decodeUnary (natBits c.n) (List.replicate c.n true) (numeric c) := by
        have bits : ((natBits c.n).length : ℝ) ≤ c.n := by exact_mod_cast input_ranks c.n
        exact (decodeUnary_bits c.n).mono (by dsimp [numeric]; linarith)
      exact source.comp natTime
  have carried := decode.retain clip.size
  have all := clip.trans carried
  apply all.map nativeSelect_fp
  intro c
  by_cases one : c.n = 1
  · simpa [selectMiddle, selectOutput, one] using nativeSelect_single c.m
  · have many : 2 ≤ c.n := by have := c.positive; omega
    simp only [selectMiddle, selectOutput, ite_eq_right one]
    exact nativeSelect_many c.n c.m c.mode c.valid many

/-- A bounded prefix selector handles arbitrary suffixes in the single-agent case
and computes only the effective depth in the remaining cases. -/
theorem prefixSelector :
    ∃ (M : Machine) (C d : ℕ),
      (∀ (m : ℕ) (suffix : Word), Runs M (pack [natBits 1,natBits m] ++ suffix)
        (branchInput false (pack [natBits 1,natBits m])) ((C : ℝ) * (m + 2 : ℝ)^d)) ∧
      (∀ (n m : ℕ) (mode : Mode), 2 ≤ n → mode.valid → Runs M (publicInput n m mode)
        (branchInput true (pack [natBits n,natBits m,natBits (mode.actualDepth n)]))
        ((C : ℝ) * (n + m + 1 : ℝ)^d)) := by
  obtain ⟨M,C,d,run⟩ := selectorCall.time
  refine ⟨M,C,d,fun m suffix => ?_,fun n m mode many valid => ?_⟩
  · have one := run ⟨1,m,by decide,.automatic,trivial,suffix⟩
    simpa [selectInput, selectOutput, selectorScale, show (1 : ℝ) + m + 1 = m + 2 by ring] using one
  · have notOne : ¬ n = 1 := by omega
    have manyRun := run ⟨n,m,by omega,mode,valid,[]⟩
    simpa [selectInput, selectOutput, selectorScale, notOne] using manyRun


/-- Complete the single-agent allocation using the dimension prefix alone. -/
theorem soloAtHeader :
    ∃ (P : OracleProgram) (B b : ℕ), ∀ (I : SMInst),
      OracleRuns P (valueOracle I) (pack [natBits 1,natBits I.m])
        (smOut I (singleAllocation I)) 0 ((B : ℝ) * (I.m + 1 : ℝ)^b) := by
  obtain ⟨Finish,B,b,_,run⟩ := singleFinish
  refine ⟨⟨Finish,Finish⟩,3*B,b,fun I => ?_⟩
  have elapsed := run I
  obtain ⟨steps,stepBound,exactRun⟩ := elapsed.exact
  have outputLe : ((smOut I (singleAllocation I)).length : ℝ) ≤
      (OracleStep.done (smOut I (singleAllocation I))).encode.length := by
    exact_mod_cast (show _ ≤ (OracleStep.done (smOut I (singleAllocation I))).encode.length by
      simp [OracleStep.encode, pack, frame]
      omega)
  refine ⟨[],_,OracleTrace.done exactRun,rfl,?_⟩
  push_cast
  linarith only [stepBound, outputLe, elapsed.length_le]


end NativePrefix

namespace TrialStartup
open Complexity FairDivision.Optimization.UniformLaxProgramFP

/-- The bounded public portion of the uniform trial controller's input. -/
def header (I : SMInst) (h : ℕ) : Word := pack [natBits I.n, natBits I.m, natBits h]

/-- The trial loop starts with the whole schedule and the empty allocation. -/
def initialInput (I : SMInst) (h : ℕ) : Word :=
  oracleLoopInput ((targetTrials I).length + 1)
    (pack [header I h, pack ((targetTrials I).map ratBits), smOut I (fun _ => none), ratBits 0])

private structure Task where
  I : SMInst
  h : ℕ
  depth_le : h ≤ I.n

private def taskScale : Scale Task where
  bound x := (x.I.n : ℝ) + x.I.m + x.I.B + 1
  one x := by linarith [Nat.cast_nonneg (α := ℝ) x.I.n, Nat.cast_nonneg (α := ℝ) x.I.m,
    Nat.cast_nonneg (α := ℝ) x.I.B]

private def taskHeader (x : Task) : Word := header x.I x.h
private def dimensions (x : Task) : Word := pack [natBits x.I.n, natBits x.I.m]
private def carry (x : Task) : Word := pack [taskHeader x, List.replicate x.I.m true]
private def trials (x : Task) : Word := pack [ratBits (singletonThreshold x.I),
  pack ((targetTrials x.I).map ratBits)]

private theorem bitsLength (k : ℕ) : (natBits k).length ≤ k := by
  rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem headerSmall : taskScale.Small (fun x => (taskHeader x).length) := by
  refine ⟨8, 1, fun x => ?_⟩
  simp only [taskScale, pow_one]
  have bound : (taskHeader x).length ≤ 8 * (x.I.n + x.I.m + x.I.B + 1) := by
    simp [taskHeader, header, pack, frame]
    have hh := x.depth_le
    have hn := bitsLength x.I.n
    have hm := bitsLength x.I.m
    have hd := bitsLength x.h
    omega
  exact_mod_cast bound

private theorem dimensionsSmall : taskScale.Small (fun x => (dimensions x).length) := by
  refine ⟨4, 1, fun x => ?_⟩
  simp only [taskScale, pow_one]
  have bound : (dimensions x).length ≤ 4 * (x.I.n + x.I.m + x.I.B + 1) := by
    simp [dimensions, pack, frame]
    have hn := bitsLength x.I.n
    have hm := bitsLength x.I.m
    omega
  exact_mod_cast bound

private theorem carrySmall : taskScale.Small (fun x => (carry x).length) := by
  refine ⟨20, 1, fun x => ?_⟩
  simp only [taskScale, pow_one]
  have bound : (carry x).length ≤ 20 * (x.I.n + x.I.m + x.I.B + 1) := by
    simp [carry, taskHeader, header, pack, frame]
    have hh := x.depth_le
    have hn := bitsLength x.I.n
    have hm := bitsLength x.I.m
    have hd := bitsLength x.h
    omega
  exact_mod_cast bound

private theorem splitFrame (w rest : Word) :
    frameBody (frame w ++ rest) = w ∧ frameRest (frame w ++ rest) = rest := by
  have size : frameSize (frame w ++ rest) = w.length := by
    unfold frameSize frame
    rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
    simp
  unfold frameBody frameRest
  rw [size, frame, List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
  simp

private def chooseScan (w : Word) : Word :=
  let head := frameBody w
  branchInput true (pack [pack [head, frameRest w], pack [fieldAt head 0, fieldAt head 1]])

private theorem chooseScan_fp : chooseScan ∈ FP :=
  SlotWords.pairPack_fp (constFn_mem_FP [true])
    (SlotWords.pairPack_fp (SlotWords.pairPack_fp frameBody_fp frameRest_fp)
      (SlotWords.pairPack_fp (fieldAt_fp frameBody_fp (UnaryFn.const 0))
        (fieldAt_fp frameBody_fp (UnaryFn.const 1))))

private theorem selector :
    ∃ (M : Machine) (time : Task → ℝ), taskScale.Small time ∧ ∀ x,
      Runs M (taskHeader x) (branchInput true (pack [carry x, dimensions x])) (time x) := by
  have dim : taskScale.Call taskHeader (fun x => natBits x.I.m) :=
    Scale.fp headerSmall (fieldAt_fp id_mem_FP (UnaryFn.const 1))
      (fun x => by simp [taskHeader, header, fieldAt_pack])
  have items : taskScale.Small (fun x => (x.I.m : ℝ)) :=
    taskScale.self.mono fun x => by
      dsimp [taskScale]
      linarith [Nat.cast_nonneg (α := ℝ) x.I.n, Nat.cast_nonneg (α := ℝ) x.I.B]
  have pad : taskScale.Call (fun x => natBits x.I.m) (fun x => List.replicate x.I.m true) := by
    refine ⟨decodeUnary, fun x => 9 * (x.I.m : ℝ) + 3, ?_, fun x => ?_⟩
    · exact ((taskScale.const 9).mul items (fun _ => by positivity)
        (fun _ => by positivity)).add (taskScale.const 3)
    · have le : ((natBits x.I.m).length : ℝ) ≤ x.I.m := by exact_mod_cast bitsLength x.I.m
      exact (decodeUnary_bits x.I.m).mono (by linarith)
  refine ((dim.trans pad).retain headerSmall).map chooseScan_fp fun x => ?_
  obtain ⟨head, pad⟩ := splitFrame (taskHeader x) (List.replicate x.I.m true)
  dsimp only [chooseScan]
  rw [head, pad]
  simp [carry, dimensions, taskHeader, header, fieldAt_pack]

private def finish (w : Word) : Word :=
  let context := fieldAt w 0
  let schedule := fieldAt (fieldAt w 1) 1
  let empty := emit (fun x => (fieldAt (fieldAt x 0) 1).length) (fun _ => frame (natBits 0)) w
  oracleLoopInput (packedCount schedule + 1) (pack [fieldAt context 0, schedule, empty, ratBits 0])

private theorem finish_fp : finish ∈ FP := by
  have context := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have head := fieldAt_fp context (UnaryFn.const 0)
  have pad := fieldAt_fp context (UnaryFn.const 1)
  have schedule := fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 1)) (UnaryFn.const 1)
  have fuel := bits_mem_FP ((packedCount_fp.comp schedule).add (UnaryFn.const 1))
  have empty := emit_fp (UnaryFn.length pad) (constFn_mem_FP (frame (natBits 0)))
  refine SlotWords.pairPack_fp fuel ?_
  simpa [pack] using Cobham.appendFn_mem_FP (frame_fp head)
    (Cobham.appendFn_mem_FP (frame_fp schedule)
      (Cobham.appendFn_mem_FP (frame_fp empty) (constFn_mem_FP (frame (ratBits 0)))))

private theorem finish_exact (x : Task) : finish (pack [carry x, trials x]) = initialInput x.I x.h := by
  let input := pack [carry x, trials x]
  have empty : emit (fun w => (fieldAt (fieldAt w 0) 1).length) (fun _ => frame (natBits 0)) input =
      smOut x.I (fun _ => none) := by
    exact emit_frames _ _ input (fun _ : Fin x.I.m => natBits 0)
      (by simp [input, carry, fieldAt_pack]) (fun _ => rfl)
  change finish input = _
  dsimp only [finish]
  rw [empty]
  simp [input, carry, trials, taskHeader, fieldAt_pack, packedCount_pack, initialInput]

private theorem traceLength {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {input output : Word} {calls : List OracleCall} {time : ℕ}
    (h : OracleTrace P oracle M input output calls time) : output.length ≤ time := by
  induction h with
  | done => omega
  | ask _ _ _ ih => omega

private theorem runLength {P : OracleProgram} {oracle : WordOracle} {input output : Word}
    {q : ℕ} {t : ℝ} (h : OracleRuns P oracle input output q t) : (output.length : ℝ) ≤ t := by
  obtain ⟨_, elapsed, trace, _, bound⟩ := h
  exact (show (output.length : ℝ) ≤ elapsed by exact_mod_cast traceLength trace).trans bound

set_option maxHeartbeats 1500000 in
/-- Build the initial trial loop input with precisely the singleton query budget. -/
theorem trialStartup :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (I : SMInst) (h : ℕ), 1 ≤ h → h ≤ I.n →
      ∃ q ≤ I.n * I.m, OracleRuns P (valueOracle I) (header I h) (initialInput I h) q
        ((C : ℝ) * ((I.n : ℝ) + I.m + I.B + 1) ^ d) := by
  obtain ⟨Scanner, A, a, scans⟩ := bottleneckTrials
  obtain ⟨Retained, B, b, retains⟩ := OracleProgram.retain Scanner
  obtain ⟨Finish, E, e, finishes⟩ := OracleProgram.implementPure finish_fp
  obtain ⟨Pipeline, K, k, pipes⟩ := OracleProgram.seq Retained Finish
  obtain ⟨Select, tSelect, selectSmall, selects⟩ := selector
  obtain ⟨Start, H, l, starts⟩ := OracleProgram.branch Select Pipeline Pipeline
  let tScan (x : Task) := wordBudget A a x.I.n x.I.m x.I.B (dimensions x).length
  let tRetain (x : Task) := (B : ℝ) * (tScan x + (carry x).length + (dimensions x).length + 1)^b
  let tFinish (x : Task) := (E : ℝ) * ((pack [carry x, trials x]).length + 1 : ℝ)^e
  let tPipe (x : Task) := (K : ℝ) * (tRetain x + tFinish x + 1)^k
  let tStart (x : Task) := (H : ℝ) * (tSelect x + tPipe x + 1)^l
  have scanSmall : taskScale.Small tScan := by
    have operand : taskScale.Small (fun x => (x.I.n : ℝ) + x.I.m + x.I.B + (dimensions x).length) :=
      (taskScale.self.add dimensionsSmall).mono fun x => by dsimp [taskScale]; linarith
    exact operand.poly (fun _ => by positivity) A a
  have retainSmall : taskScale.Small tRetain :=
    ((scanSmall.add carrySmall).add dimensionsSmall).poly (fun _ => by dsimp [tScan, wordBudget]; positivity) B b
  have retainRun (x : Task) : ∃ q ≤ x.I.n * x.I.m,
      OracleRuns Retained (valueOracle x.I) (pack [carry x, dimensions x])
        (pack [carry x, trials x]) q (tRetain x) := by
    obtain ⟨q, budget, hRun⟩ := scans x.I
    exact ⟨q, budget, retains (valueOracle x.I) (carry x) (dimensions x) (trials x) q (tScan x) hRun⟩
  have postSize : taskScale.Small (fun x => ((pack [carry x, trials x]).length : ℝ)) :=
    retainSmall.mono fun x => by
      obtain ⟨_, _, hRun⟩ := retainRun x
      exact runLength hRun
  have finishSmall : taskScale.Small tFinish := postSize.poly (fun _ => by positivity) E e
  have pipeSmall : taskScale.Small tPipe :=
    (retainSmall.add finishSmall).poly (fun _ => by dsimp [tRetain, tFinish, tScan, wordBudget]; positivity) K k
  have startSmall : taskScale.Small tStart :=
    (selectSmall.add pipeSmall).poly (fun x => by
      have hs := (selects x).length_le
      have hp : 0 ≤ tPipe x := by unfold tPipe tRetain tFinish tScan wordBudget; positivity
      linarith [Nat.cast_nonneg (α := ℝ) (branchInput true (pack [carry x, dimensions x])).length]) H l
  obtain ⟨C, d, time⟩ := startSmall
  refine ⟨Start, C, d, fun I h _ hb => ?_⟩
  let x : Task := ⟨I, h, hb⟩
  obtain ⟨q, budget, hRetain⟩ := retainRun x
  have hFinish : OracleRuns Finish (valueOracle I) (pack [carry x, trials x]) (initialInput I h) 0 (tFinish x) := by
    have run := finishes (valueOracle I) (pack [carry x, trials x])
    rw [finish_exact x] at run
    exact run
  have hPipe : OracleRuns (if true then Pipeline else Pipeline) (valueOracle I)
      (pack [carry x, dimensions x]) (initialInput I h) q (tPipe x) := by
    simpa only [ite_true, Nat.add_zero] using pipes (valueOracle I) _ _ _ _ _ _ _ hRetain hFinish
  have hStart := starts (valueOracle I) (taskHeader x) (pack [carry x, dimensions x])
    (initialInput I h) true q (tSelect x) (tPipe x) (selects x) hPipe
  exact ⟨q, budget, hStart.mono (time x)⟩

end TrialStartup

namespace TrialController
open scoped Classical

open Complexity

private theorem get_fp {f : Word → Word} (hf : f ∈ FP) (i : ℕ) :
    (fun w => fieldAt (f w) i) ∈ FP := fieldAt_fp hf (UnaryFn.const i)

private theorem pack2_fp {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun w => pack [f w, g w]) ∈ FP := by
  simpa [pack] using Cobham.appendFn_mem_FP (frame_fp hf) (frame_fp hg)

private theorem pack3_fp {f g j : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) (hj : j ∈ FP) :
    (fun w => pack [f w, g w, j w]) ∈ FP := by
  simpa [pack] using
    Cobham.appendFn_mem_FP (frame_fp hf) (Cobham.appendFn_mem_FP (frame_fp hg) (frame_fp hj))

private theorem pack4_fp {f g j k : Word → Word}
    (hf : f ∈ FP) (hg : g ∈ FP) (hj : j ∈ FP) (hk : k ∈ FP) :
    (fun w => pack [f w, g w, j w, k w]) ∈ FP := by
  simpa [pack] using Cobham.appendFn_mem_FP (frame_fp hf)
    (Cobham.appendFn_mem_FP (frame_fp hg) (Cobham.appendFn_mem_FP (frame_fp hj) (frame_fp hk)))

private theorem nil_pred {f : Word → Word} (hf : f ∈ FP) : FPPred fun w => f w = [] := by
  obtain ⟨test, fp, exactTest⟩ := FPPred.eq (UnaryFn.length hf) (UnaryFn.const 0)
  exact ⟨test, fp, fun w => List.length_eq_zero_iff.symm.trans (exactTest w)⟩

private theorem tagTrue {f : Word → Word} (hf : f ∈ FP) :
    FPPred fun w => (f w)[0]?.getD false = true :=
  FPPred.getBit hf (UnaryFn.const 0)

def header (I : SMInst) (h : ℕ) : Word := pack [natBits I.n, natBits I.m, natBits h]

def pendingWord (targets : List ℚ) : Word := pack (targets.map ratBits)

def state (I : SMInst) (h : ℕ) (targets : List ℚ) (best : SMAlloc I) : Word :=
  pack [header I h, pendingWord targets, smOut I best, ratBits (smScore I best)]

private def saved (w : Word) : Word := fieldAt w 0
private def reply (w : Word) : Word := fieldAt w 1
private def settings (w : Word) : Word := fieldAt w 0
private def pending (w : Word) : Word := fieldAt w 1
private def allocation (w : Word) : Word := fieldAt w 2
private def score (w : Word) : Word := fieldAt w 3

private def request (w : Word) : Word := pack [fieldAt (settings w) 0,
  fieldAt (settings w) 1, fieldAt (settings w) 2, fieldAt (pending w) 0]

private theorem request_fp : request ∈ FP :=
  pack4_fp (get_fp (get_fp id_mem_FP 0) 0) (get_fp (get_fp id_mem_FP 0) 1)
    (get_fp (get_fp id_mem_FP 0) 2) (get_fp (get_fp id_mem_FP 1) 0)

@[simp] private theorem request_exact (I : SMInst) (h : ℕ) (T : ℚ) (Ts : List ℚ) (a : SMAlloc I) :
    request (state I h (T :: Ts) a) = targetInput I h T := by
  simp [request, settings, pending, state, header, pendingWord, targetInput, fieldAt_pack]

private def stop (w : Word) : Word := oracleLoopDone (allocation w)

private theorem stop_fp : stop ∈ FP := pack2_fp (constFn_mem_FP [false]) (get_fp id_mem_FP 2)

@[simp] private theorem stop_exact (I : SMInst) (h : ℕ) (a : SMAlloc I) :
    stop (state I h [] a) = oracleLoopDone (smOut I a) := by
  simp [stop, allocation, state, fieldAt_pack]

private def hasTarget (w : Word) : Prop := pending w ≠ []

private theorem hasTarget_fp : FPPred hasTarget := (nil_pred (get_fp id_mem_FP 1)).not

@[simp] private theorem hasTarget_nil (I : SMInst) (h : ℕ) (best : SMAlloc I) :
    ¬ hasTarget (state I h [] best) := by
  unfold hasTarget pending state
  rw [fieldAt_pack _ _ (by simp)]
  exact not_not_intro rfl

@[simp] private theorem hasTarget_cons (I : SMInst) (h : ℕ) (T : ℚ) (Ts : List ℚ) (best : SMAlloc I) :
    hasTarget (state I h (T :: Ts) best) := by
  unfold hasTarget pending state
  rw [fieldAt_pack _ _ (by simp)]
  change pack (ratBits T :: Ts.map ratBits) ≠ []
  simp [pack, frame]

private def accepted (w : Word) : Prop := (fieldAt (reply w) 0)[0]?.getD false = true

private theorem accepted_fp : FPPred accepted := tagTrue (get_fp (get_fp id_mem_FP 1) 0)

@[simp] private theorem accepted_none (I : SMInst) (w : Word) :
    ¬ accepted (pack [w, targetReply I none]) := by
  simp [accepted, reply, targetReply, fieldAt_pack]

@[simp] private theorem accepted_some (I : SMInst) (w : Word) (a : SMAlloc I) :
    accepted (pack [w, targetReply I (some a)]) := by
  simp [accepted, reply, targetReply, fieldAt_pack]

private def scoreRequest (w : Word) : Word := pack [fieldAt (settings (saved w)) 0,
  fieldAt (settings (saved w)) 1, fieldAt (reply w) 1]

private theorem scoreRequest_fp : scoreRequest ∈ FP :=
  pack3_fp (get_fp (get_fp (get_fp id_mem_FP 0) 0) 0)
    (get_fp (get_fp (get_fp id_mem_FP 0) 0) 1) (get_fp (get_fp id_mem_FP 1) 1)

@[simp] private theorem scoreRequest_exact (I : SMInst) (h : ℕ) (targets : List ℚ) (a b : SMAlloc I) :
    scoreRequest (pack [state I h targets a, targetReply I (some b)]) =
      pack [natBits I.n, natBits I.m, smOut I b] := by
  simp [scoreRequest, saved, reply, settings, state, header, targetReply, fieldAt_pack]

private def advance (w a s : Word) : Word :=
  oracleLoopNext (pack [settings w, frameRest (pending w), a, s])

private theorem advance_fp {f g k : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) (hk : k ∈ FP) :
    (fun w => advance (f w) (g w) (k w)) ∈ FP :=
  pack2_fp (constFn_mem_FP [true])
    (pack4_fp (get_fp hf 0) (mem_FP_comp (get_fp hf 1) frameRest_fp) hg hk)

private def reject (w : Word) : Word := advance (saved w) (allocation (saved w)) (score (saved w))

private theorem reject_fp : reject ∈ FP :=
  advance_fp (get_fp id_mem_FP 0) (get_fp (get_fp id_mem_FP 0) 2)
    (get_fp (get_fp id_mem_FP 0) 3)

@[simp] private theorem reject_exact (I : SMInst) (h : ℕ) (T : ℚ) (Ts : List ℚ) (a : SMAlloc I) (r : Word) :
    reject (pack [state I h (T :: Ts) a, r]) = oracleLoopNext (state I h Ts a) := by
  simp [reject, advance, saved, settings, pending, allocation, score, state, pendingWord,
    fieldAt_pack, frameRest_pack]

private def carried (w : Word) : Word := saved (saved w)
private def candidate (w : Word) : Word := fieldAt (reply (saved w)) 1
private def improve (w : Word) : Prop := ratLE (score (carried w)) (reply w)
private def replaceBest (w : Word) : Word := advance (carried w) (candidate w) (reply w)
private def keepBest (w : Word) : Word := advance (carried w) (allocation (carried w)) (score (carried w))
private def update (w : Word) : Word := if improve w then replaceBest w else keepBest w

private theorem update_fp : update ∈ FP := by
  have retained := get_fp (get_fp id_mem_FP 0) 0
  have improveFP : FPPred improve := ratLE_fp (get_fp retained 3) (get_fp id_mem_FP 1)
  exact improveFP.ite_mem_FP
    (advance_fp retained (get_fp (get_fp (get_fp id_mem_FP 0) 1) 1) (get_fp id_mem_FP 1))
    (advance_fp retained (get_fp retained 2) (get_fp retained 3))

private def better (I : SMInst) (a b : SMAlloc I) : SMAlloc I :=
  if smScore I a ≤ smScore I b then b else a

private theorem update_exact (I : SMInst) (h : ℕ) (T : ℚ) (Ts : List ℚ) (a b : SMAlloc I) :
    update (pack [pack [state I h (T :: Ts) a, targetReply I (some b)], ratBits (smScore I b)]) =
      oracleLoopNext (state I h Ts (better I a b)) := by
  rw [update, better]
  have compares :
      improve (pack [pack [state I h (T :: Ts) a, targetReply I (some b)], ratBits (smScore I b)]) ↔
        smScore I a ≤ smScore I b := by
    simpa [improve, carried, saved, score, reply, state, fieldAt_pack] using
      ratLE_exact (smScore I a) (smScore I b)
  by_cases good : smScore I a ≤ smScore I b
  · rw [ite_eq_left (compares.mpr good), ite_eq_left good]
    simp [replaceBest, carried, saved, candidate, reply, settings, pending, advance, state,
      pendingWord, targetReply, fieldAt_pack, frameRest_pack]
  · rw [ite_eq_right (compares.not.mpr good), ite_eq_right good]
    simp [keepBest, carried, saved, settings, pending, allocation, score, advance, state,
      pendingWord, fieldAt_pack, frameRest_pack]

/-- Local solver outputs must either reject lawfully or give an allocation that is
then scored by the value oracle. -/
private def afterResult (I : SMInst) (old : SMAlloc I) : Option (SMAlloc I) → SMAlloc I
  | none => old
  | some a => better I old a

private theorem afterResult_old (I : SMInst) (old : SMAlloc I) (r : Option (SMAlloc I)) :
    smScore I old ≤ smScore I (afterResult I old r) := by
  cases r with
  | none => exact le_rfl
  | some a =>
    dsimp [afterResult, better]
    split_ifs with h
    · exact h
    · exact le_rfl

private theorem afterResult_new (I : SMInst) (old a : SMAlloc I) :
    smScore I a ≤ smScore I (afterResult I old (some a)) := by
  dsimp [afterResult, better]
  split_ifs with h
  · exact le_rfl
  · exact (le_of_not_ge h)

private def TrialOutcomes (I : SMInst) (h : ℕ) (targets : List ℚ) (best : SMAlloc I) : Prop :=
  ∀ T ∈ targets, ∃ r : Option (SMAlloc I), targetGuarantee I h T r ∧
    ∀ a, r = some a → smScore I a ≤ smScore I best

private def TrialBody (P : OracleProgram) (I : SMInst) (h : ℕ) (queryCap : ℕ) (timeCap : ℝ) : Prop :=
  (∀ best : SMAlloc I, OracleRuns P (valueOracle I) (state I h [] best)
    (oracleLoopDone (smOut I best)) 0 timeCap) ∧
  (∀ T Ts (_suffix : List.IsSuffix (T :: Ts) (targetTrials I)) (best : SMAlloc I),
    ∃ r : Option (SMAlloc I), targetGuarantee I h T r ∧
      StageRuns P I (state I h (T :: Ts) best) (oracleLoopNext (state I h Ts (afterResult I best r)))
        queryCap timeCap)

private theorem tail_suffix {T : ℚ} {Ts schedule : List ℚ} (h : List.IsSuffix (T :: Ts) schedule) :
    List.IsSuffix Ts schedule := by
  obtain ⟨left, parsed⟩ := h
  exact ⟨left ++ [T], by simpa only [List.append_assoc, List.singleton_append] using parsed⟩

private theorem trialTrace {P : OracleProgram} {I : SMInst} {h queryCap : ℕ} {timeCap : ℝ}
    (_nonneg : 0 ≤ timeCap) (body : TrialBody P I h queryCap timeCap) :
    ∀ (targets : List ℚ) (best : SMAlloc I), List.IsSuffix targets (targetTrials I) →
      ∃ selected : SMAlloc I, ∃ q t,
        smScore I best ≤ smScore I selected ∧ TrialOutcomes I h targets selected ∧
        q ≤ targets.length * queryCap ∧ t ≤ (targets.length + 1 : ℝ) * timeCap ∧
        OracleLoopTrace P (valueOracle I) (targets.length + 1) (state I h targets best)
          (smOut I selected) q t := by
  intro targets
  induction targets with
  | nil =>
    intro best legal
    refine ⟨best, 0, timeCap, le_rfl, ?_, ?_, ?_, ?_⟩
    · simp [TrialOutcomes]
    · simp
    · simp
    · exact OracleLoopTrace.done (body.1 best)
  | cons T Ts ih =>
    intro best legal
    obtain ⟨r, good, q, qLe, step⟩ := body.2 T Ts legal best
    obtain ⟨chosen, calls, time, improves, later, callsLe, timeLe, run⟩ :=
      ih (afterResult I best r) (tail_suffix legal)
    refine ⟨chosen, q+calls, timeCap+time, (afterResult_old I best r).trans improves,
      ?_, ?_, ?_, OracleLoopTrace.next step run⟩
    · intro T' mem
      rcases List.mem_cons.mp mem with rfl | tail
      · refine ⟨r, good, fun a eq => ?_⟩
        subst r
        exact (afterResult_new I best a).trans improves
      · exact later T' tail
    · have h := Nat.add_le_add qLe callsLe
      rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (Ts.length * queryCap)]
      exact h
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [timeLe]

private theorem outcomes_factor (I : SMInst) (h : ℕ) (best : SMAlloc I)
    (loss : (0 : ℚ) < lossSC I.n h) (results : TrialOutcomes I h (targetTrials I) best) :
    (smOpt I : ℝ) ≤ 2 * (lossSC I.n h : ℝ) * (smScore I best : ℝ) := by
  let choices (T : ℚ) : Option (SMAlloc I) :=
    if valid : T ∈ targetTrials I then (results T valid).choose else none
  have contract (T : ℚ) (valid : T ∈ targetTrials I) :
      targetGuarantee I h T (choices T) ∧
        ∀ a, choices T = some a → smScore I a ≤ smScore I best := by
    simpa only [choices, dite_eq_left valid] using (results T valid).choose_spec
  exact verifiedTrialFactor I h loss best choices
    (fun T member => (contract T member).1) (fun T member => (contract T member).2)


private theorem run_nonneg {P : OracleProgram} {oracle : WordOracle} {w out : Word} {q : ℕ} {t : ℝ}
    (run : OracleRuns P oracle w out q t) : 0 ≤ t := by
  obtain ⟨calls, steps, _, _, elapsed⟩ := run
  exact (Nat.cast_nonneg steps).trans elapsed

private theorem trace_length {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {w out : Word} {calls : List OracleCall} {steps : ℕ}
    (trace : OracleTrace P oracle M w out calls steps) : out.length ≤ steps := by
  induction trace with
  | done => omega
  | ask _ _ _ ih => omega

private theorem run_length {P : OracleProgram} {oracle : WordOracle} {w out : Word} {q : ℕ} {t : ℝ}
    (run : OracleRuns P oracle w out q t) : (out.length : ℝ) ≤ t := by
  obtain ⟨calls, steps, trace, _, elapsed⟩ := run
  exact (show (out.length : ℝ) ≤ steps by exact_mod_cast trace_length trace).trans elapsed

variable {X : Type}

private structure Scaled (S : Scale X) (oracle : X → WordOracle) (a b : X → Word) (q : X → ℕ) where
  program : OracleProgram
  time : X → ℝ
  poly : S.Small time
  run : ∀ x, OracleRuns program (oracle x) (a x) (b x) (q x) (time x)

private theorem Scaled.size {S : Scale X} {oracle : X → WordOracle} {a b : X → Word} {q : X → ℕ}
    (call : Scaled S oracle a b q) : S.Small fun x => (b x).length :=
  call.poly.mono fun x => run_length (call.run x)

private def Scaled.seq {S : Scale X} {oracle : X → WordOracle} {a b c : X → Word} {q q' : X → ℕ}
    (first : Scaled S oracle a b q) (next : Scaled S oracle b c q') :
    Scaled S oracle a c (fun x => q x + q' x) := by
  let proof := OracleProgram.seq first.program next.program
  let program := proof.choose
  let C := proof.choose_spec.choose
  let d := proof.choose_spec.choose_spec.choose
  let run := proof.choose_spec.choose_spec.choose_spec
  exact ⟨program, _, (first.poly.add next.poly).poly
    (fun x => add_nonneg (run_nonneg (first.run x)) (run_nonneg (next.run x))) C d,
    fun x => run _ _ _ _ _ _ _ _ (first.run x) (next.run x)⟩

private def Scaled.pure {S : Scale X} {oracle : X → WordOracle} {a b : X → Word}
    (size : S.Small fun x => (a x).length) {f : Word → Word} (fp : f ∈ FP)
    (exactWord : ∀ x, f (a x) = b x) : Scaled S oracle a b (fun _ => 0) := by
  let proof := OracleProgram.implementPure fp
  let program := proof.choose
  let C := proof.choose_spec.choose
  let d := proof.choose_spec.choose_spec.choose
  refine ⟨program, _, size.poly (fun x => Nat.cast_nonneg _) C d, fun x => ?_⟩
  rw [← exactWord x]
  exact proof.choose_spec.choose_spec.choose_spec (oracle x) (a x)

private def Scaled.retain {S : Scale X} {oracle : X → WordOracle} {a b c : X → Word} {q : X → ℕ}
    (call : Scaled S oracle a b q) (ha : S.Small fun x => (a x).length)
    (hc : S.Small fun x => (c x).length) :
    Scaled S oracle (fun x => pack [c x, a x]) (fun x => pack [c x, b x]) q := by
  let proof := OracleProgram.retain call.program
  let program := proof.choose
  let C := proof.choose_spec.choose
  let d := proof.choose_spec.choose_spec.choose
  refine ⟨program, _, ((call.poly.add hc).add ha).poly (fun x => ?_) C d, fun x =>
    proof.choose_spec.choose_spec.choose_spec _ _ _ _ _ _ (call.run x)⟩
  linarith [run_nonneg (call.run x), Nat.cast_nonneg (α := ℝ) (a x).length,
    Nat.cast_nonneg (α := ℝ) (c x).length]

private def restrict (S : Scale X) (p : X → Prop) : Scale {x // p x} :=
  ⟨fun x => S.bound x.val, fun x => S.one x.val⟩

private theorem restrict_small {S : Scale X} {p : X → Prop} {f : X → ℝ} (hf : S.Small f) :
    (restrict S p).Small fun x => f x.val := by
  obtain ⟨C,d,bound⟩ := hf
  exact ⟨C,d,fun x => bound x.val⟩

private def Scaled.branch {S : Scale X} {oracle : X → WordOracle} {a b : X → Word} {q : X → ℕ}
    {p : X → Prop} [DecidablePred p]
    (length : S.Small fun x => (a x).length) {M : Machine} {C d : ℕ}
    (selects : ∀ x, Runs M (a x) (branchInput (decide (p x)) (a x))
      ((C : ℝ) * ((a x).length + 1 : ℝ) ^ d))
    (yes : Scaled (restrict S p) (fun x => oracle x.val) (fun x => a x.val) (fun x => b x.val)
      (fun x => q x.val))
    (no : Scaled (restrict S (fun x => ¬ p x)) (fun x => oracle x.val) (fun x => a x.val)
      (fun x => b x.val) (fun x => q x.val)) : Scaled S oracle a b q := by
  let proof := OracleProgram.branch M yes.program no.program
  let program := proof.choose
  let A := proof.choose_spec.choose
  let e := proof.choose_spec.choose_spec.choose
  let run := proof.choose_spec.choose_spec.choose_spec
  let time (x : X) : ℝ := if h : p x then yes.time ⟨x,h⟩ else no.time ⟨x,h⟩
  have time_nonneg (x : X) : 0 ≤ time x := by
    unfold time
    split <;> apply run_nonneg <;> first | exact yes.run _ | exact no.run _
  have time_bound : S.Small time := by
    let Ay := yes.poly.choose
    let dy := yes.poly.choose_spec.choose
    let ny := yes.poly.choose_spec.choose_spec
    let An := no.poly.choose
    let dn := no.poly.choose_spec.choose
    let nn := no.poly.choose_spec.choose_spec
    refine ⟨Ay + An,dy + dn, fun x => ?_⟩
    have coeffY : (Ay : ℝ) ≤ (Ay + An : ℕ) := by exact_mod_cast Nat.le_add_right Ay An
    have coeffN : (An : ℝ) ≤ (Ay + An : ℕ) := by exact_mod_cast Nat.le_add_left An Ay
    unfold time
    split
    next h => exact (ny ⟨x,h⟩).trans (mul_le_mul coeffY
      (pow_le_pow_right₀ (S.one x) (Nat.le_add_right dy dn))
      (pow_nonneg (zero_le_one.trans (S.one x)) _) (Nat.cast_nonneg _))
    next h => exact (nn ⟨x,h⟩).trans (mul_le_mul coeffN
      (pow_le_pow_right₀ (S.one x) (Nat.le_add_left dn dy))
      (pow_nonneg (zero_le_one.trans (S.one x)) _) (Nat.cast_nonneg _))
  refine ⟨program, _, ((length.poly (fun x => Nat.cast_nonneg _) C d).add time_bound).poly
    (fun x => add_nonneg (by positivity) (time_nonneg x)) A e, fun x => ?_⟩
  have branch : OracleRuns (if decide (p x) then yes.program else no.program)
      (oracle x) (a x) (b x) (q x) (time x) := by
    by_cases h : p x
    · simpa [time, h] using yes.run ⟨x,h⟩
    · simpa [time, h] using no.run ⟨x,h⟩
  exact run _ _ _ _ _ _ _ _ (selects x) branch

namespace TrialEnvelope
open scoped Classical
open EF1FPO.V5RamSize (Height)

private theorem bitsLength_le (n : ℕ) : (natBits n).length ≤ n := by
  rw [natBits, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem frameLength (w : Word) : (frame w).length = 2 * w.length + 1 := by
  simp [frame]
  omega

private theorem packLength_bound {ws : List Word} {B : ℕ} (h : ∀ w ∈ ws, w.length ≤ B) :
    (pack ws).length ≤ ws.length * (2 * B + 1) := by
  induction ws with
  | nil => simp [pack]
  | cons w ws ih =>
    obtain hhead := h w (by simp)
    have htail := ih (fun u hu => h u (by simp [hu]))
    change (frame w ++ pack ws).length ≤ (ws.length + 1) * (2 * B + 1)
    rw [List.length_append, frameLength, Nat.add_mul, one_mul]
    omega

theorem trialCount_le (I : SMInst) : (targetTrials I).length ≤ I.m + 1 := by
  have hclog : Nat.clog 2 I.m ≤ I.m :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  by_cases h : singletonThreshold I = 0
  · simp [targetTrials, h]
  · simpa [targetTrials, h] using Nat.succ_le_succ hclog

private theorem singletonThreshold_bits (I : SMInst) :
    (ratBits (singletonThreshold I)).length ≤ I.B := by
  let cutoffs := insert 0 ((singletonCutoffs I).filter fun cutoff =>
    ∃ matching : Fin I.n ↪ Fin I.m, ∀ i, cutoff ≤ I.v i {matching i})
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup'
    (s := cutoffs) ⟨0, Finset.mem_insert_self _ _⟩ id
  have hval : singletonThreshold I = v := (singletonThreshold_eq_max_cutoff I).trans hmax
  rw [hval]
  rcases Finset.mem_insert.mp hv with rfl | hcut
  · let i : Fin I.n := ⟨0, I.hn⟩
    have hi := I.bits_le i ∅
    simpa only [SMInst.v, (I.valuation i).empty] using hi
  · have hm : v ∈ singletonCutoffs I := (Finset.mem_filter.mp hcut).1
    obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp hm
    exact I.bits_le pair.1 {pair.2}

private theorem twoPower_height (j : ℕ) : Height j ((2 : ℚ) ^ j) := by
  have h : Height j (((2 : ℕ) ^ j : ℕ) : ℚ) := by
    constructor
    · simp
    · simpa using (Nat.one_le_pow j 2 (by decide))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem trialTarget_bits (I : SMInst) {T : ℚ} (hT : T ∈ targetTrials I) :
    (ratBits T).length ≤ 4 * (I.B + I.m) + 9 := by
  unfold targetTrials at hT
  split at hT
  · simp at hT
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hT
    have hj' : j ≤ I.m := (Nat.lt_succ_iff.mp (List.mem_range.mp hj)).trans
      ((Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le)
    have h := SMValuation.ratBits_le_of_height
      ((twoPower_height j).mul (SMValuation.height_of_ratBits (singletonThreshold_bits I)))
    omega

theorem scheduleBits_le (I : SMInst) :
    (pack ((targetTrials I).map ratBits)).length ≤ 19 * (I.n + I.m + I.B + 1)^2 := by
  let S := I.n + I.m + I.B + 1
  have hcount : (targetTrials I).length ≤ S := (trialCount_le I).trans (by dsimp only [S]; omega)
  have hf : ∀ w ∈ (targetTrials I).map ratBits, w.length ≤ 9*S := by
    intro w hw
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hw
    have hh := trialTarget_bits I hT
    dsimp only [S]
    omega
  calc
    _ ≤ (targetTrials I).length * (2 * (9 * S) + 1) := by
      simpa only [List.length_map] using packLength_bound hf
    _ ≤ S * (19 * S) := Nat.mul_le_mul hcount (by dsimp only [S]; omega)
    _ = _ := by dsimp only [S]; ring

theorem targetInput_length (I : SMInst) {h : ℕ} (hd : h ≤ I.n)
    {T : ℚ} (hT : T ∈ targetTrials I) :
    (targetInput I h T).length ≤ 30 * (I.n + I.m + I.B + 1) := by
  have hn := bitsLength_le I.n
  have hm := bitsLength_le I.m
  have hh := (bitsLength_le h).trans hd
  have ht := trialTarget_bits I hT
  simp only [targetInput, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    frameLength]
  omega

end TrialEnvelope

private theorem dimensionBits (n : ℕ) : (natBits n).length ≤ n := by
  rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem scoreBits (I : SMInst) (a : SMAlloc I) : (ratBits (smScore I a)).length ≤ I.B := by
  obtain ⟨i, _, exactScore⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ (fun i : Fin I.n => I.v i (smBundle I a i))
  change smScore I a = I.v i (smBundle I a i) at exactScore
  rw [exactScore]
  exact I.bits_le i (smBundle I a i)

private theorem allocationBits (I : SMInst) (a : SMAlloc I) :
    (smOut I a).length ≤ I.m * (2 * I.n + 1) := by
  apply SantaClaus.FFE.tab_length
  intro g
  cases eq : a g with
  | none => exact (dimensionBits 0).trans (Nat.zero_le _)
  | some i => exact (dimensionBits (i.val + 1)).trans i.isLt

private def baseWord (I : SMInst) : ℕ := I.n + I.m + I.B + 1
private def timeScale (I : SMInst) (h : ℕ) : ℝ := (I.n : ℝ)^h * (I.m + I.B + 1 : ℝ)
private def queryScale (I : SMInst) (h : ℕ) : ℕ := I.n^h * (I.m + 1)

private theorem timeScale_one (I : SMInst) (h : ℕ) : 1 ≤ timeScale I h := by
  unfold timeScale
  have n : (1 : ℝ) ≤ I.n := by exact_mod_cast I.hn
  have tail : (1 : ℝ) ≤ I.m + I.B + 1 :=
    le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ n) tail

private theorem n_pow_le (I : SMInst) {h : ℕ} (hh : 1 ≤ h) : (I.n : ℝ) ≤ (I.n : ℝ)^h := by
  simpa only [pow_one] using (pow_le_pow_right₀ (show (1 : ℝ) ≤ I.n by exact_mod_cast I.hn) hh)

private theorem baseWord_le_timeScale (I : SMInst) {h : ℕ} (hh : 1 ≤ h) :
    (baseWord I : ℝ) ≤ 2 * timeScale I h := by
  simp only [baseWord, Nat.cast_add, Nat.cast_one, timeScale]
  have hp : (1 : ℝ) ≤ (I.n : ℝ)^h := one_le_pow₀ (by exact_mod_cast I.hn)
  have tail : (1 : ℝ) ≤ I.m + I.B + 1 :=
    le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have first := le_mul_of_one_le_right (zero_le_one.trans hp) tail
  have second := le_mul_of_one_le_left (zero_le_one.trans tail) hp
  linarith only [first, second, n_pow_le I hh]

private theorem pendingBits (I : SMInst) {targets : List ℚ}
    (s : List.IsSuffix targets (targetTrials I)) :
    (pendingWord targets).length ≤ 19 * (baseWord I)^2 := by
  obtain ⟨left, eq⟩ := s
  have whole := TrialEnvelope.scheduleBits_le I
  rw [← eq, List.map_append] at whole
  simp only [pack, List.flatMap_append, List.length_append] at whole
  exact (Nat.le_add_left _ _).trans whole

private theorem baseWord_one (I : SMInst) : 1 ≤ baseWord I := by unfold baseWord; omega

private theorem baseWord_sq (I : SMInst) : baseWord I ≤ (baseWord I)^2 := by
  simpa only [pow_one] using (Nat.pow_le_pow_right (by have := baseWord_one I; omega : 0 < baseWord I)
    (show 1 ≤ 2 by decide))

set_option maxHeartbeats 500000 in
private theorem stateBits (I : SMInst) (h : ℕ) (targets : List ℚ) (a : SMAlloc I)
    (depth : h ≤ I.n) (suffix : List.IsSuffix targets (targetTrials I)) :
    (state I h targets a).length ≤ 100 * (baseWord I)^2 := by
  have hn := dimensionBits I.n
  have hm := dimensionBits I.m
  have hh := (dimensionBits h).trans depth
  have p := pendingBits I suffix
  have alloc := allocationBits I a
  have cost := scoreBits I a
  have n₀ : I.n ≤ baseWord I := by unfold baseWord; omega
  have m₀ : I.m ≤ baseWord I := by unfold baseWord; omega
  have n := n₀.trans (baseWord_sq I)
  have m := m₀.trans (baseWord_sq I)
  have b : I.B ≤ (baseWord I)^2 := (show I.B ≤ baseWord I by unfold baseWord; omega).trans (baseWord_sq I)
  have nm : I.m * I.n ≤ (baseWord I)^2 := by simpa only [pow_two] using Nat.mul_le_mul m₀ n₀
  have unit : 1 ≤ (baseWord I)^2 := (baseWord_one I).trans (baseWord_sq I)
  simp only [state, header, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, frame, List.length_replicate, List.length_cons]
  nlinarith only [hn,hm,hh,p,alloc,cost,n,m,b,nm,unit]

private theorem budgetSmall {X : Type} {S : Scale X} {I : X → SMInst} {h : X → ℕ}
    (same : ∀ x, S.bound x = timeScale (I x) (h x)) (hpos : ∀ x, 1 ≤ h x) :
    S.Small fun x => (baseWord (I x) : ℝ) :=
  ⟨2,1,fun x => by simpa only [same, pow_one, Nat.cast_ofNat] using baseWord_le_timeScale (I x) (hpos x)⟩

private theorem polyNatWord {X : Type} {S : Scale X} {W : X → Word} {N : X → ℕ}
    (base : S.Small fun x => (N x : ℝ)) (k d : ℕ)
    (length : ∀ x, (W x).length ≤ k * (N x)^d) : S.Small fun x => (W x).length := by
  apply ((S.const k).mul (base.pow (fun x => Nat.cast_nonneg _) d)
    (fun x => Nat.cast_nonneg _) (fun x => by positivity)).mono
  intro x
  exact_mod_cast length x

private def targetTime (C d : ℕ) (I : SMInst) (h : ℕ) (T : ℚ) : ℝ :=
  (C : ℝ) * (I.n : ℝ)^(d*h) * ((I.m + I.B + (targetInput I h T).length + 1 : ℕ) : ℝ)^d

private structure BodyCase (P : OracleProgram) (C d : ℕ) where
  I : SMInst
  h : ℕ
  positive : 1 ≤ h
  depth : h ≤ I.n
  targets : List ℚ
  suffix : List.IsSuffix targets (targetTrials I)
  best : SMAlloc I
  result : Option (SMAlloc I)
  calls : ℕ
  solve : targets ≠ [] → OracleRuns P (valueOracle I) (targetInput I h (targets.headD 0))
    (targetReply I result) calls (targetTime C d I h (targets.headD 0))

private def bodyScale {P : OracleProgram} {C d : ℕ} : Scale (BodyCase P C d) :=
  ⟨fun x => timeScale x.I x.h, fun x => timeScale_one x.I x.h⟩

private def stateIn {P : OracleProgram} {C d : ℕ} (x : BodyCase P C d) : Word :=
  state x.I x.h x.targets x.best

private def stateOut {P : OracleProgram} {C d : ℕ} (x : BodyCase P C d) : Word :=
  if x.targets = [] then oracleLoopDone (smOut x.I x.best)
  else oracleLoopNext (state x.I x.h x.targets.tail (afterResult x.I x.best x.result))

private def scoreCalls {P : OracleProgram} {C d : ℕ} (x : BodyCase P C d) : ℕ :=
  if x.result.isSome then x.I.n else 0

private def bodyCalls {P : OracleProgram} {C d : ℕ} (x : BodyCase P C d) : ℕ :=
  if x.targets = [] then 0 else x.calls + scoreCalls x

private def route {f : Word → Prop} [DecidablePred f] (w : Word) : Word := branchInput (decide (f w)) w

private theorem route_fp {f : Word → Prop} [DecidablePred f] (hf : FPPred f) :
    (route (f := f)) ∈ FP := by
  have choose := hf.ite_mem_FP (pack2_fp (constFn_mem_FP [true]) id_mem_FP)
    (pack2_fp (constFn_mem_FP [false]) id_mem_FP)
  exact mem_FP_of_eq (g := route (f := f)) choose fun w => by
    by_cases h : f w <;> simp [route, branchInput, h]

private theorem verifySize (I : SMInst) (a : SMAlloc I) :
    (pack [natBits I.n, natBits I.m, smOut I a]).length ≤ 16 * (baseWord I)^2 := by
  have hn := dimensionBits I.n
  have hm := dimensionBits I.m
  have alloc := allocationBits I a
  have n₀ : I.n ≤ baseWord I := by unfold baseWord; omega
  have m₀ : I.m ≤ baseWord I := by unfold baseWord; omega
  have n := n₀.trans (baseWord_sq I)
  have m := m₀.trans (baseWord_sq I)
  have nm : I.m * I.n ≤ (baseWord I)^2 := by simpa only [pow_two] using Nat.mul_le_mul m₀ n₀
  have unit : 1 ≤ (baseWord I)^2 := (baseWord_one I).trans (baseWord_sq I)
  simp only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, frame, List.length_replicate, List.length_cons]
  nlinarith only [hn,hm,alloc,n,m,nm,unit]

private theorem target_mem {P : OracleProgram} {C d : ℕ} (x : BodyCase P C d)
    (multiple : x.targets ≠ []) : x.targets.headD 0 ∈ targetTrials x.I := by
  obtain ⟨start, eq⟩ := x.suffix
  rw [← eq, List.mem_append]
  right
  cases h : x.targets with
  | nil => exact (multiple h).elim
  | cons t ts => simp

private theorem hasTarget_iff {P : OracleProgram} {C d : ℕ} (x : BodyCase P C d) :
    hasTarget (stateIn x) ↔ x.targets ≠ [] := by
  cases h : x.targets with
  | nil => simp [stateIn, h]
  | cons T Ts => simp [stateIn, h]

set_option maxHeartbeats 1800000 in
private theorem compileBody (Solve Verify : OracleProgram) (C d A a : ℕ)
    (scoreStage : ∀ (I : SMInst) (b : SMAlloc I),
      let w := pack [natBits I.n, natBits I.m, smOut I b]
      OracleRuns Verify (valueOracle I) w (ratBits (smScore I b)) I.n
        (wordBudget A a I.n I.m I.B w.length)) :
    ∃ (P : OracleProgram) (K k : ℕ), ∀ x : BodyCase Solve C d,
      OracleRuns P (valueOracle x.I) (stateIn x) (stateOut x) (bodyCalls x)
        ((K : ℝ) * (timeScale x.I x.h)^k) := by
  let X := BodyCase Solve C d
  let S : Scale X := bodyScale
  let p (x : X) := x.targets ≠ []
  let Y := {x : X // p x}
  let Sy := restrict S p
  let xword (x : Y) := stateIn x.val
  let target (x : Y) := targetInput x.val.I x.val.h (x.val.targets.headD 0)
  let response (x : Y) := targetReply x.val.I x.val.result
  let anchored (x : Y) := pack [xword x, response x]
  let oracle (x : Y) := valueOracle x.val.I
  let output (x : Y) := stateOut x.val
  let zscore (x : Y) := scoreCalls x.val
  have inputBound : S.Small fun x => (stateIn x).length :=
    polyNatWord (budgetSmall (S := S) (fun _ => rfl) fun x => x.positive) 100 2
      (fun x => stateBits x.I x.h x.targets x.best x.depth x.suffix)
  have original : Sy.Small fun x => (xword x).length := restrict_small inputBound
  have base : Sy.Small fun x => (baseWord x.val.I : ℝ) :=
    budgetSmall (fun _ => rfl) (fun x => x.val.positive)
  have boundedTarget : Sy.Small fun x => (target x).length := polyNatWord base 30 1 (fun x => by
    simpa only [pow_one, target, baseWord] using TrialEnvelope.targetInput_length x.val.I x.val.depth
      (target_mem x.val x.property))
  have power : Sy.Small fun x => (x.val.I.n : ℝ)^x.val.h := by
    apply Sy.self.mono
    intro x
    have tail : (1 : ℝ) ≤ x.val.I.m + x.val.I.B + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) x.val.I.m, Nat.cast_nonneg (α := ℝ) x.val.I.B]
    exact le_mul_of_one_le_right (by positivity) tail
  have rest : Sy.Small fun x => ((x.val.I.m + x.val.I.B + (target x).length + 1 : ℕ) : ℝ) := by
    apply (base.add boundedTarget).mono
    intro x
    unfold baseWord
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) x.val.I.n]
  have actualTime : Sy.Small fun x => targetTime C d x.val.I x.val.h (x.val.targets.headD 0) := by
    have b := (Sy.const C).mul (power.pow (fun _ => by positivity) d) (fun _ => by positivity)
      (fun _ => by positivity)
    have b' := b.mul (rest.pow (fun _ => by positivity) d) (fun _ => by positivity)
      (fun _ => by positivity)
    simpa only [targetTime, target, ← pow_mul, Nat.mul_comm d] using b'
  let prep : Scaled Sy oracle xword (fun x => pack [xword x,target x]) (fun _ => 0) :=
    Scaled.pure original (pack2_fp id_mem_FP request_fp) (fun x => by
      have parse : request (xword x) = target x := by
        cases h : x.val.targets with
        | nil => exact (x.property h).elim
        | cons T Ts => simp [xword, stateIn, target, h]
      change pack [xword x, request (xword x)] = _
      rw [parse])
  let step : Scaled Sy oracle target response (fun x => x.val.calls) :=
    ⟨Solve, _, actualTime, fun x => x.val.solve x.property⟩
  let solve : Scaled Sy oracle xword anchored (fun x => x.val.calls) :=
    by simpa only [Nat.zero_add] using prep.seq (step.retain boundedTarget original)
  let eligible (x : Y) := x.val.result.isSome = true
  let Z := {x : Y // eligible x}
  let Sz := restrict Sy eligible
  let ranked (z : Z) : SMAlloc z.val.val.I := z.val.val.result.get z.property
  have ranked_eq (z : Z) : z.val.val.result = some (ranked z) := by
    change z.val.val.result = some (z.val.val.result.get z.property)
    exact (Option.some_get _).symm
  let scoreInput (z : Z) := pack [natBits z.val.val.I.n, natBits z.val.val.I.m, smOut z.val.val.I (ranked z)]
  let scoreOutput (z : Z) := ratBits (smScore z.val.val.I (ranked z))
  have anchoredSmall : Sz.Small fun z => (anchored z.val).length := restrict_small solve.size
  have scoreSmall : Sz.Small fun z => (scoreInput z).length :=
    polyNatWord (restrict_small base) 16 2 (fun z => verifySize z.val.val.I (ranked z))
  let vquery : Scaled Sz (fun z => oracle z.val) scoreInput scoreOutput (fun z => z.val.val.I.n) := by
    have inner : Sz.Small fun z => (z.val.val.I.n + z.val.val.I.m + z.val.val.I.B + (scoreInput z).length : ℝ) := by
      apply ((restrict_small base).add scoreSmall).mono
      intro z
      simp only [baseWord, Nat.cast_add, Nat.cast_one]
      linarith
    exact ⟨Verify, _, inner.poly (fun _ => by positivity) A a,
      fun z => scoreStage z.val.val.I (ranked z)⟩
  let beforeScore : Scaled Sz (fun z => oracle z.val) (fun z => anchored z.val)
      (fun z => pack [anchored z.val, scoreInput z]) (fun _ => 0) :=
    Scaled.pure anchoredSmall (pack2_fp id_mem_FP scoreRequest_fp) (fun z => by
      change pack [anchored z.val, scoreRequest (anchored z.val)] = _
      simp only [anchored, response, ranked_eq, xword, stateIn, scoreRequest_exact, scoreInput])
  let scoring := beforeScore.seq (vquery.retain scoreSmall anchoredSmall)
  let afterScore : Scaled Sz (fun z => oracle z.val)
      (fun z => pack [anchored z.val, scoreOutput z]) (fun z => output z.val) (fun _ => 0) :=
    Scaled.pure scoring.size update_fp (fun z => by
      have legal : z.val.val.targets ≠ [] := z.val.property
      cases h : z.val.val.targets with
      | nil => exact (legal h).elim
      | cons T Ts =>
        simp [output, stateOut, anchored, xword, stateIn, response, scoreOutput,
          h, ranked_eq z, afterResult, update_exact])
  let yes : Scaled Sz (fun z => oracle z.val) (fun z => anchored z.val) (fun z => output z.val)
      (fun z => zscore z.val) := by
    have exactCount (z : Z) : zscore z.val = z.val.val.I.n := by
      simp only [zscore, scoreCalls, ranked_eq z, Option.isSome_some, ite_true]
    simpa only [exactCount, Nat.zero_add, Nat.add_zero] using scoring.seq afterScore
  let no : Scaled (restrict Sy (fun x => ¬ eligible x)) (fun z => oracle z.val)
      (fun z => anchored z.val) (fun z => output z.val) (fun z => zscore z.val) := by
    let N := {x : Y // ¬ eligible x}
    have rejectCall : Scaled (restrict Sy (fun x => ¬ eligible x)) (fun z => oracle z.val)
        (fun z => anchored z.val) (fun z => output z.val) (fun _ => 0) :=
      Scaled.pure (restrict_small solve.size) reject_fp (fun z => by
        have notSome : z.val.val.result = none := by
          simpa [eligible] using z.property
        have legal : z.val.val.targets ≠ [] := z.val.property
        cases h : z.val.val.targets with
        | nil => exact (legal h).elim
        | cons T Ts =>
          simp [output, stateOut, anchored, xword, stateIn, h, notSome, afterResult, reject_exact])
    have exactCount (z : N) : zscore z.val = 0 := by
      have none : z.val.val.result = Option.none := by simpa [eligible] using z.property
      simp [zscore, scoreCalls, none]
    simpa only [exactCount] using rejectCall
  obtain ⟨select, E, e, selectRun⟩ := runs_of_fp (route_fp accepted_fp)
  have pick (x : Y) : Runs select (anchored x) (branchInput (decide (eligible x)) (anchored x))
      ((E : ℝ) * ((anchored x).length + 1 : ℝ)^e) := by
    have test : accepted (anchored x) ↔ eligible x := by
      cases h : x.val.result <;> simp [anchored, response, eligible, h]
    have tag : decide (accepted (anchored x)) = decide (eligible x) := by
      by_cases yes : eligible x
      · simp [yes, test.mpr yes]
      · simp [yes, test.not.mpr yes]
    have actual := selectRun (anchored x)
    rw [show route (f := accepted) (anchored x) = branchInput (decide (eligible x)) (anchored x)
      from congrArg (fun b => branchInput b (anchored x)) tag] at actual
    exact actual
  let verified := Scaled.branch solve.size pick yes no
  let many : Scaled Sy oracle xword output (fun x => bodyCalls x.val) := by
    have eq (x : Y) : bodyCalls x.val = x.val.calls + zscore x := by
      have nonempty : x.val.targets ≠ [] := x.property
      simp [bodyCalls, zscore, nonempty]
    simpa only [eq] using solve.seq verified
  let done : Scaled (restrict S (fun x => ¬ p x)) (fun x => valueOracle x.val.I)
      (fun x => stateIn x.val) (fun x => stateOut x.val) (fun x => bodyCalls x.val) := by
    let N := {x : X // ¬ p x}
    have endStage : Scaled (restrict S (fun x => ¬ p x)) (fun x => valueOracle x.val.I)
        (fun x => stateIn x.val) (fun x => stateOut x.val) (fun _ => 0) :=
      Scaled.pure (restrict_small inputBound) stop_fp (fun x => by
        have nil : x.val.targets = [] := not_not.mp x.property
        simp [stateIn, stateOut, nil])
    have exactCount (x : N) : bodyCalls x.val = 0 := by
      have nil : x.val.targets = [] := not_not.mp x.property
      simp [bodyCalls, nil]
    simpa only [exactCount] using endStage
  obtain ⟨routeFirst, F, f, routeRun⟩ := runs_of_fp (route_fp hasTarget_fp)
  have first (x : X) : Runs routeFirst (stateIn x) (branchInput (decide (p x)) (stateIn x))
      ((F : ℝ) * ((stateIn x).length + 1 : ℝ)^f) :=
    by
      have equiv : hasTarget (stateIn x) ↔ p x := hasTarget_iff x
      have tag : decide (hasTarget (stateIn x)) = decide (p x) := by
        by_cases yes : p x
        · simp [yes, equiv.mpr yes]
        · simp [yes, equiv.not.mpr yes]
      have actual := routeRun (stateIn x)
      rw [show route (f := hasTarget) (stateIn x) = branchInput (decide (p x)) (stateIn x)
        from congrArg (fun b => branchInput b (stateIn x)) tag] at actual
      exact actual
  let complete : Scaled S (fun x => valueOracle x.I) stateIn stateOut bodyCalls :=
    Scaled.branch (p := p) inputBound first many done
  obtain ⟨K,k,elapsed⟩ := complete.poly
  exact ⟨complete.program, K,k, fun x => (complete.run x).mono (elapsed x)⟩

private def SolveStage (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ (I : SMInst) (h : ℕ) (T : ℚ), 1 ≤ h → h ≤ roundsLog I.n → 0 < T →
    ∃ r : Option (SMAlloc I), targetGuarantee I h T r ∧
      StageRuns P I (targetInput I h T) (targetReply I r)
        (C * (queryScale I h)^d) (targetTime C d I h T)

private theorem declaredStage (P : OracleProgram) (C d : ℕ)
    (solver : ∀ (I : SMInst) (h : ℕ) (T : ℚ),
      1 ≤ h → h ≤ roundsLog I.n → 0 < T →
      let w := targetInput I h T
      ∃ a : Option (SMAlloc I), targetGuarantee I h T a ∧
        StageRuns P I w (targetReply I a)
          (C * (I.n ^ h) ^ d * (I.m + 1) ^ d)
          ((C : ℝ) * (I.n : ℝ) ^ (d * h) *
            ((I.m + I.B + w.length + 1 : ℕ) : ℝ) ^ d)) : SolveStage P C d := by
  intro I h T positive bounds target
  simpa only [queryScale, targetTime, mul_pow, mul_assoc] using solver I h T positive bounds target

private theorem scopedBody (Solve : OracleProgram) (C d : ℕ) (solver : SolveStage Solve C d) :
    ∃ (Body : OracleProgram) (K k : ℕ), ∀ (I : SMInst) (h : ℕ),
      1 ≤ h → h ≤ roundsLog I.n → h ≤ I.n →
      TrialBody Body I h (C * (queryScale I h)^d + I.n) ((K : ℝ) * (timeScale I h)^k) := by
  obtain ⟨Verify,A,a,verified⟩ := verifyAllocation
  obtain ⟨Body,K,k,body⟩ := compileBody Solve Verify C d A a verified
  refine ⟨Body,K,k,fun I h positive rounds depth => ⟨?_,?_⟩⟩
  · intro best
    let x : BodyCase Solve C d := ⟨I,h,positive,depth,[],⟨targetTrials I, by simp⟩,best,none,0,
      fun absurd => (absurd rfl).elim⟩
    simpa [x, stateIn, stateOut, bodyCalls] using body x
  · intro T Ts suffix best
    have mem : T ∈ targetTrials I := by
      obtain ⟨front, equal⟩ := suffix
      rw [← equal]
      simp
    obtain ⟨result, good, calls, callCap, run⟩ := solver I h T positive rounds (targetTrials_pos I mem)
    let x : BodyCase Solve C d := ⟨I,h,positive,depth,T::Ts,suffix,best,result,calls,fun _ => run⟩
    refine ⟨result,good,bodyCalls x,?_,?_⟩
    · have scoreBound : scoreCalls x ≤ I.n := by unfold scoreCalls; split <;> simp [x]
      have actual : bodyCalls x = calls + scoreCalls x := by simp [bodyCalls, x]
      rw [actual]
      exact Nat.add_le_add callCap scoreBound
    · simpa [stateIn, stateOut, x] using body x

private theorem emptyScore (I : SMInst) : smScore I (fun _ => none) = 0 := by
  have empty (i : Fin I.n) : smBundle I (fun _ => none) i = ∅ := by simp [smBundle]
  apply le_antisymm
  · let i : Fin I.n := ⟨0,I.hn⟩
    simpa only [empty, SMInst.v, (I.valuation i).empty] using smScore_le I (fun _ => none) i
  · exact (le_smScore_iff I _ _).mpr (fun i => (I.valuation i).nonneg _)

private def start (I : SMInst) (h : ℕ) : Word :=
  oracleLoopInput ((targetTrials I).length + 1) (state I h (targetTrials I) (fun _ => none))

private theorem startBits (I : SMInst) (h : ℕ) (hh : h ≤ I.n) :
    (start I h).length ≤ 208 * (baseWord I)^2 := by
  have stateB := stateBits I h (targetTrials I) (fun _ => none) hh ⟨[], by simp⟩
  have clock : (natBits ((targetTrials I).length + 1)).length ≤ I.m + 2 :=
    (dimensionBits _).trans (by have := TrialEnvelope.trialCount_le I; omega)
  have word : I.m + 2 ≤ 2 * (baseWord I)^2 := by
    have m : I.m + 1 ≤ baseWord I := by unfold baseWord; omega
    have u := baseWord_one I
    linarith only [m,u,baseWord_sq I]
  have unit := (baseWord_one I).trans (baseWord_sq I)
  simp only [start, oracleLoopInput, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, frame, List.length_replicate, List.length_cons]
  linarith only [stateB,clock,word,unit]

private theorem queryLoopBound (I : SMInst) {h C d : ℕ} (hh : 1 ≤ h) :
    (targetTrials I).length * (C * (queryScale I h)^d + I.n) ≤
      (C + 1) * (queryScale I h)^(d+2) := by
  let Q := queryScale I h
  have np : 1 ≤ I.n^h := Nat.one_le_pow h I.n I.hn
  have mQ : I.m + 1 ≤ Q := by
    unfold Q queryScale
    exact Nat.le_mul_of_pos_left _ (by omega)
  have nQ : I.n ≤ Q := by
    have hrs := n_pow_le I hh
    have hn : I.n ≤ I.n^h := by exact_mod_cast hrs
    exact hn.trans (Nat.le_mul_of_pos_right _ (by omega))
  have Qp : 0 < Q := I.hn.trans_le nQ
  have extra : Q ≤ Q^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right Qp (show 1 ≤ d+1 by omega)
  have core : Q^d ≤ Q^(d+1) := Nat.pow_le_pow_right Qp (by omega)
  have step : C * Q^d + I.n ≤ (C+1) * Q^(d+1) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left C core) (nQ.trans extra)
  calc
    _ ≤ Q * ((C+1) * Q^(d+1)) :=
      Nat.mul_le_mul ((TrialEnvelope.trialCount_le I).trans mQ) step
    _ = _ := by
      change Q * ((C+1) * Q^(d+1)) = (C+1)*Q^(d+2)
      calc
        _ = (C+1) * (Q^(d+1)*Q) := by ac_rfl
        _ = _ := congrArg ((C+1)* ·) (pow_succ Q (d+1)).symm

private theorem loss_pos_nat {n : ℕ} (hn : 0 < n) (h : ℕ) : 0 < lossSC n h := by
  have rounds : 0 < roundsLog n := by
    rw [roundsLog_eq]
    exact Nat.clog_pos (by decide) (by omega)
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold congestionSC
  positivity

private theorem loss_pos_rat {n : ℕ} (hn : 0 < n) (h : ℕ) : (0 : ℚ) < lossSC n h := by
  exact_mod_cast loss_pos_nat hn h

private theorem loopTime_nonneg {P : OracleProgram} {oracle : WordOracle} {fuel : ℕ}
    {input output : Word} {calls : ℕ} {time : ℝ}
    (trace : OracleLoopTrace P oracle fuel input output calls time) : 0 ≤ time := by
  induction trace with
  | done step => exact run_nonneg step
  | next step _ ih => exact add_nonneg (run_nonneg step) ih

set_option maxHeartbeats 750000 in
private theorem runTargets (Solve : OracleProgram) (C d : ℕ) (solver : SolveStage Solve C d) :
    ∃ (Loop : OracleProgram) (K k : ℕ), ∀ (I : SMInst) (h : ℕ),
      1 ≤ h → h ≤ roundsLog I.n → h ≤ I.n →
      ∃ a : SMAlloc I, (smOpt I : ℝ) ≤ 2 * (lossSC I.n h : ℝ) * (smScore I a : ℝ) ∧
        StageRuns Loop I (start I h) (smOut I a)
          ((C+1) * (queryScale I h)^(d+2)) ((K : ℝ) * (timeScale I h)^k) := by
  obtain ⟨Body,K,k,kBody⟩ := scopedBody Solve C d solver
  obtain ⟨Loop,E,e,loop⟩ := OracleProgram.boundedLoop Body
  let coeff := 4*K + 832 + 1
  let degree := k+2
  refine ⟨Loop,E*coeff^e,degree*e,fun I h positive rounds depth => ?_⟩
  let S := timeScale I h
  let ts := targetTrials I
  let stepTime : ℝ := K * S^k
  have nn : 0 ≤ stepTime := by dsimp [stepTime,S,timeScale]; positivity
  obtain ⟨best,q,t,_,results,count,spent,trace⟩ := trialTrace nn (kBody I h positive rounds depth)
    ts (fun _ => none) ⟨[], by simp [ts]⟩
  refine ⟨best, outcomes_factor I h best (loss_pos_rat I.hn h) results,
    q, count.trans (queryLoopBound I positive), ?_⟩
  apply (loop _ _ _ _ _ _ trace).mono
  have one := timeScale_one I h
  change 1 ≤ S at one
  have wordBase := baseWord_le_timeScale I positive
  change (baseWord I : ℝ) ≤ 2*S at wordBase
  have clock : ((ts.length : ℝ) + 1) ≤ 4 * S := by
    have clockNat : ts.length + 1 ≤ 2 * baseWord I := by
      have count := TrialEnvelope.trialCount_le I
      dsimp [ts,baseWord]
      omega
    have castNat : (ts.length : ℝ) + 1 ≤ 2 * (baseWord I : ℝ) := by exact_mod_cast clockNat
    linarith only [castNat,wordBase]
  have elapsed : t ≤ (4*K : ℝ) * S^(k+1) := by
    apply spent.trans
    change ((ts.length : ℝ) + 1) * ((K : ℝ) * S^k) ≤ _
    calc
      _ ≤ (4*S) * ((K : ℝ) * S^k) := mul_le_mul_of_nonneg_right clock nn
      _ = _ := by rw [pow_succ]; ring
  have stateCap : ((start I h).length : ℝ) ≤ 832 * S^2 := by
    have words : ((start I h).length : ℝ) ≤ 208 * (baseWord I : ℝ)^2 := by exact_mod_cast startBits I h depth
    calc
      _ ≤ _ := words
      _ ≤ 208 * (2*S)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) wordBase _) (by positivity)
      _ = _ := by ring
  have ep := pow_le_pow_right₀ one (show k+1 ≤ degree by dsimp [degree]; omega)
  have sp := pow_le_pow_right₀ one (show 2 ≤ degree by dsimp [degree]; omega)
  have extra := pow_le_pow_right₀ one (Nat.zero_le degree)
  have top : t + ((start I h).length : ℝ) + 1 ≤ (coeff : ℝ) * S^degree := by
    push_cast [coeff]
    rw [add_mul,add_mul,one_mul]
    have advanceElapsed := mul_le_mul_of_nonneg_left ep (show (0 : ℝ) ≤ 4*K by positivity)
    have advanceState := mul_le_mul_of_nonneg_left sp (show (0 : ℝ) ≤ 832 by norm_num)
    rw [pow_zero] at extra
    linarith only [elapsed, stateCap, advanceElapsed, advanceState, extra]
  unfold start at top
  calc
    _ ≤ (E : ℝ) * ((coeff : ℝ) * S^degree)^e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        have ht := loopTime_nonneg trace
        positivity) top _) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]


private def StartStage (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ (I : SMInst) (h : ℕ), 1 ≤ h → h ≤ I.n →
    StageRuns P I (header I h) (start I h) (I.n*I.m) ((C : ℝ) * (baseWord I : ℝ)^d)

private def ManyStage (P : OracleProgram) (Q q C d : ℕ) : Prop :=
  ∀ (I : SMInst) (h : ℕ), 1 ≤ h → h ≤ roundsLog I.n → h ≤ I.n →
    ∃ a : SMAlloc I, (smOpt I : ℝ) ≤ 2 * (lossSC I.n h : ℝ) * (smScore I a : ℝ) ∧
      StageRuns P I (header I h) (smOut I a) (Q * (queryScale I h)^q)
        ((C : ℝ) * (timeScale I h)^d)

private theorem powTrade {L : ℝ} (_one : 1 ≤ L) (A k : ℕ) (t : ℝ) (h : t ≤ L) (zero : 0 ≤ t) :
    (A : ℝ) * t^k ≤ (A : ℝ) * L^k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero h _) (by positivity)

private theorem timeJoin {L : ℝ} (one : 1 ≤ L) (A a B b E e : ℕ) {t u : ℝ}
    (nonneg : 0 ≤ t + u + 1) (first : t ≤ (A : ℝ) * L^a) (second : u ≤ (B : ℝ) * L^b) :
    (E : ℝ) * (t+u+1)^e ≤ ((E * (A+B+1)^e : ℕ) : ℝ) * L^((a+b)*e) := by
  have la := pow_le_pow_right₀ one (Nat.le_add_right a b)
  have lb := pow_le_pow_right₀ one (Nat.le_add_left b a)
  have unit := one_le_pow₀ one (n := a+b)
  have top : t + u + 1 ≤ ((A+B+1 : ℕ) : ℝ) * L^(a+b) := by
    push_cast
    rw [add_mul,add_mul,one_mul]
    have fa := mul_le_mul_of_nonneg_left la (Nat.cast_nonneg (α := ℝ) A)
    have fb := mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg (α := ℝ) B)
    linarith only [first, second, fa, fb, unit]
  calc
    _ ≤ (E : ℝ) * (((A+B+1 : ℕ) : ℝ) * L^(a+b))^e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg top _) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]

private theorem enlarge {L : ℝ} (hL : 1 ≤ L) {C c D d : ℕ} (hC : C ≤ c) (hd : d ≤ D) :
    (C : ℝ) * L^d ≤ (c : ℝ) * L^D :=
  mul_le_mul (by exact_mod_cast hC) (pow_le_pow_right₀ hL hd) (by positivity) (by positivity)

private theorem query_one (I : SMInst) (h : ℕ) : 1 ≤ queryScale I h := by
  unfold queryScale
  exact Nat.mul_pos (Nat.pow_pos I.hn) (Nat.succ_pos _)

private theorem startLoop (Prepare Solve : OracleProgram) (A a C d : ℕ)
    (prepares : StartStage Prepare A a) (solves : SolveStage Solve C d) :
    ∃ (P : OracleProgram) (K k : ℕ), ManyStage P (C+2) (d+2) K k := by
  obtain ⟨Loop,B,b,loops⟩ := runTargets Solve C d solves
  obtain ⟨P,E,e,sequence⟩ := OracleProgram.seq Prepare Loop
  refine ⟨P,E*(A*2^a+B+1)^e,(a+b)*e,fun I h pos rounds depth => ?_⟩
  obtain ⟨q, hq, before⟩ := prepares I h pos depth
  obtain ⟨best, good, r, hr, after⟩ := loops I h pos rounds depth
  have cap₀ : I.n * I.m ≤ queryScale I h := by
    have n : I.n ≤ I.n^h := by exact_mod_cast n_pow_le I pos
    exact Nat.mul_le_mul n (Nat.le_add_right I.m 1)
  have cap := cap₀.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (query_one I h) (show 1 ≤ d+2 by omega))
  have queryCap : q+r ≤ (C+2)*(queryScale I h)^(d+2) := by
    have h := Nat.add_le_add (hq.trans cap) hr
    rwa [show C+2 = 1+(C+1) by omega, Nat.add_mul, Nat.one_mul]
  have time₁ : (A : ℝ) * (baseWord I : ℝ)^a ≤ ((A*2^a : ℕ) : ℝ) * (timeScale I h)^a := by
    calc
      _ ≤ (A : ℝ) * (2 * timeScale I h)^a :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (baseWord_le_timeScale I pos) _) (by positivity)
      _ = _ := by rw [mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  have run := sequence _ _ _ _ _ _ _ _ before after
  refine ⟨best,good,q+r,queryCap,run.mono ?_⟩
  exact timeJoin (timeScale_one I h) (A*2^a) a B b E e (by
    have t₁ := run_nonneg before
    have t₂ := run_nonneg after
    linarith) time₁ le_rfl

private theorem actualDepthBounds (I : SMInst) (mode : Mode) (valid : mode.valid) :
    1 ≤ mode.actualDepth I.n ∧ mode.actualDepth I.n ≤ roundsLog I.n := by
  have rounds : 1 ≤ roundsLog I.n := by
    rw [roundsLog_eq]
    exact Nat.clog_pos (by decide) (by have := I.hn; omega)
  cases mode with
  | depth b => exact ⟨le_min valid rounds,min_le_right _ _⟩
  | automatic => exact ⟨le_min (chosenDepth_rates I.hn).1 rounds,min_le_right _ _⟩

private def PositiveSelector (M : Machine) (A a : ℕ) : Prop :=
  (∀ (m : ℕ) (suffix : Word), Runs M (pack [natBits 1,natBits m] ++ suffix)
    (branchInput false (pack [natBits 1,natBits m])) ((A : ℝ) * (m + 2 : ℝ)^a)) ∧
  (∀ (n m : ℕ) (mode : Mode), 2 ≤ n → mode.valid → Runs M (publicInput n m mode)
    (branchInput true (pack [natBits n,natBits m,natBits (mode.actualDepth n)]))
    ((A : ℝ) * (n + m + 1 : ℝ)^a))

private def BareSolo (P : OracleProgram) (B b : ℕ) : Prop :=
  ∀ (I : SMInst), OracleRuns P (valueOracle I) (pack [natBits 1,natBits I.m])
    (smOut I (singleAllocation I)) 0 ((B : ℝ) * (I.m + 1 : ℝ)^b)

private theorem queryScale_real (I : SMInst) (h e : ℕ) :
    ((queryScale I h : ℕ) : ℝ)^e = (I.n : ℝ)^(e*h) * (I.m + 1 : ℝ)^e := by
  simp only [queryScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    mul_pow, ← pow_mul, Nat.mul_comm h e]

private theorem timeScale_real (I : SMInst) (h e : ℕ) :
    (timeScale I h)^e = (I.n : ℝ)^(e*h) * (I.m + I.B + 1 : ℝ)^e := by
  simp only [timeScale, mul_pow, ← pow_mul, Nat.mul_comm h e]

set_option maxHeartbeats 1200000 in
private theorem assembleUniform (Many Solo : OracleProgram) (Select : Machine) (Q q C d A a B b : ℕ)
    (many : ManyStage Many Q q C d) (solo : BareSolo Solo B b) (select : PositiveSelector Select A a) :
    ∃ (P : OracleProgram) (C' d' : ℕ), 0 < C' ∧ OracleCore P C' d' ∧ SingleAgentFast P C' d' := by
  obtain ⟨P,E,e,branch⟩ := OracleProgram.branch Select Many Solo
  let budgetOne := E*(A*2^a+B+1)^e
  let budgetMany := E*(A*2^a+C+1)^e
  let K := budgetOne+budgetMany+Q+1
  let degreeOne := (a+b)*e
  let degreeMany := (a+d)*e
  let D := degreeOne+degreeMany+q
  have fast : SingleAgentFast P K D := by
    intro I one suffix
    let L : ℝ := I.m + 1
    have L1 : 1 ≤ L := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have selected := select.1 I.m suffix
    have solved := solo I
    have taken := branch _ _ _ _ false _ _ _ selected (by simpa only [Bool.false_eq_true, ite_false] using solved)
    have head : (A : ℝ) * (I.m + 2 : ℝ)^a ≤ ((A*2^a : ℕ) : ℝ) * L^a := by
      calc
        _ ≤ (A : ℝ) * (2*L)^a := powTrade (by linarith [L1]) A a _
          (by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) I.m]) (by positivity)
        _ = _ := by rw [mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    have elapsed := timeJoin L1 (A*2^a) a B b E e (by positivity) head (show (B : ℝ) * L^b ≤ _ from le_rfl)
    have more := enlarge L1 (show budgetOne ≤ K by dsimp [K]; omega) (show degreeOne ≤ D by dsimp [D]; omega)
    have run := taken.mono (elapsed.trans more)
    simpa only [one] using run
  refine ⟨P,K,D,by dsimp [K]; omega,fun I mode valid => ?_,fast⟩
  let h := mode.actualDepth I.n
  have legal := actualDepthBounds I mode valid
  by_cases one : I.n = 1
  · have run := fast I one (pack mode.fields)
    have inputEq : publicInput I.n I.m mode = pack [natBits I.n,natBits I.m] ++ pack mode.fields := by
      simp [publicInput, pack]
    have larger : (K : ℝ) * (I.m+1 : ℝ)^D ≤
        (K : ℝ) * (I.n : ℝ)^(D*h) * (I.m + I.B + 1 : ℝ)^D := by
      rw [one, Nat.cast_one, one_pow, mul_one]
      exact powTrade (by linarith [Nat.cast_nonneg (α := ℝ) I.m, Nat.cast_nonneg (α := ℝ) I.B]) K D _
        (by linarith [Nat.cast_nonneg (α := ℝ) I.B]) (by positivity)
    refine ⟨singleAllocation I,0,?_,by rw [inputEq]; exact run.mono larger, ?_⟩
    · rw [Nat.cast_zero]
      positivity
    rw [← singleAllocation_opt I one]
    have zero : (0 : ℝ) ≤ smScore I (singleAllocation I) := by
      exact_mod_cast (le_smScore_iff I _ 0).mpr (fun i => (I.valuation i).nonneg _)
    have nontrivial : (1 : ℝ) ≤ lossSC I.n h := by exact_mod_cast loss_pos_nat I.hn h
    nlinarith only [mul_nonneg zero (show 0 ≤ 2*(lossSC I.n h : ℝ)-1 by linarith)]
  · have multi : 2 ≤ I.n := by have := I.hn; omega
    have depth : h ≤ I.n := legal.2.trans (roundsLog_le_agents multi)
    obtain ⟨best,good,calls,counts,solved⟩ := many I h legal.1 legal.2 depth
    have selected : Runs Select (publicInput I.n I.m mode) (branchInput true (header I h))
        ((A : ℝ) * (I.n + I.m + 1 : ℝ)^a) := select.2 I.n I.m mode multi valid
    have taken := branch _ _ _ _ true _ _ _ selected (by simpa only [ite_true] using solved)
    let L := timeScale I h
    have L1 : 1 ≤ L := timeScale_one I h
    have preBase : (I.n : ℝ) + I.m + 1 ≤ 2*L := by
      have limits := baseWord_le_timeScale I legal.1
      simp only [baseWord, Nat.cast_add, Nat.cast_one] at limits
      linarith [Nat.cast_nonneg (α := ℝ) I.B]
    have pre : (A : ℝ) * (I.n + I.m + 1 : ℝ)^a ≤ ((A*2^a : ℕ) : ℝ) * L^a := by
      calc
        _ ≤ (A : ℝ) * (2*L)^a := powTrade (by linarith [L1]) A a _ preBase (by positivity)
        _ = _ := by rw [mul_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    have intermediate := timeJoin L1 (A*2^a) a C d E e (by positivity) pre
      (show (C : ℝ) * L^d ≤ _ from le_rfl)
    have more := enlarge L1 (show budgetMany ≤ K by dsimp [K]; omega)
      (show degreeMany ≤ D by dsimp [D]; omega)
    have runtime := taken.mono (intermediate.trans more)
    have count : (calls : ℝ) ≤ (K : ℝ) * ((queryScale I h : ℕ) : ℝ)^D := by
      have previous : (calls : ℝ) ≤ (Q : ℝ) * ((queryScale I h : ℕ) : ℝ)^q := by exact_mod_cast counts
      exact previous.trans (enlarge (by exact_mod_cast query_one I h)
        (show Q ≤ K by dsimp [K]; omega) (show q ≤ D by dsimp [D]; omega))
    refine ⟨best,calls,?_,?_,good⟩
    · simpa only [queryScale_real, mul_assoc] using count
    · change OracleRuns P (valueOracle I) (publicInput I.n I.m mode) (smOut I best) calls
        ((K : ℝ) * (I.n : ℝ)^(D*h) * (I.m + I.B + 1 : ℝ)^D)
      simpa only [L,timeScale_real,mul_assoc] using runtime

/-- Compile all public algorithm branches from one verified fixed-target solver. -/
theorem oracleAlgorithm_of_solveTarget
    (solver : ∃ (P : OracleProgram) (C d : ℕ), ∀ (I : SMInst) (h : ℕ) (T : ℚ),
      1 ≤ h → h ≤ roundsLog I.n → 0 < T →
      let w := targetInput I h T
      ∃ a : Option (SMAlloc I), targetGuarantee I h T a ∧
        StageRuns P I w (targetReply I a)
          (C * (I.n ^ h) ^ d * (I.m + 1) ^ d)
          ((C : ℝ) * (I.n : ℝ) ^ (d * h) *
            ((I.m + I.B + w.length + 1 : ℕ) : ℝ) ^ d)) :
    ∃ (P : OracleProgram) (C d : ℕ), 0 < C ∧ OracleCore P C d ∧ SingleAgentFast P C d := by
  obtain ⟨Solve,J,j,solves⟩ := solver
  obtain ⟨Prepare,A,a,initial⟩ := TrialStartup.trialStartup
  have starts : StartStage Prepare A a := by
    intro I h positive depth
    simpa only [StageRuns, TrialStartup.header, TrialStartup.initialInput, header, start, state,
      pendingWord, emptyScore, baseWord, Nat.cast_add, Nat.cast_one] using initial I h positive depth
  obtain ⟨Many,C,d,many⟩ := startLoop Prepare Solve A a J j starts (declaredStage Solve J j solves)
  obtain ⟨Solo,B,b,solo⟩ := NativePrefix.soloAtHeader
  obtain ⟨Select,E,e,select⟩ := NativePrefix.prefixSelector
  exact assembleUniform Many Solo Select (J+2) (j+2) C d E e B b many solo select
end TrialController

-- uses: bottleneckTrials trial_good solveTarget verifyAllocation
theorem oracleAlgorithm :
    ∃ (P : OracleProgram) (C d : ℕ), 0 < C ∧ OracleCore P C d ∧ SingleAgentFast P C d := by
  exact TrialController.oracleAlgorithm_of_solveTarget solveTarget


end SantaClaus.Submodular
