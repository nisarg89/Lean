import CutEvalTradeoff.Upper.IntervalProgramReplay
import Mathlib.MeasureTheory.Measure.CompleteLattice

/-! The provisional division and the redistribution in manuscript Lemma 14. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Similarity

open FairDivision.Cake MeasureTheory Set
open CutEvalTradeoff.Upper
open scoped BigOperators ENNReal

def marked {n : ℕ} (history : DetHistory n) (x : Point) : Prop :=
  x = 0 ∨ x = 1 ∨ RobertsonWebb.History.HasCut history x

def signedDeviation {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (D : Division n) (i : Agent n) : ℝ :=
  let share := (cakeProfile profile i).measure.real (D.piece i)
  match kind with
  | .cake => share - 1 / (n : ℝ)
  | .burntCake => 1 / (n : ℝ) - share

abbrev Continuation (n : ℕ) (Output : Type) := RobertsonWebb.Protocol (Agent n) Output

def continuationRun {n : ℕ} {Output : Type} (p : Continuation n Output)
    (profile : NormalizedProfile n) (policy : CutPolicy n) (entry : DetHistory n) :
    ℕ → DetHistory n ⊕ Output
  | 0 => .inl entry
  | t + 1 => RobertsonWebb.Protocol.advance p (detOracle profile policy)
      (continuationRun p profile policy entry t)

def continuationLegalPrefix {n : ℕ} {Output : Type} (p : Continuation n Output)
    (profile : NormalizedProfile n) (policy : CutPolicy n) (entry : DetHistory n) : Prop :=
  ∀ t h, continuationRun p profile policy entry t = .inl h →
    match p h with
    | .inl (.eval _ a b _) => a = 0 ∧ marked h b
    | .inl (.cut i a amount) =>
        a = 0 ∧ CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile)
    | .inr _ => True

def continuationReturns {n : ℕ} {Output : Type} (p : Continuation n Output)
    (profile : NormalizedProfile n) (policy : CutPolicy n) (entry h : DetHistory n)
    (output : Output) : Prop :=
  (∃ t, continuationRun p profile policy entry t = .inl h) ∧ p h = .inr output

def addedCuts {n : ℕ} (entry h : DetHistory n) : ℕ :=
  RobertsonWebb.History.cutCount h - RobertsonWebb.History.cutCount entry

def addedEvals {n : ℕ} (entry h : DetHistory n) : ℕ :=
  RobertsonWebb.History.evalCount h - RobertsonWebb.History.evalCount entry

theorem repair_condition_iff {K P N : ℝ} (hK : 1 ≤ K) :
    K * N ≤ P ↔ (K - 1) / (K + 1) * (P + N) ≤ P - N := by
  have sumPositive : 0 < K + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ sumPositive]
  constructor <;> intro h <;> nlinarith only [h]

def commonMeasure {n : ℕ} (good : Finset (Agent n)) (profile : NormalizedProfile n) :
    Measure Point :=
  ⨅ i : {i : Agent n // i ∈ good}, (cakeProfile profile i).measure

theorem commonMeasure_le {n : ℕ} (good : Finset (Agent n)) (profile : NormalizedProfile n)
    {i : Agent n} (hi : i ∈ good) :
    commonMeasure good profile ≤ (cakeProfile profile i).measure :=
  iInf_le (fun j : {j : Agent n // j ∈ good} => (cakeProfile profile j).measure) ⟨i, hi⟩

theorem smul_le_commonMeasure {n : ℕ} (K : ℝ) (hK : 1 ≤ K) (good : Finset (Agent n))
    (profile : NormalizedProfile n) (similar : KSimilar K good profile) {i : Agent n}
    (hi : i ∈ good) :
    ENNReal.ofReal (1 / K) • (cakeProfile profile i).measure ≤ commonMeasure good profile := by
  refine le_iInf fun j => Measure.le_iff.mpr fun s measurable => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have finite_i : (cakeProfile profile i).measure s ≠ ∞ := measure_ne_top _ _
  have finite_j : (cakeProfile profile j).measure s ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal finite_i, ← ENNReal.ofReal_toReal finite_j,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := similar i hi j j.property s measurable
  have hK' : 0 < K := by linarith
  rwa [one_div_mul_eq_div, div_le_iff₀ hK', mul_comm]

private def takeLeft (I : Interval) (x : Point) : Interval :=
  (I.1, x, I.2.2.1, false)

private def takeRight (I : Interval) (x : Point) : Interval :=
  (x, I.2.1, true, I.2.2.2)

theorem closed_value_eq_interval_mass (μ : CakeMeasure) (I : Interval) :
    μ.measure.real I.points = μ.eval I.1 I.2.1 := by
  unfold CakeMeasure.eval Measure.real
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [μ.measure.ae_ne I.1, μ.measure.ae_ne I.2.1] with x left right
  rcases I with ⟨a, b, includeLeft, includeRight⟩
  cases includeLeft <;> cases includeRight <;> simp [
    Interval.points, lt_iff_le_and_ne, left.symm, right]

private theorem take_intervals_union {I : Interval} {x : Point}
    (left : I.1 < x) (right : x < I.2.1) :
    (takeLeft I x).points ∪ (takeRight I x).points = I.points := by
  ext y
  rcases I with ⟨a, b, includeLeft, includeRight⟩
  change a < x at left
  change x < b at right
  cases includeLeft <;> cases includeRight <;>
    simp only [mem_union, takeLeft, takeRight, Interval.points, mem_ofPred_eq,
      Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> intro membership
  all_goals first
  | rcases membership with h | h
    · exact ⟨h.1, h.2.le.trans right.le⟩
    · exact ⟨(left.trans_le h.1).le, h.2⟩
  | rcases membership with h | h
    · exact ⟨h.1, h.2.trans right⟩
    · exact ⟨left.trans_le h.1, h.2⟩
  | rcases membership with h | h
    · exact ⟨h.1, (h.2.trans right).le⟩
    · exact ⟨left.trans_le h.1, h.2⟩
  | rcases membership with h | h
    · exact ⟨h.1, h.2.trans right⟩
    · exact ⟨(left.trans_le h.1).le, h.2⟩
  | rcases lt_or_ge y x with side | side
    · exact Or.inl ⟨membership.1, side⟩
    · exact Or.inr ⟨side, membership.2⟩

private theorem take_intervals_disjoint (I : Interval) (x : Point) :
    Disjoint (takeLeft I x).points (takeRight I x).points := by
  rw [Set.disjoint_left]
  intro y hLeft hRight
  exact not_le_of_gt hLeft.2 hRight.1

private theorem prefix_cut_strictly_inside (μ : CakeMeasure) {a b x : Point} (hab : a ≤ b)
    {r : ℝ} (positive : 0 < r) (enough : r < μ.eval a b)
    (cut : μ.eval 0 x = μ.eval 0 a + r) :
    a < x ∧ x < b ∧ μ.eval a x = r := by
  have zeroLe : (0 : Point) ≤ a := a.property.1
  have aLeft : a < x := by
    by_contra! bounds
    have smaller := μ.monotone_eval_right 0 bounds
    linarith
  have xRight : x < b := by
    by_contra! bounds
    have smaller := μ.monotone_eval_right 0 bounds
    have add := μ.eval_add zeroLe hab
    linarith
  have dif := μ.eval_add zeroLe aLeft.le
  exact ⟨aLeft, xRight, by linarith⟩

private def takeFromPool {n : ℕ} (i : Agent n) :
    List Interval → ℝ → IntervalProgram n (List Interval × List Interval)
  | [], _ => .done ([], [])
  | I :: rest, needed =>
    if needed ≤ 0 then .done ([], I :: rest)
    else (IntervalProgram.evalPrefix i I.1).bind fun leftValue =>
      (IntervalProgram.evalPrefix i I.2.1).bind fun rightValue =>
        let mass := rightValue - leftValue
        if mass ≤ needed then
          (takeFromPool i rest (needed - mass)).bind fun (taken, remaining) =>
            .done (I :: taken, remaining)
        else (IntervalProgram.cutPrefix i (leftValue + needed)).bind fun reply =>
          match reply with
          | none => .done ([], I :: rest)
          | some x => .done ([takeLeft I x], takeRight I x :: rest)

private def poolMass (μ : CakeMeasure) (pool : List Interval) : ℝ :=
  (pool.map fun I => μ.eval I.1 I.2.1).sum

private def multiplicity (x : Point) (pool : List Interval) : ℕ := by
  classical
  exact pool.countP fun I => decide (x ∈ I.points)

private theorem poolMass_nonneg (μ : CakeMeasure) (pool : List Interval) : 0 ≤ poolMass μ pool := by
  induction pool with
  | nil => rfl
  | cons I pool ih =>
    exact add_nonneg ENNReal.toReal_nonneg ih

private def MarkedPool {n : ℕ} (h : DetHistory n) (pool : List Interval) : Prop :=
  ∀ I ∈ pool, I.1 ≤ I.2.1 ∧ BoundaryKnown h I.1 ∧ BoundaryKnown h I.2.1

private theorem MarkedPool.preserve {n : ℕ} {profile : NormalizedProfile n}
    {h g : DetHistory n} {pool : List Interval}
    (marked : MarkedPool h pool) (trace : PrefixTrace profile h g) : MarkedPool g pool := by
  intro I mem
  obtain ⟨ordered, lo, hi⟩ := marked I mem
  exact ⟨ordered, trace.preservesKnown lo, trace.preservesKnown hi⟩

private theorem prefix_value_eq {n : ℕ} (profile : NormalizedProfile n)
    (i : Agent n) (x : Point) :
    (profile i).value 0 x = (cakeProfile profile i).eval 0 x :=
  (profile i).value_coe_eq_eval (0 : Point) x

private theorem prefix_value_diff {n : ℕ} (profile : NormalizedProfile n)
    (i : Agent n) {x y : Point} (order : x ≤ y) :
    (profile i).value 0 y - (profile i).value 0 x = (cakeProfile profile i).eval x y := by
  have zero : (0 : Point) ≤ x := x.2.1
  rw [prefix_value_eq, prefix_value_eq]
  linarith [(cakeProfile profile i).eval_add zero order]

private structure ScanOutcome {n : ℕ} (profile : NormalizedProfile n)
    (i : Agent n) (input : List Interval) (needed : ℝ) (before : DetHistory n)
    (output : (List Interval × List Interval) × DetHistory n) : Prop where
  trace : PrefixTrace profile before output.2
  takenMarked : MarkedPool output.2 output.1.1
  remainingMarked : MarkedPool output.2 output.1.2
  takenMass : poolMass (cakeProfile profile i) output.1.1 =
    min needed (poolMass (cakeProfile profile i) input)
  conservesMass : ∀ μ, poolMass μ output.1.1 + poolMass μ output.1.2 = poolMass μ input
  conservesPoints : ∀ x, multiplicity x output.1.1 + multiplicity x output.1.2 =
    multiplicity x input
  lengthBound : output.1.2.length ≤ input.length
  cutsBound : AddedCuts before output.2 ≤ 1
  evalsBound : AddedEvals before output.2 ≤ 2 * (input.length - output.1.2.length) + 2

private theorem zero_pool_scan {n : ℕ} (profile : NormalizedProfile n)
    (i : Agent n) (input : List Interval) (h : DetHistory n) (marked : MarkedPool h input) :
    ScanOutcome profile i input 0 h (([], input), h) := by
  exact ⟨PrefixTrace.nil _, by simp [MarkedPool], marked,
    (min_eq_left (poolMass_nonneg _ _)).symm,
    fun _ => zero_add _, fun _ => zero_add _, le_rfl,
    by simp [AddedCuts], by simp [AddedEvals]⟩

private theorem feasible_pool_cut {n : ℕ} (profile : NormalizedProfile n)
    (i : Agent n) {a b : Point} (ordered : a ≤ b)
    {r : ℝ} (positive : 0 < r) (less : r < (cakeProfile profile i).eval a b) :
    ∃ x, RobertsonWebb.IsCut profile i 0 ((profile i).value 0 a + r) x := by
  apply (RobertsonWebb.Query.cut_feasible_iff profile i _ _).2
  have base : 0 ≤ (profile i).value 0 a := (profile i).value_nonneg _ _
  have zeroLe : (0 : Point) ≤ a := a.2.1
  refine ⟨by linarith, ?_⟩
  change (profile i).value 0 a + r ≤ (profile i).value 0 (1 : Point)
  have diff := prefix_value_diff profile i ordered
  have terminal : (profile i).value 0 b ≤ (profile i).value 0 (1 : Point) :=
    (profile i).value_mono (by rfl) (show (b : ℝ) ≤ (1 : Point) from b.2.2)
  linarith

private theorem scanInterval_counts {I : Interval} {split : Point}
    (left : I.1 < split) (right : split < I.2.1) (x : Point) :
    multiplicity x [takeLeft I split] + multiplicity x [takeRight I split] =
      multiplicity x [I] := by
  classical
  have membership : x ∈ (takeLeft I split).points ∨ x ∈ (takeRight I split).points ↔
      x ∈ I.points := by
    rw [← mem_union, take_intervals_union left right]
  by_cases l : x ∈ (takeLeft I split).points
  · have r : x ∉ (takeRight I split).points := fun hr =>
      Set.disjoint_left.mp (take_intervals_disjoint I split) l hr
    have old := membership.mp (Or.inl l)
    simp [multiplicity, l, r, old]
  · by_cases r : x ∈ (takeRight I split).points
    · have old := membership.mp (Or.inr r)
      simp [multiplicity, l, r, old]
    · have old : x ∉ I.points := fun ho => (membership.mpr ho).elim l r
      simp [multiplicity, l, r, old]

private theorem takeFromPool_correct {n : ℕ} (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (valid : oracle.Valid profile)
    (i : Agent n) (input : List Interval) (needed : ℝ) (nonneg : 0 ≤ needed)
    (h : DetHistory n) (marked : MarkedPool h input) :
    ScanOutcome profile i input needed h ((takeFromPool i input needed).run oracle h) := by
  classical
  induction input generalizing needed h with
  | nil =>
    simp only [takeFromPool, IntervalProgram.run]
    exact ⟨PrefixTrace.nil _, by simp [MarkedPool], by simp [MarkedPool],
      (min_eq_right nonneg).symm, by simp [poolMass], by simp [multiplicity], le_rfl,
      by simp [AddedCuts], by simp [AddedEvals]⟩
  | cons I rest ih =>
    by_cases zero : needed ≤ 0
    · have eq : needed = 0 := le_antisymm zero nonneg
      subst needed
      simpa only [takeFromPool, ite_eq_left (le_refl (0 : ℝ)), IntervalProgram.run] using
        zero_pool_scan profile i (I :: rest) h marked
    have positive : 0 < needed := lt_of_not_ge zero
    obtain ⟨order, knownL, knownR⟩ := marked I (List.mem_cons_self ..)
    let leftRead := (IntervalProgram.evalPrefix i I.1).run oracle h
    obtain ⟨leftTrace, leftEq, leftCuts, leftEvals⟩ :=
      IntervalProgram.evalPrefix_spec profile oracle valid h i I.1 knownL
    let rightRead := (IntervalProgram.evalPrefix i I.2.1).run oracle leftRead.2
    obtain ⟨rightTrace, rightEq, rightCuts, rightEvals⟩ :=
      IntervalProgram.evalPrefix_spec profile oracle valid leftRead.2 i I.2.1
        (leftTrace.preservesKnown knownR)
    have scanned : PrefixTrace profile h rightRead.2 := leftTrace.trans rightTrace
    have costC : AddedCuts h rightRead.2 = 0 := by
      rw [PrefixTrace.addedCuts_trans leftTrace rightTrace, leftCuts, rightCuts]
    have costE : AddedEvals h rightRead.2 = 2 := by
      rw [PrefixTrace.addedEvals_trans leftTrace rightTrace, leftEvals, rightEvals]
    have newMarked := marked.preserve scanned
    let mass := (cakeProfile profile i).eval I.1 I.2.1
    have massEq : rightRead.1 - leftRead.1 = mass := by
      rw [leftEq, rightEq]
      exact prefix_value_diff profile i order
    simp only [takeFromPool, ite_eq_right zero, IntervalProgram.run_bind]
    change ScanOutcome profile i (I :: rest) needed h
      (IntervalProgram.run oracle (if rightRead.1 - leftRead.1 ≤ needed then _ else _) rightRead.2)
    rw [massEq]
    by_cases all : mass ≤ needed
    · rw [ite_eq_left all, IntervalProgram.run_bind]
      let tail := (takeFromPool i rest (needed - mass)).run oracle rightRead.2
      have tailOK : ScanOutcome profile i rest (needed - mass) rightRead.2 tail :=
        ih _ (sub_nonneg.mpr all) _ (fun cell mem => newMarked cell (List.mem_cons_of_mem _ mem))
      have total := scanned.trans tailOK.trace
      change ScanOutcome profile i (I :: rest) needed h
        ((I :: tail.1.1, tail.1.2), tail.2)
      refine ⟨total, ?_, tailOK.remainingMarked, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro cell member
        rcases List.mem_cons.mp member with same | member
        · subst cell
          exact marked.preserve total I (List.mem_cons_self ..)
        · exact tailOK.takenMarked _ member
      · change mass + poolMass (cakeProfile profile i) tail.1.1 =
          min needed (mass + poolMass (cakeProfile profile i) rest)
        rw [tailOK.takenMass]
        rcases le_total (needed - mass) (poolMass (cakeProfile profile i) rest) with high | low
        · rw [min_eq_left high, min_eq_left (by linarith)]
          ring
        · rw [min_eq_right low, min_eq_right (by linarith)]
      · intro μ
        change μ.eval I.1 I.2.1 + poolMass μ tail.1.1 + poolMass μ tail.1.2 =
          μ.eval I.1 I.2.1 + poolMass μ rest
        rw [add_assoc, tailOK.conservesMass]
      · intro x
        have eq := tailOK.conservesPoints x
        simp only [multiplicity, List.countP_cons] at eq ⊢
        omega
      · exact tailOK.lengthBound.trans (Nat.le_succ _)
      · rw [PrefixTrace.addedCuts_trans scanned tailOK.trace, costC, zero_add]
        exact tailOK.cutsBound
      · rw [PrefixTrace.addedEvals_trans scanned tailOK.trace, costE]
        have := tailOK.evalsBound
        have := tailOK.lengthBound
        simp only [List.length_cons]
        omega
    · rw [ite_eq_right all, IntervalProgram.run_bind]
      let final := (IntervalProgram.cutPrefix i (leftRead.1 + needed)).run oracle rightRead.2
      have feasible : ∃ x, RobertsonWebb.IsCut profile i 0 (leftRead.1 + needed) x := by
        rw [leftEq]
        exact feasible_pool_cut profile i order positive (lt_of_not_ge all)
      obtain ⟨cutTrace, cutCost, cutEvals, x, returns, atMark, isCut⟩ :=
        IntervalProgram.cutPrefix_spec profile oracle valid rightRead.2 i (leftRead.1 + needed) feasible
      change ScanOutcome profile i (I :: rest) needed h
        (IntervalProgram.run oracle (match final.1 with
          | none => .done ([], I :: rest)
          | some x => .done ([takeLeft I x], takeRight I x :: rest)) final.2)
      rw [returns]
      change ScanOutcome profile i (I :: rest) needed h
        (([takeLeft I x], takeRight I x :: rest), final.2)
      have total := scanned.trans cutTrace
      have exactly : (cakeProfile profile i).eval 0 x =
          (cakeProfile profile i).eval 0 I.1 + needed := by
        rw [← prefix_value_eq, ← prefix_value_eq, ← leftEq]
        exact isCut.2
      obtain ⟨strictL, strictR, exactTake⟩ := prefix_cut_strictly_inside (cakeProfile profile i)
        order positive (lt_of_not_ge all) exactly
      refine ⟨total, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_⟩
      · intro cell mem
        have eq := List.mem_singleton.mp mem
        subst cell
        exact ⟨strictL.le, total.preservesKnown knownL, atMark⟩
      · intro cell mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨strictR.le, atMark, total.preservesKnown knownR⟩
        · exact marked.preserve total _ (List.mem_cons_of_mem _ mem)
      · change (cakeProfile profile i).eval I.1 x + 0 =
          min needed (mass + poolMass (cakeProfile profile i) rest)
        rw [exactTake, add_zero, min_eq_left (by
          have := poolMass_nonneg (cakeProfile profile i) rest
          linarith [lt_of_not_ge all])]
      · intro μ
        change (μ.eval I.1 x + 0) + (μ.eval x I.2.1 + poolMass μ rest) =
          μ.eval I.1 I.2.1 + poolMass μ rest
        linarith [μ.eval_add strictL.le strictR.le]
      · intro y
        have same := scanInterval_counts strictL strictR y
        simp only [multiplicity, List.countP_cons, List.countP_nil] at same ⊢
        omega
      · rw [PrefixTrace.addedCuts_trans scanned cutTrace, costC, cutCost]
      · rw [PrefixTrace.addedEvals_trans scanned cutTrace, costE, cutEvals]
        omega

private def commonCakeMeasure {n : ℕ} (good : Finset (Agent n))
    (profile : NormalizedProfile n) (nonempty : good.Nonempty) : CakeMeasure := by
  let μ := commonMeasure good profile
  have smaller := commonMeasure_le good profile nonempty.choose_spec
  have less (s : Set Point) : μ s ≤ (cakeProfile profile nonempty.choose).measure s :=
    Measure.le_iff'.mp smaller s
  exact ⟨μ,
    ⟨(less univ).trans_lt (measure_lt_top _ _)⟩,
    ⟨fun x => le_antisymm ((less {x}).trans_eq (measure_singleton x)) bot_le⟩⟩

private theorem similar_pool_bounds {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {good : Finset (Agent n)} {profile : NormalizedProfile n}
    (similar : KSimilar K good profile) (nonempty : good.Nonempty)
    {i : Agent n} (member : i ∈ good) (pool : List Interval) :
    poolMass (commonCakeMeasure good profile nonempty) pool ≤ poolMass (cakeProfile profile i) pool ∧
    poolMass (cakeProfile profile i) pool ≤ K * poolMass (commonCakeMeasure good profile nonempty) pool := by
  let common := commonCakeMeasure good profile nonempty
  let μ := cakeProfile profile i
  have low : common.measure ≤ μ.measure := commonMeasure_le good profile member
  have high : ENNReal.ofReal (1 / K) • μ.measure ≤ common.measure :=
    smul_le_commonMeasure K hK good profile similar member
  have hK₀ : 0 < K := by linarith
  have span (a b : Point) : common.eval a b ≤ μ.eval a b ∧ μ.eval a b ≤ K * common.eval a b := by
    refine ⟨ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.mp low _), ?_⟩
    have compare : (ENNReal.ofReal (1 / K) • μ.measure) (Icc a b : Set Point) ≤
        common.measure (Icc a b) := Measure.le_iff'.mp high _
    have real := ENNReal.toReal_mono (measure_ne_top common.measure _) compare
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (show 0 ≤ 1 / K by positivity)] at real
    have divided : μ.eval a b / K ≤ common.eval a b := by
      simpa only [one_div_mul_eq_div, CakeMeasure.eval, Measure.real] using real
    rw [mul_comm]
    exact (div_le_iff₀ hK₀).mp divided
  induction pool with
  | nil =>
    simp [poolMass]
  | cons I rest ih =>
    obtain ⟨lower, upper⟩ := span I.1 I.2.1
    obtain ⟨lowRest, highRest⟩ := ih
    refine ⟨add_le_add lower lowRest, ?_⟩
    change μ.eval I.1 I.2.1 + poolMass μ rest ≤ K * (common.eval I.1 I.2.1 + poolMass common rest)
    rw [mul_add]
    exact add_le_add upper highRest

private abbrev Entries (n : ℕ) := List (Agent n × Interval)

private abbrev entriesDivision {n : ℕ} (entries : Entries n) : Division n :=
  ⟨entries.length, entries.get⟩

private def ownIntervals {n : ℕ} (entries : Entries n) (i : Agent n) : List Interval :=
  (entries.filter fun entry => entry.1 == i).map Prod.snd

private def otherEntries {n : ℕ} (entries : Entries n) (i : Agent n) : Entries n :=
  entries.filter fun entry => !(entry.1 == i)

private def allIntervals {n : ℕ} (entries : Entries n) : List Interval :=
  entries.map Prod.snd

private def poolPoints : List Interval → Set Point
  | [] => ∅
  | I :: rest => I.points ∪ poolPoints rest

private theorem mem_poolPoints (x : Point) (pool : List Interval) :
    x ∈ poolPoints pool ↔ ∃ I ∈ pool, x ∈ I.points := by
  induction pool with
  | nil => simp [poolPoints]
  | cons I rest ih => simp [poolPoints, ih, List.mem_cons, exists_or, or_and_right]

private theorem interval_points_measurable (I : Interval) : MeasurableSet I.points := by
  rcases I with ⟨a, b, l, r⟩
  cases l <;> cases r
  · exact measurableSet_Ioo
  · exact measurableSet_Ioc
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private theorem poolPoints_measurable (pool : List Interval) : MeasurableSet (poolPoints pool) := by
  induction pool with
  | nil => exact MeasurableSet.empty
  | cons I rest ih => exact (interval_points_measurable I).union ih

private theorem poolMembership (x : Point) (pool : List Interval) :
    1 ≤ multiplicity x pool ↔ x ∈ poolPoints pool := by
  classical
  rw [mem_poolPoints, multiplicity, List.one_le_countP_iff]
  simp

private theorem measure_of_disjoint_pool (μ : CakeMeasure) (pool : List Interval)
    (unique : ∀ x, multiplicity x pool ≤ 1) :
    μ.measure.real (poolPoints pool) = poolMass μ pool := by
  classical
  induction pool with
  | nil => simp [poolPoints, poolMass]
  | cons I rest ih =>
    have reduced (x : Point) : multiplicity x rest ≤ 1 := by
      have h := unique x
      simp only [multiplicity, List.countP_cons] at h ⊢
      omega
    have disj : Disjoint I.points (poolPoints rest) := by
      rw [Set.disjoint_left]
      intro x hI hrest
      have one := (poolMembership x rest).2 hrest
      have bound := unique x
      simp only [multiplicity, List.countP_cons, decide_eq_true_eq, hI, ite_true] at one bound
      omega
    change μ.measure.real (I.points ∪ poolPoints rest) = μ.eval I.1 I.2.1 + poolMass μ rest
    rw [measureReal_union disj (poolPoints_measurable rest), closed_value_eq_interval_mass, ih reduced]

private theorem countP_ofFn_eq_card {m : ℕ} {α : Type} (f : Fin m → α) (p : α → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter fun j : Fin m => p (f j)).card := by
  rw [Finset.card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]
    omega

private theorem countP_eq_one_iff_unique_index {α : Type} (entries : List α) (p : α → Bool) :
    entries.countP p = 1 ↔ ∃! j : Fin entries.length, p (entries.get j) := by
  classical
  let s : Finset (Fin entries.length) := Finset.univ.filter fun j => p (entries.get j)
  have count : entries.countP p = s.card := by
    simpa [s] using countP_ofFn_eq_card entries.get p
  rw [count, Finset.card_eq_one]
  constructor
  · rintro ⟨a, singleton⟩
    have ha : a ∈ s := by rw [singleton]; simp
    refine ⟨a, (Finset.mem_filter.mp ha).2, ?_⟩
    intro b hb
    have hm : b ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    rwa [singleton, Finset.mem_singleton] at hm
  · rintro ⟨a, witness, unique⟩
    refine ⟨a, ?_⟩
    ext b
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨unique b, fun eq => eq ▸ witness⟩

private theorem complete_iff_multiplicity {n : ℕ} (entries : Entries n) :
    (entriesDivision entries).Complete ↔ ∀ x, multiplicity x (allIntervals entries) = 1 := by
  classical
  unfold Division.Complete
  constructor
  · intro complete x
    simp only [multiplicity, allIntervals, List.countP_map, Function.comp_def]
    apply (countP_eq_one_iff_unique_index entries (fun e => decide (x ∈ e.2.points))).2
    simpa only [decide_eq_true_eq, entriesDivision] using complete x
  · intro complete x
    have count := complete x
    simp only [multiplicity, allIntervals, List.countP_map, Function.comp_def] at count
    simpa only [decide_eq_true_eq, entriesDivision] using
      (countP_eq_one_iff_unique_index entries (fun e => decide (x ∈ e.2.points))).1 count

private theorem entries_recover {n : ℕ} (D : Division n) :
    entriesDivision (List.ofFn D.2) = D := by
  exact List.equivSigmaTuple.right_inv D

private theorem entry_piece_eq {n : ℕ} (entries : Entries n) (i : Agent n) :
    (entriesDivision entries).piece i = poolPoints (ownIntervals entries i) := by
  ext x
  rw [mem_poolPoints]
  rw [Division.piece, mem_iUnion]
  change (∃ j : Fin entries.length,
    x ∈ if (entries.get j).1 = i then (entries.get j).2.points else ∅) ↔ _
  constructor
  · rintro ⟨j, h⟩
    by_cases owns : (entries.get j).1 = i
    · rw [ite_eq_left owns] at h
      refine ⟨(entries.get j).2, ?_, h⟩
      exact List.mem_map.mpr ⟨entries.get j,
        List.mem_filter.mpr ⟨List.get_mem .., beq_iff_eq.mpr owns⟩, rfl⟩
    · rw [ite_eq_right owns] at h
      exact (notMem_empty x h).elim
  · rintro ⟨I, mem, touched⟩
    rcases List.mem_map.mp mem with ⟨e, he, rfl⟩
    obtain ⟨listed, owner⟩ := List.mem_filter.mp he
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp listed
    refine ⟨j, ?_⟩
    rw [ite_eq_left (beq_iff_eq.mp owner)]
    exact touched

private theorem ownIntervals_update {n : ℕ} (entries : Entries n) (i j : Agent n)
    (new : List Interval) :
    ownIntervals ((new.map fun I => (i, I)) ++ otherEntries entries i) j =
      if j = i then new else ownIntervals entries j := by
  unfold ownIntervals otherEntries
  by_cases equal : j = i
  · subst j
    simp [List.filter_filter, List.filter_map, List.map_map, Function.comp_def]
  · have different : i ≠ j := Ne.symm equal
    simp only [List.filter_append, List.filter_map, Function.comp_def,
      beq_eq_false_iff_ne.mpr different, List.filter_false, List.map_nil,
      List.nil_append, ite_eq_right equal, List.filter_filter]
    congr 1
    apply congrArg (List.filter · entries)
    funext e
    by_cases owned : e.1 = j
    · simp [owned, equal]
    · simp [beq_eq_false_iff_ne.mpr owned]

private abbrev RepairState (n : ℕ) := Entries n × List Interval

private def donorStep {n : ℕ} (i : Agent n) (share : ℝ) (state : RepairState n) :
    IntervalProgram n (RepairState n) :=
  (takeFromPool i (ownIntervals state.1 i) share).bind fun (kept, donated) =>
    .done ((kept.map fun I => (i, I)) ++ otherEntries state.1 i, donated ++ state.2)

private def recipientStep {n : ℕ} (i : Agent n) (needed : ℝ) (last : Bool)
    (state : RepairState n) : IntervalProgram n (RepairState n) :=
  if last then
    .done ((state.2.map fun I => (i, I)) ++ state.1, [])
  else (takeFromPool i state.2 needed).bind fun (taken, remaining) =>
    .done ((taken.map fun I => (i, I)) ++ state.1, remaining)

private def donateAll {n : ℕ} (share : ℝ) :
    List (Agent n) → RepairState n → IntervalProgram n (RepairState n)
  | [], state => .done state
  | i :: rest, state => (donorStep i share state).bind (donateAll share rest)

private def redistribute {n : ℕ} (amount : Agent n → ℝ) :
    List (Agent n) → RepairState n → IntervalProgram n (RepairState n)
  | [], state => .done state
  | i :: rest, state =>
    (recipientStep i (amount i) rest.isEmpty state).bind (redistribute amount rest)

private theorem poolMass_append (μ : CakeMeasure) (p q : List Interval) :
    poolMass μ (p ++ q) = poolMass μ p + poolMass μ q := by
  simp [poolMass]

private theorem multiplicity_append (x : Point) (p q : List Interval) :
    multiplicity x (p ++ q) = multiplicity x p + multiplicity x q := by
  simp [multiplicity]

private theorem partition_multiplicity {n : ℕ} (x : Point) (entries : Entries n) (i : Agent n) :
    multiplicity x (allIntervals entries) = multiplicity x (ownIntervals entries i) +
      multiplicity x (allIntervals (otherEntries entries i)) := by
  classical
  simpa only [multiplicity, allIntervals, ownIntervals, otherEntries, List.countP_map,
    Function.comp_def] using
      (List.countP_eq_countP_filter_add entries
        (fun e => decide (x ∈ e.2.points)) (fun e => e.1 == i))

private theorem allIntervals_tagged {n : ℕ} (i : Agent n) (pool : List Interval) :
    allIntervals (pool.map fun I => (i, I)) = pool := by
  unfold allIntervals
  simp [List.map_map, Function.comp_def]

private theorem allIntervals_append {n : ℕ} (entries rest : Entries n) :
    allIntervals (entries ++ rest) = allIntervals entries ++ allIntervals rest := by
  simp [allIntervals]

private theorem pool_append_marked {n : ℕ} (h : DetHistory n) (p q : List Interval) :
    MarkedPool h (p ++ q) ↔ MarkedPool h p ∧ MarkedPool h q := by
  unfold MarkedPool
  constructor
  · intro both
    exact ⟨fun _ mem => both _ (List.mem_append_left _ mem),
      fun _ mem => both _ (List.mem_append_right _ mem)⟩
  · intro ⟨one, two⟩ I mem
    obtain l | r := List.mem_append.mp mem
    · exact one _ l
    · exact two _ r

private def MarkedState {n : ℕ} (h : DetHistory n) (good : Finset (Agent n))
    (state : RepairState n) : Prop :=
  MarkedPool h state.2 ∧ ∀ i ∈ good, MarkedPool h (ownIntervals state.1 i)

private def stateMass {n : ℕ} (μ : CakeMeasure) (state : RepairState n) (i : Agent n) : ℝ :=
  poolMass μ (ownIntervals state.1 i)

private def pointsConserved {n : ℕ} (before after : RepairState n) : Prop :=
  ∀ x, multiplicity x (allIntervals before.1) + multiplicity x before.2 =
    multiplicity x (allIntervals after.1) + multiplicity x after.2

private theorem pointsConserved.trans {n : ℕ} {s t u : RepairState n}
    (a : pointsConserved s t) (b : pointsConserved t u) : pointsConserved s u :=
  fun x => (a x).trans (b x)

private structure DonationOutcome {n : ℕ} (profile : NormalizedProfile n)
    (good : Finset (Agent n)) (i : Agent n) (share : ℝ) (before : RepairState n)
    (h : DetHistory n) (output : RepairState n × DetHistory n) : Prop where
  trace : PrefixTrace profile h output.2
  marked : MarkedState output.2 good output.1
  conserved : pointsConserved before output.1
  others : ∀ j ≠ i, ownIntervals output.1.1 j = ownIntervals before.1 j
  retained : stateMass (cakeProfile profile i) output.1 i =
    min share (stateMass (cakeProfile profile i) before i)
  donated : ∃ cells : List Interval, output.1.2 = cells ++ before.2 ∧
    ∀ μ, stateMass μ output.1 i + poolMass μ cells = stateMass μ before i
  poolLength : output.1.2.length ≤ before.2.length + (ownIntervals before.1 i).length
  cutsBound : AddedCuts h output.2 ≤ 1
  evalsBound : AddedEvals h output.2 ≤ 2 * (ownIntervals before.1 i).length + 2

private theorem donorStep_correct {n : ℕ} (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (valid : oracle.Valid profile)
    (good : Finset (Agent n)) (i : Agent n) (inGood : i ∈ good) (share : ℝ)
    (nonneg : 0 ≤ share) (before : RepairState n) (h : DetHistory n)
    (hMarked : MarkedState h good before) :
    DonationOutcome profile good i share before h ((donorStep i share before).run oracle h) := by
  let scan := (takeFromPool i (ownIntervals before.1 i) share).run oracle h
  have result : ScanOutcome profile i (ownIntervals before.1 i) share h scan :=
    takeFromPool_correct profile oracle valid i _ _ nonneg h (hMarked.2 i inGood)
  unfold donorStep
  rw [IntervalProgram.run_bind]
  let new := ((scan.1.1.map fun I => (i, I)) ++ otherEntries before.1 i, scan.1.2 ++ before.2)
  change DonationOutcome profile good i share before h (new, scan.2)
  have kept : ownIntervals new.1 i = scan.1.1 := by
    simp [new, ownIntervals_update]
  have others (j : Agent n) (different : j ≠ i) :
      ownIntervals new.1 j = ownIntervals before.1 j := by
    simp [new, ownIntervals_update, different]
  refine ⟨result.trace, ?_, ?_, others, ?_, ?_, ?_, result.cutsBound, ?_⟩
  · refine ⟨(pool_append_marked _ _ _).2
      ⟨result.remainingMarked, hMarked.1.preserve result.trace⟩, ?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j
      rw [kept]
      exact result.takenMarked
    · rw [others j eq]
      exact (hMarked.2 j hj).preserve result.trace
  · intro x
    change multiplicity x (allIntervals before.1) + multiplicity x before.2 =
      multiplicity x (allIntervals ((scan.1.1.map fun I => (i, I)) ++ otherEntries before.1 i)) +
        multiplicity x (scan.1.2 ++ before.2)
    rw [partition_multiplicity x before.1 i, allIntervals_append, allIntervals_tagged,
      multiplicity_append, multiplicity_append]
    have conserve := result.conservesPoints x
    omega
  · unfold stateMass
    rw [kept, result.takenMass]
  · refine ⟨scan.1.2, rfl, ?_⟩
    intro μ
    unfold stateMass
    rw [kept]
    exact result.conservesMass μ
  · change (scan.1.2 ++ before.2).length ≤ before.2.length + (ownIntervals before.1 i).length
    rw [List.length_append]
    have := result.lengthBound
    omega
  · exact result.evalsBound.trans (by omega)

private theorem ownIntervals_tagged_append {n : ℕ} (entries : Entries n) (added : List Interval)
    (i j : Agent n) :
    ownIntervals ((added.map fun I => (i, I)) ++ entries) j =
      (if j = i then added else []) ++ ownIntervals entries j := by
  unfold ownIntervals
  rw [List.filter_append, List.map_append]
  by_cases equal : j = i
  · subst j
    simp [List.filter_map, List.map_map, Function.comp_def]
  · have different : i ≠ j := Ne.symm equal
    simp [List.filter_map, Function.comp_def, equal,
      beq_eq_false_iff_ne.mpr different]

private structure RecipientOutcome {n : ℕ} (profile : NormalizedProfile n)
    (good : Finset (Agent n)) (i : Agent n) (needed : ℝ) (last : Bool) (before : RepairState n)
    (h : DetHistory n) (output : RepairState n × DetHistory n) : Prop where
  trace : PrefixTrace profile h output.2
  marked : MarkedState output.2 good output.1
  conserved : pointsConserved before output.1
  others : ∀ j ≠ i, ownIntervals output.1.1 j = ownIntervals before.1 j
  award : ∃ taken : List Interval,
    (∀ μ, poolMass μ taken + poolMass μ output.1.2 = poolMass μ before.2) ∧
    ownIntervals output.1.1 i = taken ++ ownIntervals before.1 i ∧
    (last = true → taken = before.2 ∧ output.1.2 = []) ∧
    (last = false → poolMass (cakeProfile profile i) taken =
      min needed (poolMass (cakeProfile profile i) before.2))
  poolLength : output.1.2.length ≤ before.2.length
  cutsBound : AddedCuts h output.2 ≤ 1
  evalsBound : AddedEvals h output.2 ≤ 2 * (before.2.length - output.1.2.length) + 2

private theorem recipientStep_correct {n : ℕ} (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (valid : oracle.Valid profile)
    (good : Finset (Agent n)) (i : Agent n) (needed : ℝ) (nonneg : 0 ≤ needed)
    (last : Bool) (before : RepairState n) (h : DetHistory n)
    (hMarked : MarkedState h good before) :
    RecipientOutcome profile good i needed last before h
      ((recipientStep i needed last before).run oracle h) := by
  have common (taken remaining : List Interval) (actual : DetHistory n)
      (trace : PrefixTrace profile h actual)
      (removedMarked : MarkedPool actual taken) (remMarked : MarkedPool actual remaining)
      (poolConserve : ∀ μ, poolMass μ taken + poolMass μ remaining = poolMass μ before.2)
      (pointConserve : ∀ x, multiplicity x taken + multiplicity x remaining = multiplicity x before.2)
      (allIfLast : last = true → taken = before.2 ∧ remaining = [])
      (usual : last = false → poolMass (cakeProfile profile i) taken =
        min needed (poolMass (cakeProfile profile i) before.2))
      (len : remaining.length ≤ before.2.length)
      (cutBudget : AddedCuts h actual ≤ 1)
      (evalBudget : AddedEvals h actual ≤ 2 * (before.2.length - remaining.length) + 2) :
      RecipientOutcome profile good i needed last before h
        (((taken.map fun I => (i, I)) ++ before.1, remaining), actual) := by
    refine ⟨trace, ?_, ?_, ?_, ⟨taken, poolConserve, ?_, allIfLast, usual⟩, len,
      cutBudget, evalBudget⟩
    · refine ⟨remMarked, ?_⟩
      intro j hj
      simp only [ownIntervals_tagged_append]
      apply (pool_append_marked _ _ _).2
      refine ⟨?_, (hMarked.2 j hj).preserve trace⟩
      by_cases eq : j = i
      · simpa only [ite_eq_left eq] using removedMarked
      · simp [ite_eq_right eq, MarkedPool]
    · intro x
      change multiplicity x (allIntervals before.1) + multiplicity x before.2 =
        multiplicity x (allIntervals ((taken.map fun I => (i, I)) ++ before.1)) +
          multiplicity x remaining
      rw [allIntervals_append, allIntervals_tagged, multiplicity_append, ← pointConserve x]
      omega
    · intro j ne
      change ownIntervals ((taken.map fun I => (i, I)) ++ before.1) j = _
      simp [ownIntervals_tagged_append, ne]
    · change ownIntervals ((taken.map fun I => (i, I)) ++ before.1) i = _
      simp [ownIntervals_tagged_append]
  cases last with
  | false =>
    let scan := (takeFromPool i before.2 needed).run oracle h
    have result : ScanOutcome profile i before.2 needed h scan :=
      takeFromPool_correct profile oracle valid i _ _ nonneg h hMarked.1
    simp only [recipientStep, Bool.false_eq_true, ite_false, IntervalProgram.run_bind]
    exact common scan.1.1 scan.1.2 scan.2 result.trace result.takenMarked result.remainingMarked
      result.conservesMass result.conservesPoints (by simp) (fun _ => result.takenMass)
      result.lengthBound result.cutsBound result.evalsBound
  | true =>
    simp only [recipientStep, ite_true, IntervalProgram.run]
    exact common before.2 [] h (PrefixTrace.nil _) hMarked.1 (by simp [MarkedPool])
      (by simp [poolMass]) (by simp [multiplicity]) (by simp) (by simp) (by simp)
      (by simp [AddedCuts]) (by simp [AddedEvals])

private def rosterCellCount {n : ℕ} (roster : List (Agent n)) (state : RepairState n) : ℕ :=
  (roster.map fun i => (ownIntervals state.1 i).length).sum

private def donationValue {n : ℕ} (profile : NormalizedProfile n)
    (roster : List (Agent n)) (state : RepairState n) (share : ℝ) : ℝ :=
  (roster.map fun i => stateMass (cakeProfile profile i) state i - share).sum

private structure DonorPass {n : ℕ} (profile : NormalizedProfile n)
    (good : Finset (Agent n)) (common : CakeMeasure) (K share : ℝ)
    (roster : List (Agent n)) (before : RepairState n) (h : DetHistory n)
    (output : RepairState n × DetHistory n) : Prop where
  trace : PrefixTrace profile h output.2
  marked : MarkedState output.2 good output.1
  conserved : pointsConserved before output.1
  others : ∀ i ∉ roster, ownIntervals output.1.1 i = ownIntervals before.1 i
  retained : ∀ i ∈ roster, stateMass (cakeProfile profile i) output.1 i = share
  pooledLower : donationValue profile roster before share / K ≤
    poolMass common output.1.2 - poolMass common before.2
  pooledUpper : poolMass common output.1.2 - poolMass common before.2 ≤
    donationValue profile roster before share
  poolLength : output.1.2.length ≤ before.2.length + rosterCellCount roster before
  cutsBound : AddedCuts h output.2 ≤ roster.length
  evalsBound : AddedEvals h output.2 ≤ 2 * rosterCellCount roster before + 2 * roster.length

private theorem donateAll_correct {n : ℕ} (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (valid : oracle.Valid profile)
    (good : Finset (Agent n)) (K : ℝ) (hK : 1 ≤ K)
    (similar : KSimilar K good profile) (nonempty : good.Nonempty)
    (share : ℝ) (nonneg : 0 ≤ share) (roster : List (Agent n)) (nodup : roster.Nodup)
    (inGood : ∀ i ∈ roster, i ∈ good) (before : RepairState n) (h : DetHistory n)
    (hMarked : MarkedState h good before)
    (enough : ∀ i ∈ roster, share ≤ stateMass (cakeProfile profile i) before i) :
    DonorPass profile good (commonCakeMeasure good profile nonempty) K share roster before h
      ((donateAll share roster before).run oracle h) := by
  let common := commonCakeMeasure good profile nonempty
  induction roster generalizing before h with
  | nil =>
    simp only [donateAll, IntervalProgram.run]
    exact ⟨PrefixTrace.nil _, hMarked, fun _ => rfl, fun _ _ => rfl, by simp,
      by simp [donationValue], by simp [donationValue], by simp [rosterCellCount],
      by simp [AddedCuts], by simp [AddedEvals, rosterCellCount]⟩
  | cons i rest ih =>
    obtain ⟨fresh, restNodup⟩ := List.nodup_cons.mp nodup
    let first := (donorStep i share before).run oracle h
    have headGood := inGood i (List.mem_cons_self ..)
    have head : DonationOutcome profile good i share before h first :=
      donorStep_correct profile oracle valid good i headGood share nonneg before h hMarked
    have unchanged (j : Agent n) (member : j ∈ rest) :
        ownIntervals first.1.1 j = ownIntervals before.1 j :=
      head.others j (fun eq => fresh (eq ▸ member))
    have restEnough (j : Agent n) (member : j ∈ rest) :
        share ≤ stateMass (cakeProfile profile j) first.1 j := by
      unfold stateMass
      rw [unchanged j member]
      exact enough j (List.mem_cons_of_mem _ member)
    let final := (donateAll share rest first.1).run oracle first.2
    have tail : DonorPass profile good common K share rest first.1 first.2 final :=
      ih restNodup (fun j hj => inGood j (List.mem_cons_of_mem _ hj))
        first.1 first.2 head.marked restEnough
    have cellEq : rosterCellCount rest first.1 = rosterCellCount rest before := by
      unfold rosterCellCount
      congr 1
      exact List.map_congr_left (fun j hm => congrArg List.length (unchanged j hm))
    have valueEq : donationValue profile rest first.1 share =
        donationValue profile rest before share := by
      unfold donationValue
      congr 1
      apply List.map_congr_left
      intro j member
      dsimp only [stateMass]
      rw [unchanged j member]
    have headKept : stateMass (cakeProfile profile i) first.1 i = share :=
      head.retained.trans (min_eq_left (enough i (List.mem_cons_self ..)))
    have headValue :
        (stateMass (cakeProfile profile i) before i - share) / K ≤
          poolMass common first.1.2 - poolMass common before.2 ∧
        poolMass common first.1.2 - poolMass common before.2 ≤
          stateMass (cakeProfile profile i) before i - share := by
      obtain ⟨cells, pooled, conserve⟩ := head.donated
      have comparison := similar_pool_bounds hK similar nonempty headGood cells
      have exactMass := conserve (cakeProfile profile i)
      rw [headKept] at exactMass
      have exactPortion : stateMass (cakeProfile profile i) before i - share =
          poolMass (cakeProfile profile i) cells := by linarith
      have Kpos : 0 < K := by linarith
      rw [pooled, poolMass_append, add_sub_cancel_right, exactPortion]
      refine ⟨(div_le_iff₀ Kpos).2 ?_, comparison.1⟩
      simpa only [mul_comm] using comparison.2
    simp only [donateAll, IntervalProgram.run_bind]
    change DonorPass profile good common K share (i :: rest) before h final
    refine ⟨head.trace.trans tail.trace, tail.marked, head.conserved.trans tail.conserved,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j outside
      rw [tail.others j (fun mem => outside (List.mem_cons_of_mem _ mem))]
      exact head.others j (fun eq => outside (List.mem_cons.mpr (Or.inl eq)))
    · intro j member
      rcases List.mem_cons.mp member with eq | inTail
      · subst j
        unfold stateMass at headKept ⊢
        rw [tail.others i fresh]
        exact headKept
      · exact tail.retained j inTail
    · unfold donationValue
      rw [List.map_cons, List.sum_cons, add_div]
      have lower := tail.pooledLower
      rw [valueEq] at lower
      unfold donationValue at lower
      linarith [headValue.1]
    · unfold donationValue
      rw [List.map_cons, List.sum_cons]
      have upper := tail.pooledUpper
      rw [valueEq] at upper
      unfold donationValue at upper
      linarith [headValue.2]
    · unfold rosterCellCount at cellEq ⊢
      rw [List.map_cons, List.sum_cons]
      have lengths := tail.poolLength
      change final.1.2.length ≤ first.1.2.length +
        (rest.map fun j => (ownIntervals first.1.1 j).length).sum at lengths
      rw [cellEq] at lengths
      have := head.poolLength
      omega
    · rw [PrefixTrace.addedCuts_trans head.trace tail.trace, List.length_cons]
      have := head.cutsBound
      have := tail.cutsBound
      omega
    · rw [PrefixTrace.addedEvals_trans head.trace tail.trace, List.length_cons]
      have cost := tail.evalsBound
      rw [cellEq] at cost
      unfold rosterCellCount at cost ⊢
      rw [List.map_cons, List.sum_cons]
      have := head.evalsBound
      omega

private def recipientDemand {n : ℕ} (amount : Agent n → ℝ) (roster : List (Agent n)) : ℝ :=
  (roster.map amount).sum

private theorem recipientDemand_nonneg {n : ℕ} (amount : Agent n → ℝ) (roster : List (Agent n))
    (nonneg : ∀ i ∈ roster, 0 ≤ amount i) : 0 ≤ recipientDemand amount roster := by
  induction roster with
  | nil => rfl
  | cons i rest ih =>
    exact add_nonneg (nonneg i (List.mem_cons_self ..))
      (ih fun j hj => nonneg j (List.mem_cons_of_mem _ hj))

private def EnoughPool {n : ℕ} (kind : Kind) (common : CakeMeasure) (K : ℝ)
    (amount : Agent n → ℝ) (roster : List (Agent n)) (pool : List Interval) : Prop :=
  match kind with
  | .cake => recipientDemand amount roster ≤ poolMass common pool
  | .burntCake => poolMass common pool ≤ recipientDemand amount roster / K

private def AwardSound (kind : Kind) (actual target : ℝ) : Prop :=
  match kind with
  | .cake => target ≤ actual
  | .burntCake => actual ≤ target

private theorem one_recipient_sound {n : ℕ} (profile : NormalizedProfile n)
    (kind : Kind) (good : Finset (Agent n)) (K : ℝ) (hK : 1 ≤ K)
    (similar : KSimilar K good profile) (nonempty : good.Nonempty)
    (amount : Agent n → ℝ) (i : Agent n) (rest : List (Agent n))
    (inGood : i ∈ good) (restPositive : ∀ j ∈ rest, 0 ≤ amount j)
    (before : RepairState n) (h : DetHistory n) (output : RepairState n × DetHistory n)
    (step : RecipientOutcome profile good i (amount i) rest.isEmpty before h output)
    (enough : EnoughPool kind (commonCakeMeasure good profile nonempty)
      K amount (i :: rest) before.2) :
    AwardSound kind
      (stateMass (cakeProfile profile i) output.1 i - stateMass (cakeProfile profile i) before i)
      (amount i) ∧
    EnoughPool kind (commonCakeMeasure good profile nonempty) K amount rest output.1.2 ∧
    (rest = [] → output.1.2 = []) := by
  let common := commonCakeMeasure good profile nonempty
  let own := cakeProfile profile i
  obtain ⟨taken, conserve, ownNew, lastIf, usual⟩ := step.award
  have Kpos : 0 < K := by linarith
  have achieved : stateMass own output.1 i - stateMass own before i = poolMass own taken := by
    unfold stateMass
    rw [ownNew, poolMass_append]
    ring
  have full := similar_pool_bounds hK similar nonempty inGood before.2
  have awarded := similar_pool_bounds hK similar nonempty inGood taken
  have rem := similar_pool_bounds hK similar nonempty inGood output.1.2
  have keep := conserve common
  have keepOwn := conserve own
  have restNonneg := recipientDemand_nonneg amount rest restPositive
  rw [achieved]
  change EnoughPool kind common K amount (i :: rest) before.2 at enough
  change AwardSound kind (poolMass own taken) (amount i) ∧
    EnoughPool kind common K amount rest output.1.2 ∧ (rest = [] → output.1.2 = [])
  refine ⟨?_, ?_, fun eq => (lastIf (by simp [eq])).2⟩
  · cases kind with
    | cake =>
      change amount i ≤ poolMass own taken
      change amount i + recipientDemand amount rest ≤ poolMass common before.2 at enough
      have fits : amount i ≤ poolMass own before.2 := by linarith [full.1]
      cases rest with
      | nil =>
        have all := (lastIf rfl).1
        simpa only [all] using fits
      | cons j js =>
        rw [usual rfl, min_eq_left fits]
    | burntCake =>
      change poolMass own taken ≤ amount i
      change poolMass common before.2 ≤ (amount i + recipientDemand amount rest) / K at enough
      cases rest with
      | nil =>
        have all := (lastIf rfl).1
        rw [all]
        change poolMass common before.2 ≤ (amount i + 0) / K at enough
        rw [add_zero] at enough
        have beta := (le_div_iff₀ Kpos).1 enough
        nlinarith only [full.2, beta]
      | cons j js =>
        rw [usual rfl]
        exact min_le_left _ _
  · cases rest with
    | nil =>
      have empty := (lastIf rfl).2
      cases kind <;> simp [EnoughPool, empty, recipientDemand, poolMass]
    | cons j js =>
      cases kind with
      | cake =>
        change recipientDemand amount (j :: js) ≤ poolMass common output.1.2
        change amount i + recipientDemand amount (j :: js) ≤ poolMass common before.2 at enough
        have fits : amount i ≤ poolMass own before.2 := by linarith [full.1]
        have exactMass : poolMass own taken = amount i := (usual rfl).trans (min_eq_left fits)
        linarith [awarded.1]
      | burntCake =>
        change poolMass common output.1.2 ≤ recipientDemand amount (j :: js) / K
        change poolMass common before.2 ≤ (amount i + recipientDemand amount (j :: js)) / K at enough
        by_cases fits : amount i ≤ poolMass own before.2
        · have exactMass : poolMass own taken = amount i := (usual rfl).trans (min_eq_left fits)
          rw [add_div] at enough
          have award := (div_le_iff₀ Kpos).2
            (show amount i ≤ poolMass common taken * K by linarith [awarded.2])
          linarith
        · have exactMass : poolMass own taken = poolMass own before.2 :=
            (usual rfl).trans (min_eq_right (le_of_not_ge fits))
          have emptyVal : poolMass own output.1.2 = 0 := by linarith
          have bound := rem.1
          rw [emptyVal] at bound
          exact bound.trans (div_nonneg restNonneg Kpos.le)

private structure RecipientPass {n : ℕ} (profile : NormalizedProfile n) (kind : Kind)
    (good : Finset (Agent n)) (amount : Agent n → ℝ)
    (roster : List (Agent n)) (before : RepairState n) (h : DetHistory n)
    (output : RepairState n × DetHistory n) : Prop where
  trace : PrefixTrace profile h output.2
  marked : MarkedState output.2 good output.1
  conserved : pointsConserved before output.1
  others : ∀ i ∉ roster, ownIntervals output.1.1 i = ownIntervals before.1 i
  processed : ∀ i ∈ roster, AwardSound kind
    (stateMass (cakeProfile profile i) output.1 i - stateMass (cakeProfile profile i) before i)
    (amount i)
  emptyPool : roster ≠ [] → output.1.2 = []
  poolLength : output.1.2.length ≤ before.2.length
  cutsBound : AddedCuts h output.2 ≤ roster.length
  evalsBound : AddedEvals h output.2 ≤ 2 * (before.2.length - output.1.2.length) + 2 * roster.length

private theorem redistribute_correct {n : ℕ} (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (valid : oracle.Valid profile)
    (kind : Kind) (good : Finset (Agent n)) (K : ℝ) (hK : 1 ≤ K)
    (similar : KSimilar K good profile) (nonempty : good.Nonempty)
    (amount : Agent n → ℝ) (roster : List (Agent n)) (nodup : roster.Nodup)
    (inGood : ∀ i ∈ roster, i ∈ good) (nonneg : ∀ i ∈ roster, 0 ≤ amount i)
    (before : RepairState n) (h : DetHistory n) (hMarked : MarkedState h good before)
    (havePool : EnoughPool kind (commonCakeMeasure good profile nonempty) K amount roster before.2) :
    RecipientPass profile kind good amount roster before h
      ((redistribute amount roster before).run oracle h) := by
  induction roster generalizing before h with
  | nil =>
    simp only [redistribute, IntervalProgram.run]
    exact ⟨PrefixTrace.nil _, hMarked, fun _ => rfl, fun _ _ => rfl, by simp,
      by simp, le_rfl, by simp [AddedCuts], by simp [AddedEvals]⟩
  | cons i rest ih =>
    obtain ⟨fresh, restNodup⟩ := List.nodup_cons.mp nodup
    let first := (recipientStep i (amount i) rest.isEmpty before).run oracle h
    have head : RecipientOutcome profile good i (amount i) rest.isEmpty before h first :=
      recipientStep_correct profile oracle valid good i (amount i) (nonneg i (List.mem_cons_self ..))
        rest.isEmpty before h hMarked
    have headGood := inGood i (List.mem_cons_self ..)
    have othersGood (j : Agent n) (member : j ∈ rest) := inGood j (List.mem_cons_of_mem _ member)
    have restNonneg (j : Agent n) (member : j ∈ rest) := nonneg j (List.mem_cons_of_mem _ member)
    obtain ⟨goodFirst, goodPool, emptyIf⟩ := one_recipient_sound profile kind good K hK similar
      nonempty amount i rest headGood restNonneg before h first head havePool
    let final := (redistribute amount rest first.1).run oracle first.2
    have tail : RecipientPass profile kind good amount rest first.1 first.2 final :=
      ih restNodup othersGood restNonneg first.1 first.2 head.marked goodPool
    simp only [redistribute, IntervalProgram.run_bind]
    change RecipientPass profile kind good amount (i :: rest) before h final
    refine ⟨head.trace.trans tail.trace, tail.marked, head.conserved.trans tail.conserved,
      ?_, ?_, ?_, tail.poolLength.trans head.poolLength, ?_, ?_⟩
    · intro j outside
      rw [tail.others j (fun mem => outside (List.mem_cons_of_mem _ mem))]
      exact head.others j (fun eq => outside (List.mem_cons.mpr (Or.inl eq)))
    · intro j member
      rcases List.mem_cons.mp member with eq | inTail
      · subst j
        unfold stateMass at goodFirst ⊢
        rw [tail.others i fresh]
        exact goodFirst
      · have good := tail.processed j inTail
        unfold stateMass at good
        rw [head.others j (fun eq => fresh (eq ▸ inTail))] at good
        exact good
    · intro _
      cases rest with
      | nil => exact emptyIf rfl
      | cons j js => exact tail.emptyPool (by simp)
    · rw [PrefixTrace.addedCuts_trans head.trace tail.trace, List.length_cons]
      have := head.cutsBound
      have := tail.cutsBound
      omega
    · rw [PrefixTrace.addedEvals_trans head.trace tail.trace, List.length_cons]
      have := head.evalsBound
      have := tail.evalsBound
      have := head.poolLength
      have := tail.poolLength
      omega

private theorem list_sum_finset {α S : Type} [DecidableEq α] [AddCommMonoid S]
    (f : α → S) (A : Finset α) :
    (A.toList.map f).sum = ∑ i ∈ A, f i := by
  have h := List.sum_toFinset f A.nodup_toList
  simpa only [Finset.toList_toFinset] using h.symm

private theorem stateMass_piece {n : ℕ} (μ : CakeMeasure) (entries : Entries n)
    (i : Agent n) (valid : (entriesDivision entries).Complete) :
    stateMass μ (entries, []) i = μ.measure.real ((entriesDivision entries).piece i) := by
  rw [entry_piece_eq]
  symm
  apply measure_of_disjoint_pool
  intro x
  have all := (complete_iff_multiplicity entries).mp valid x
  have one := partition_multiplicity x entries i
  omega

private theorem rosterCellCount_eq {n : ℕ} (group : Finset (Agent n)) (entries : Entries n)
    (pool : List Interval) :
    rosterCellCount group.toList (entries, pool) =
      entries.countP (fun e => decide (e.1 ∈ group)) := by
  unfold rosterCellCount
  rw [list_sum_finset]
  induction entries with
  | nil => simp [ownIntervals]
  | cons e rest ih =>
    have one (i : Agent n) :
        (ownIntervals (e :: rest) i).length =
          (if e.1 = i then 1 else 0) + (ownIntervals rest i).length := by
      by_cases h : e.1 = i <;> simp [ownIntervals, h, add_comm]
    simp only [one, Finset.sum_add_distrib, Finset.sum_ite_eq, ih, List.countP_cons,
      decide_eq_true_eq, add_comm]

private theorem rosterCellCount_le {n : ℕ} (small big : Finset (Agent n)) (subset : small ⊆ big)
    (state : RepairState n) : rosterCellCount small.toList state ≤ rosterCellCount big.toList state := by
  rcases state with ⟨entries, pool⟩
  rw [rosterCellCount_eq, rosterCellCount_eq]
  apply List.countP_mono_left
  intro e _ h
  exact decide_eq_true (subset (of_decide_eq_true h))

private theorem entries_ok {n : ℕ} (D : Division n) (h : DetHistory n)
    (good : Finset (Agent n))
    (validEndpoints : ∀ j : Fin D.1, (D.2 j).1 ∈ good →
      (D.2 j).2.1 ≤ (D.2 j).2.2.1 ∧ marked h (D.2 j).2.1 ∧ marked h (D.2 j).2.2.1) :
    MarkedState h good (List.ofFn D.2, []) := by
  refine ⟨by simp [MarkedPool], ?_⟩
  intro i si I member
  rcases List.mem_map.mp member with ⟨entry, ein, rfl⟩
  obtain ⟨listed, index⟩ := List.mem_filter.mp ein
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp listed
  obtain ⟨order, left, right⟩ := validEndpoints j ((beq_iff_eq.mp index).symm ▸ si)
  exact ⟨order, (IntervalProgram.boundaryKnown_iff _ _).mpr left,
    (IntervalProgram.boundaryKnown_iff _ _).mpr right⟩

private theorem output_entries_known {n : ℕ} (entries : Entries n) (history : DetHistory n)
    (good : Finset (Agent n)) (hs : MarkedState history good (entries, [])) :
    ∀ j : Fin (entriesDivision entries).1, ((entriesDivision entries).2 j).1 ∈ good →
      marked history ((entriesDivision entries).2 j).2.1 ∧
      marked history ((entriesDivision entries).2 j).2.2.1 := by
  intro j goodOwner
  have inRoster : (entries.get j).2 ∈ ownIntervals entries (entries.get j).1 := by
    apply List.mem_map.mpr
    exact ⟨entries.get j, List.mem_filter.mpr ⟨List.get_mem .., by simp⟩, rfl⟩
  obtain ⟨_, left, right⟩ := hs.2 (entries.get j).1 goodOwner _ inRoster
  exact ⟨(IntervalProgram.boundaryKnown_iff _ _).mp left,
    (IntervalProgram.boundaryKnown_iff _ _).mp right⟩

private theorem continuationRun_same {n : ℕ} {α : Type} (p : Continuation n α)
    (profile : NormalizedProfile n) (policy : CutPolicy n) (entry : DetHistory n) (t : ℕ) :
    continuationRun p profile policy entry t =
      IntervalProgram.runFrom p (detOracle profile policy) entry t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [continuationRun, IntervalProgram.runFrom, ih]

private theorem compile_with_prefix {n : ℕ} {α : Type} (tree : IntervalProgram n α)
    (profile : NormalizedProfile n) (policy : CutPolicy n) (entry : DetHistory n)
    (trace : PrefixTrace profile entry (tree.run (detOracle profile policy) entry).2) :
    continuationLegalPrefix (tree.compile entry) profile policy entry := by
  intro t h active
  rw [continuationRun_same] at active
  cases action : tree.compile entry h with
  | inr => trivial
  | inl q =>
    have requested := IntervalProgram.compile_prefix tree entry profile
      (detOracle profile policy) trace active action
    cases q with
    | eval => exact ⟨requested.1, (IntervalProgram.boundaryKnown_iff _ _).mp requested.2⟩
    | cut => exact requested

private def signedMass (kind : Kind) (mass target : ℝ) : ℝ :=
  match kind with
  | .cake => mass - target
  | .burntCake => target - mass

private def positiveAgents {n : ℕ} (good : Finset (Agent n)) (a : Agent n → ℝ) :
    Finset (Agent n) :=
  good.filter fun i => 0 < a i

private theorem sum_positiveAgents {n : ℕ} (good : Finset (Agent n)) (a : Agent n → ℝ) :
    (∑ i ∈ positiveAgents good a, a i) = ∑ i ∈ good, max 0 (a i) := by
  unfold positiveAgents
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases positive : 0 < a i
  · simp [positive, max_eq_right positive.le]
  · simp [positive, max_eq_left (le_of_not_gt positive)]

private theorem positiveAgents_needed {n : ℕ} (good : Finset (Agent n)) (a : Agent n → ℝ)
    (positive : 0 < ∑ i ∈ good, max 0 (a i)) : (positiveAgents good a).Nonempty := by
  by_contra! empty
  rw [← sum_positiveAgents, empty] at positive
  simp at positive

private theorem addedCuts_eq_AddedCuts {n : ℕ} (entry final : DetHistory n) :
    addedCuts entry final = AddedCuts entry final := by
  unfold addedCuts
  rw [IntervalProgram.cutCount_eq_addedCuts final, IntervalProgram.cutCount_eq_addedCuts entry]
  simp [AddedCuts]

private theorem addedEvals_eq_AddedEvals {n : ℕ} (entry final : DetHistory n) :
    addedEvals entry final = AddedEvals entry final := by
  unfold addedEvals
  rw [IntervalProgram.evalCount_eq_addedEvals final, IntervalProgram.evalCount_eq_addedEvals entry]
  simp [AddedEvals]

theorem exists_repair_uniform_tree (kind : Kind) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (n : ℕ) (good : Finset (Agent n))
        (D : Division n) (a : Agent n → ℝ) (K : ℝ),
      2 ≤ n → 1 ≤ K → D.Complete →
      (∀ i ∉ good, 0 ≤ a i) →
      K * (∑ i ∈ good, max 0 (-a i)) ≤ ∑ i ∈ good, max 0 (a i) →
      ∃ tree : IntervalProgram n (Division n), ∀ (entry : DetHistory n),
      (∀ j : Fin D.1, (D.2 j).1 ∈ good →
        (D.2 j).2.1 ≤ (D.2 j).2.2.1 ∧ marked entry (D.2 j).2.1 ∧ marked entry (D.2 j).2.2.1) →
        ∀ profile, KSimilar K good profile →
        (∀ i, a i = signedDeviation kind profile D i) →
        ∀ oracle : RobertsonWebb.Oracle (Agent n), oracle.Valid profile →
          let result := tree.run oracle entry
          PrefixTrace profile entry result.2 ∧ result.1.Complete ∧
          ApproxProportional 0 result.1 kind profile ∧
          (∀ i ∉ good, result.1.piece i = D.piece i) ∧
          (∀ j : Fin result.1.1, (result.1.2 j).1 ∈ good →
            marked result.2 (result.1.2 j).2.1 ∧ marked result.2 (result.1.2 j).2.2.1) ∧
          (∀ j : Fin result.1.1, (result.1.2 j).1 ∉ good →
            ∃ k : Fin D.1, result.1.2 j = D.2 k) ∧
          (AddedCuts entry result.2 : ℝ) ≤ C * good.card ∧
          (AddedEvals entry result.2 : ℝ) ≤ E * (good.card +
            (Finset.univ.filter fun j : Fin D.1 => (D.2 j).1 ∈ good).card) := by
  classical
  refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
  intro n good D a K n2 hK complete outside budget
  let target := 1 / (n : ℝ)
  have share : 0 ≤ target := by positivity
  by_cases allGood : ∀ i ∈ good, 0 ≤ a i
  · refine ⟨.done D, ?_⟩
    intro entry boundaries profile similar actual oracle legal
    simp only [IntervalProgram.run]
    refine ⟨PrefixTrace.nil _, complete, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have nonneg : 0 ≤ a i := by
        by_cases isGood : i ∈ good
        · exact allGood i isGood
        · exact outside i isGood
      rw [actual i] at nonneg
      cases kind <;> simpa [signedDeviation, sub_nonneg] using nonneg
    · intro i hi
      trivial
    · intro j owner
      exact (boundaries j owner).2
    · exact fun j _ => ⟨j, rfl⟩
    · simp [AddedCuts]
    · simp only [AddedEvals, Nat.sub_self, Nat.cast_zero]
      positivity
  · push Not at allGood
    obtain ⟨bad, fromGood, negative⟩ := allGood
    let negativeAgents := positiveAgents good (fun i => -a i)
    let positive := positiveAgents good a
    have goodNe : good.Nonempty := ⟨bad, fromGood⟩
    have negNe : negativeAgents.Nonempty := ⟨bad, Finset.mem_filter.mpr
      ⟨fromGood, neg_pos.mpr negative⟩⟩
    have Kpos : 0 < K := by linarith
    have sumN : 0 < ∑ i ∈ good, max 0 (-a i) := by
      apply Finset.sum_pos' (fun _ _ => le_max_left _ _)
      exact ⟨bad, fromGood, (neg_pos.mpr negative).trans_le (le_max_right _ _)⟩
    have posNe : positive.Nonempty :=
      positiveAgents_needed good a ((mul_pos Kpos sumN).trans_le budget)
    have opposite : Disjoint positive negativeAgents := by
      rw [Finset.disjoint_left]
      intro i first second
      have h₁ := (Finset.mem_filter.mp first).2
      have h₂ := (Finset.mem_filter.mp second).2
      linarith
    let donors := match kind with
      | .cake => positive
      | .burntCake => negativeAgents
    let recipients := match kind with
      | .cake => negativeAgents
      | .burntCake => positive
    let demand (i : Agent n) := match kind with
      | .cake => -a i
      | .burntCake => a i
    have disjoint : Disjoint donors recipients := by cases kind; exact opposite; exact opposite.symm
    have donorsIn : donors ⊆ good := by cases kind <;> exact Finset.filter_subset _ _
    have recipientsIn : recipients ⊆ good := by cases kind <;> exact Finset.filter_subset _ _
    have hasRecipient : recipients.Nonempty := by cases kind; exact negNe; exact posNe
    have demandNonneg : ∀ i ∈ recipients.toList, 0 ≤ demand i := by
      intro i member
      have h := Finset.mem_toList.mp member
      cases kind <;> exact (Finset.mem_filter.mp h).2.le
    let start : RepairState n := (List.ofFn D.2, [])
    let program : IntervalProgram n (Division n) :=
      (donateAll target donors.toList start).bind fun funded =>
        (redistribute demand recipients.toList funded).bind
          fun repaired => .done (entriesDivision repaired.1)
    refine ⟨program, ?_⟩
    intro entry boundaries profile similar actual oracle truth
    let common := commonCakeMeasure good profile goodNe
    have known := entries_ok D entry good boundaries
    have initialValid : (entriesDivision start.1).Complete := by
      change (entriesDivision (List.ofFn D.2)).Complete
      rwa [entries_recover]
    have initialMass (i : Agent n) : stateMass (cakeProfile profile i) start i =
        (cakeProfile profile i).measure.real (D.piece i) := by
      have h := stateMass_piece (cakeProfile profile i) start.1 i initialValid
      rwa [show entriesDivision start.1 = D from entries_recover D] at h
    have initialDiff (i : Agent n) : a i =
        signedMass kind (stateMass (cakeProfile profile i) start i) target := by
      rw [actual i, initialMass]
      cases kind <;> rfl
    have enoughOwn (i : Agent n) (listed : i ∈ donors.toList) :
        target ≤ stateMass (cakeProfile profile i) start i := by
      have member := Finset.mem_toList.mp listed
      have diff := initialDiff i
      cases kind
      · have pos : 0 < a i := (Finset.mem_filter.mp member).2
        dsimp [signedMass] at diff
        linarith
      · have neg : 0 < -a i := (Finset.mem_filter.mp member).2
        dsimp [signedMass] at diff
        linarith
    let first := (donateAll target donors.toList start).run oracle entry
    have funded : DonorPass profile good common K target donors.toList start entry first :=
      donateAll_correct profile oracle truth good K hK similar goodNe target share
        donors.toList donors.nodup_toList
        (fun i mem => donorsIn (Finset.mem_toList.mp mem)) start entry known enoughOwn
    have budgetHere : EnoughPool kind common K demand recipients.toList first.1.2 := by
      have low := funded.pooledLower
      have high := funded.pooledUpper
      have startMass : poolMass common start.2 = 0 := rfl
      rw [startMass, sub_zero] at low high
      unfold donationValue at low high
      unfold EnoughPool recipientDemand
      rw [list_sum_finset] at low high ⊢
      cases kind
      · change (∑ i ∈ negativeAgents, -a i) ≤ poolMass common first.1.2
        have donorsValue : (∑ i ∈ positive, (stateMass (cakeProfile profile i) start i - target)) =
            ∑ i ∈ good, max 0 (a i) := by
          rw [← sum_positiveAgents]
          apply Finset.sum_congr rfl
          intro i _
          exact (initialDiff i).symm
        change (∑ i ∈ positive, (stateMass (cakeProfile profile i) start i - target)) / K ≤
          poolMass common first.1.2 at low
        rw [donorsValue] at low
        rw [sum_positiveAgents good (fun i => -a i)]
        exact ((le_div_iff₀ Kpos).2 (by linarith only [budget])).trans low
      · change poolMass common first.1.2 ≤ (∑ i ∈ positive, a i) / K
        have donorsValue : (∑ i ∈ negativeAgents, (stateMass (cakeProfile profile i) start i - target)) =
            ∑ i ∈ good, max 0 (-a i) := by
          rw [← sum_positiveAgents good (fun i => -a i)]
          apply Finset.sum_congr rfl
          intro i _
          have diff := initialDiff i
          dsimp [signedMass] at diff
          linarith
        change poolMass common first.1.2 ≤
          ∑ i ∈ negativeAgents, (stateMass (cakeProfile profile i) start i - target) at high
        rw [donorsValue] at high
        rw [sum_positiveAgents]
        exact high.trans ((le_div_iff₀ Kpos).2 (by linarith only [budget]))
    let final := (redistribute demand recipients.toList first.1).run oracle first.2
    have settled : RecipientPass profile kind good demand recipients.toList first.1 first.2 final :=
      redistribute_correct profile oracle truth kind good K hK similar goodNe demand recipients.toList
        recipients.nodup_toList (fun i mem => recipientsIn (Finset.mem_toList.mp mem))
        demandNonneg first.1 first.2 funded.marked budgetHere
    let result := entriesDivision final.1.1
    have programResult : program.run oracle entry = (result, final.2) := by
      simp only [program, IntervalProgram.run_bind, IntervalProgram.run]
      rfl
    have emptyPool : final.1.2 = [] := settled.emptyPool (by
      intro empty
      obtain ⟨i, hi⟩ := hasRecipient
      have listed := Finset.mem_toList.mpr hi
      rw [empty] at listed
      simp at listed)
    have conservation := funded.conserved.trans settled.conserved
    have countFinal (x : Point) : multiplicity x (allIntervals final.1.1) = 1 := by
      have count := conservation x
      have one := (complete_iff_multiplicity start.1).mp initialValid x
      change multiplicity x (allIntervals start.1) + multiplicity x [] =
        multiplicity x (allIntervals final.1.1) + multiplicity x final.1.2 at count
      have zero : multiplicity x [] = 0 := rfl
      rw [emptyPool, zero, add_zero, add_zero] at count
      exact count.symm.trans one
    have completeFinal : result.Complete :=
      (complete_iff_multiplicity _).mpr countFinal
    have beforeAfterMass (i : Agent n) :
        stateMass (cakeProfile profile i) final.1 i =
           (cakeProfile profile i).measure.real (result.piece i) :=
      stateMass_piece (cakeProfile profile i) final.1.1 i completeFinal
    have finalShare (i : Agent n) : AwardSound kind (stateMass (cakeProfile profile i) final.1 i)
        target := by
      by_cases donor : i ∈ donors
      · have notRecipient : i ∉ recipients :=
          fun member => Finset.disjoint_left.mp disjoint donor member
        have retained := funded.retained i (Finset.mem_toList.mpr donor)
        unfold stateMass at retained ⊢
        rw [settled.others i (fun listed => notRecipient (Finset.mem_toList.mp listed)), retained]
        cases kind <;> exact le_rfl
      · have unchanged := funded.others i (fun listed => donor (Finset.mem_toList.mp listed))
        by_cases recipient : i ∈ recipients
        · have processed := settled.processed i (Finset.mem_toList.mpr recipient)
          unfold stateMass at processed
          rw [unchanged] at processed
          have diff := initialDiff i
          cases kind <;>
            dsimp [AwardSound, demand, signedMass, stateMass] at diff processed ⊢ <;>
            linarith only [processed, diff]
        · have nonneg : 0 ≤ a i := by
            by_cases member : i ∈ good
            · by_contra! negative
              have negMem : i ∈ negativeAgents := Finset.mem_filter.mpr
                ⟨member, neg_pos.mpr negative⟩
              cases kind
              · exact recipient negMem
              · exact donor negMem
            · exact outside i member
          have diff := initialDiff i
          unfold stateMass at diff ⊢
          rw [settled.others i (fun listed => recipient (Finset.mem_toList.mp listed)), unchanged]
          cases kind <;> dsimp [AwardSound, signedMass] at diff ⊢ <;>
            linarith only [diff, nonneg]
    have unchangedOutside (i : Agent n) (notGood : i ∉ good) : result.piece i = D.piece i := by
      rw [entry_piece_eq, settled.others i (fun listed => notGood (recipientsIn
        (Finset.mem_toList.mp listed))), funded.others i (fun listed => notGood (donorsIn
        (Finset.mem_toList.mp listed)))]
      have h := entry_piece_eq start.1 i
      rw [show entriesDivision start.1 = D from entries_recover D] at h
      exact h.symm
    have outsideEntries (j : Fin result.1) (outside : (result.2 j).1 ∉ good) :
        ∃ k : Fin D.1, result.2 j = D.2 k := by
      let own := (result.2 j).1
      have inResult : (result.2 j).2 ∈ ownIntervals final.1.1 own := by
        apply List.mem_map.mpr
        exact ⟨result.2 j, List.mem_filter.mpr ⟨by
          change final.1.1.get j ∈ final.1.1
          exact List.get_mem .., by simp [own]⟩, rfl⟩
      rw [settled.others own (fun listed => outside (recipientsIn (Finset.mem_toList.mp listed))),
        funded.others own (fun listed => outside (donorsIn (Finset.mem_toList.mp listed)))] at inResult
      obtain ⟨ent, selected, spanEq⟩ := List.mem_map.mp inResult
      obtain ⟨member, ownEq⟩ := List.mem_filter.mp selected
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
      exact ⟨k, Prod.ext (beq_iff_eq.mp ownEq).symm spanEq.symm⟩
    have markedFinal : MarkedState final.2 good (final.1.1, []) := ⟨by simp [MarkedPool],
      settled.marked.2⟩
    have costTrace := funded.trace.trans settled.trace
    have countRosters : donors.toList.length + recipients.toList.length ≤ good.card := by
      rw [Finset.length_toList, Finset.length_toList, ← Finset.card_union_of_disjoint disjoint]
      exact Finset.card_le_card (Finset.union_subset donorsIn recipientsIn)
    have scanCount : rosterCellCount donors.toList start ≤
        (Finset.univ.filter fun j : Fin D.1 => (D.2 j).1 ∈ good).card := by
      have h := rosterCellCount_le donors good donorsIn start
      rw [show rosterCellCount good.toList start =
        (Finset.univ.filter fun j : Fin D.1 => (D.2 j).1 ∈ good).card from by
          rw [show start = (List.ofFn D.2, []) from rfl, rosterCellCount_eq,
            countP_ofFn_eq_card]
          simp] at h
      exact h
    have C : AddedCuts entry final.2 ≤ good.card := by
      rw [PrefixTrace.addedCuts_trans funded.trace settled.trace]
      exact (add_le_add funded.cutsBound settled.cutsBound).trans countRosters
    have E : AddedEvals entry final.2 ≤ 4 * (good.card +
        (Finset.univ.filter fun j : Fin D.1 => (D.2 j).1 ∈ good).card) := by
      rw [PrefixTrace.addedEvals_trans funded.trace settled.trace]
      have firstCost := funded.evalsBound
      have secondCost := settled.evalsBound
      have poolSize := funded.poolLength
      change first.1.2.length ≤ 0 + rosterCellCount donors.toList start at poolSize
      omega
    rw [programResult]
    refine ⟨costTrace, completeFinal, ?_, unchangedOutside,
      output_entries_known final.1.1 final.2 good markedFinal, outsideEntries, ?_, ?_⟩
    · intro i
      have h := finalShare i
      rw [beforeAfterMass] at h
      cases kind <;> simpa [AwardSound, target] using h
    · rw [one_mul]
      exact_mod_cast C
    · exact_mod_cast E

theorem exists_repair_tree (kind : Kind) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (n : ℕ) (good : Finset (Agent n)) (entry : DetHistory n)
        (D : Division n) (a : Agent n → ℝ) (K : ℝ),
      2 ≤ n → 1 ≤ K → D.Complete →
      (∀ j : Fin D.1, (D.2 j).1 ∈ good →
        (D.2 j).2.1 ≤ (D.2 j).2.2.1 ∧ marked entry (D.2 j).2.1 ∧ marked entry (D.2 j).2.2.1) →
      (∀ i ∉ good, 0 ≤ a i) →
      K * (∑ i ∈ good, max 0 (-a i)) ≤ ∑ i ∈ good, max 0 (a i) →
      ∃ tree : IntervalProgram n (Division n), ∀ profile, KSimilar K good profile →
        (∀ i, a i = signedDeviation kind profile D i) →
        ∀ oracle : RobertsonWebb.Oracle (Agent n), oracle.Valid profile →
          let result := tree.run oracle entry
          PrefixTrace profile entry result.2 ∧ result.1.Complete ∧
          ApproxProportional 0 result.1 kind profile ∧
          (∀ i ∉ good, result.1.piece i = D.piece i) ∧
          (∀ j : Fin result.1.1, (result.1.2 j).1 ∈ good →
            marked result.2 (result.1.2 j).2.1 ∧ marked result.2 (result.1.2 j).2.2.1) ∧
          (AddedCuts entry result.2 : ℝ) ≤ C * good.card ∧
          (AddedEvals entry result.2 : ℝ) ≤ E * (good.card +
            (Finset.univ.filter fun j : Fin D.1 => (D.2 j).1 ∈ good).card) := by
  obtain ⟨C, E, hC, hE, trees⟩ := exists_repair_uniform_tree kind
  refine ⟨C, E, hC, hE, ?_⟩
  intro n good entry D a K n2 hK complete boundaries outside budget
  obtain ⟨tree, spec⟩ := trees n good D a K n2 hK complete outside budget
  refine ⟨tree, ?_⟩
  intro profile similar actual oracle legal
  obtain ⟨trace, complete, prop, outside, marks, _, cuts, evals⟩ :=
    spec entry boundaries profile similar actual oracle legal
  exact ⟨trace, complete, prop, outside, marks, cuts, evals⟩

theorem exists_repair (kind : Kind) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (n : ℕ) (good : Finset (Agent n)) (entry : DetHistory n)
        (D : Division n) (a : Agent n → ℝ) (K : ℝ),
      2 ≤ n → 1 ≤ K → D.Complete →
      (∀ j : Fin D.1, (D.2 j).1 ∈ good →
        (D.2 j).2.1 ≤ (D.2 j).2.2.1 ∧ marked entry (D.2 j).2.1 ∧ marked entry (D.2 j).2.2.1) →
      (∀ i ∉ good, 0 ≤ a i) →
      K * (∑ i ∈ good, max 0 (-a i)) ≤ ∑ i ∈ good, max 0 (a i) →
      ∃ p : DetProtocol n, ∀ profile, KSimilar K good profile →
        (∀ i, a i = signedDeviation kind profile D i) →
        ∀ policy, policy.Legal (cakeProfile profile) →
          continuationLegalPrefix p profile policy entry ∧
          ∃ h result, continuationReturns p profile policy entry h result ∧
            result.Complete ∧ ApproxProportional 0 result kind profile ∧
            (∀ i ∉ good, result.piece i = D.piece i) ∧
            (∀ j : Fin result.1, (result.2 j).1 ∈ good →
              marked h (result.2 j).2.1 ∧ marked h (result.2 j).2.2.1) ∧
            (addedCuts entry h : ℝ) ≤ C * good.card ∧
            (addedEvals entry h : ℝ) ≤ E * (good.card +
              (Finset.univ.filter fun j : Fin D.1 => (D.2 j).1 ∈ good).card) := by
  obtain ⟨C, E, Cpos, Epos, trees⟩ := exists_repair_tree kind
  refine ⟨C, E, Cpos, Epos, ?_⟩
  intro n good entry D a K hn hK complete endpoints outside funding
  obtain ⟨tree, correct⟩ := trees n good entry D a K hn hK complete endpoints outside funding
  refine ⟨tree.compile entry, ?_⟩
  intro profile similar actual policy legal
  let oracle := detOracle profile policy
  obtain ⟨trace, completeFinal, proportional, unchanged, known, cuts, evals⟩ :=
    correct profile similar actual oracle (detOracle_valid profile policy legal)
  obtain ⟨t, reachable, stopped⟩ := IntervalProgram.compile_return tree oracle entry
  refine ⟨compile_with_prefix tree profile policy entry trace, _, _,
    ⟨⟨t, ?_⟩, stopped⟩, completeFinal, proportional, unchanged, known, ?_, ?_⟩
  · rw [continuationRun_same]
    exact reachable
  · rwa [addedCuts_eq_AddedCuts]
  · rwa [addedEvals_eq_AddedEvals]

end CutEvalTradeoff.Similarity
