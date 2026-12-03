import FairDivision.Cake.Algorithms.PrefixMarks

/-! The prefix-query Even–Paz completion for a local roster, for cake and burnt cake. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.Cake

open FairDivision.Cake MeasureTheory Set

/-- Allocated entries have marked ordered endpoints. -/
def RepresentedBounds {n : ℕ} (h : RobertsonWebb.History (Agent n)) (D : Division n) : Prop :=
  ∀ j : Fin D.1, (D.2 j).2.1 ≤ (D.2 j).2.2.1 ∧
    BoundaryKnown h (D.2 j).2.1 ∧ BoundaryKnown h (D.2 j).2.2.1

/-- Each local participant obtains the appropriate share relative to its own mass. -/
def LocalShares {n : ℕ} (kind : Kind) (profile : RobertsonWebb.Profile (Agent n))
    (group : Finset (Agent n)) (I : Interval) (D : Division n) : Prop :=
  ∀ i ∈ group, Fallback.Meets kind
    (((profile i).toCakeMeasure).measure.real I.points / (group.card : ℝ))
    (((profile i).toCakeMeasure).measure.real (D.piece i))

private theorem raw_value {n : ℕ} (profile : RobertsonWebb.Profile (Agent n)) (i : Agent n)
    (a b : Point) : (profile i).value a b = ((profile i).toCakeMeasure).eval a b :=
  (profile i).value_coe_eq_eval a b

private def fractionMark {n : ℕ} (i : Agent n) (I : Interval) (m k : ℕ) :
    IntervalProgram n Point :=
  (readInterval i I).bind fun mass =>
    if 0 < mass then clippedTargetMark i I ((k : ℝ) / m * mass) else .done I.1

private theorem fractionMark_spec {n : ℕ} (i : Agent n) (I : Interval)
    (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (ordered : I.1 ≤ I.2.1) (knownL : BoundaryKnown h I.1) (knownR : BoundaryKnown h I.2.1) :
    let result := (fractionMark i I m k).run oracle h
    PrefixTrace profile h result.2 ∧ result.1 ∈ Icc I.1 I.2.1 ∧
      Fallback.IsFallbackMark ((fun i => (profile i).toCakeMeasure)) i I.1 I.2.1 m k result.1 ∧
      BoundaryKnown result.2 result.1 ∧ AddedCuts h result.2 ≤ 1 ∧
      AddedEvals h result.2 ≤ 4 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkm' : (k : ℝ) < m := by exact_mod_cast hkm
  have hm' := hk'.trans hkm'
  let A := (readInterval i I).run oracle h
  obtain ⟨hTrace, hValue, hCuts, hEvals⟩ :=
    readInterval_spec i I profile oracle legal h ordered knownL knownR
  change PrefixTrace profile h A.2 at hTrace
  change A.1 = (profile i).value I.1 I.2.1 at hValue
  change AddedCuts h A.2 = 0 at hCuts
  change AddedEvals h A.2 = 2 at hEvals
  dsimp only
  rw [fractionMark, IntervalProgram.run_bind]
  change let result := ((if 0 < A.1 then clippedTargetMark i I ((k : ℝ) / m * A.1) else
      .done I.1).run oracle A.2)
    PrefixTrace profile h result.2 ∧ result.1 ∈ Icc I.1 I.2.1 ∧
    Fallback.IsFallbackMark ((fun i => (profile i).toCakeMeasure)) i I.1 I.2.1 m k result.1 ∧
    BoundaryKnown result.2 result.1 ∧ AddedCuts h result.2 ≤ 1 ∧ AddedEvals h result.2 ≤ 4
  by_cases hp : 0 < A.1
  · dsimp only
    rw [ite_eq_left hp]
    have ltMass := mul_lt_mul_of_pos_right ((div_lt_one hm').mpr hkm') hp
    rw [one_mul] at ltMass
    obtain ⟨hNext, hAt, hMark, hKnown, hc, he⟩ :=
      clippedTargetMark_spec i I ((k : ℝ) / m * A.1) profile oracle legal A.2 ordered
        (hTrace.preservesKnown knownL) (hTrace.preservesKnown knownR)
        (mul_pos (div_pos hk' hm') hp)
    rw [min_eq_left (ltMass.le.trans_eq hValue)] at hMark
    have positive : 0 < ((profile i).toCakeMeasure).eval I.1 I.2.1 := by
      rw [← raw_value, ← hValue]
      exact hp
    refine ⟨hTrace.trans hNext, hAt, ?_, hKnown, ?_, ?_⟩
    · simp only [Fallback.IsFallbackMark, positive.ne', ite_false, Fallback.markQuery]
      refine ⟨hAt.1, ?_⟩
      rw [← raw_value, hMark, hValue, raw_value]
    · rw [hTrace.addedCuts_trans hNext, hCuts, zero_add]
      exact hc
    · rw [hTrace.addedEvals_trans hNext, hEvals]
      omega
  · dsimp only
    rw [ite_eq_right hp]
    simp only [IntervalProgram.run]
    have hz : (profile i).value I.1 I.2.1 = 0 :=
      le_antisymm (hValue ▸ not_lt.mp hp) ((profile i).value_nonneg _ _)
    rw [raw_value] at hz
    exact ⟨hTrace, ⟨le_rfl, ordered⟩, by simp [Fallback.IsFallbackMark, hz],
      hTrace.preservesKnown knownL, hCuts.le.trans (by decide), hEvals.le.trans (by decide)⟩

private def RankedFraction {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (marks : Agent n → Point) (s : HalfSplit n) : Prop :=
  Disjoint s.left s.right ∧ s.left ∪ s.right = roster ∧
    s.left.card = roster.card / 2 ∧ s.right.card = roster.card - roster.card / 2 ∧
    Fallback.RankedSplit kind marks s.left s.right s.atPoint

private theorem rankedFraction_exists {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (h : 2 ≤ roster.card) (marks : Agent n → Point) :
    ∃ s, RankedFraction kind roster marks s := by
  obtain ⟨l, r, x, hlr, hu, hl, hr, hx⟩ := Fallback.rankedSplit_exists kind roster marks h
  exact ⟨⟨l, r, x⟩, hlr, hu, hl, hr, hx⟩

private def splitForCompletion {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (h : 2 ≤ roster.card) (I : Interval) : IntervalProgram n (HalfSplit n) :=
  (IntervalProgram.queryAgents (fun i => fractionMark i I roster.card (roster.card / 2))
    (roster.sort (· ≤ ·)) (fun _ => I.1)).bind
    fun marks => .done (Classical.choose (rankedFraction_exists kind roster h marks))

private theorem divide_fraction_eq (mass : ℝ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ((k : ℝ) / m * mass) / k = mass / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

private theorem splitForCompletion_spec {n : ℕ} (kind : Kind)
    (roster : Finset (Agent n)) (hRoster : 2 ≤ roster.card) (I : Interval)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (history : RobertsonWebb.History (Agent n))
    (ordered : I.1 ≤ I.2.1) (knownL : BoundaryKnown history I.1)
    (knownR : BoundaryKnown history I.2.1) :
    let result := (splitForCompletion kind roster hRoster I).run oracle history
    let S := result.1
    let (L, R) := Fallback.splitInterval I S.atPoint
    PrefixTrace profile history result.2 ∧ S.atPoint ∈ Icc I.1 I.2.1 ∧
      BoundaryKnown result.2 S.atPoint ∧
      Disjoint S.left S.right ∧ S.left ∪ S.right = roster ∧
      S.left.card = roster.card / 2 ∧ S.right.card = roster.card - roster.card / 2 ∧
      (∀ i ∈ S.left, Fallback.Meets kind
        (((profile i).toCakeMeasure).measure.real I.points / (roster.card : ℝ))
        (((profile i).toCakeMeasure).measure.real L.points / (S.left.card : ℝ))) ∧
      (∀ i ∈ S.right, Fallback.Meets kind
        (((profile i).toCakeMeasure).measure.real I.points / (roster.card : ℝ))
        (((profile i).toCakeMeasure).measure.real R.points / (S.right.card : ℝ))) ∧
      AddedCuts history result.2 ≤ roster.card ∧ AddedEvals history result.2 ≤ 4 * roster.card := by
  classical
  let agents := roster.sort (· ≤ ·)
  let k := roster.card / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hkm : k < roster.card := by dsimp [k]; omega
  let cmd := fun (i : Agent n) => fractionMark i I roster.card k
  let Q := IntervalProgram.queryAgents cmd agents (fun _ => I.1)
  let A := Q.run oracle history
  let check (i : Agent n) (p : Point) (h : RobertsonWebb.History (Agent n)) :=
    p ∈ Icc I.1 I.2.1 ∧ Fallback.IsFallbackMark ((fun i => (profile i).toCakeMeasure)) i I.1 I.2.1 roster.card k p ∧ BoundaryKnown h p
  let ready (h : RobertsonWebb.History (Agent n)) := BoundaryKnown h I.1 ∧ BoundaryKnown h I.2.1
  have hQuery (i : Agent n) (_ : i ∈ agents) (h : RobertsonWebb.History (Agent n)) (hh : ready h) :
      let result := (cmd i).run oracle h
      PrefixTrace profile h result.2 ∧ check i result.1 result.2 ∧
        AddedCuts h result.2 ≤ 1 ∧ AddedEvals h result.2 ≤ 4 := by
    obtain ⟨hTrace, hPos, hValue, hKnown, hCut, hEval⟩ :=
      fractionMark_spec i I _ _ hk hkm profile oracle legal h ordered hh.1 hh.2
    exact ⟨hTrace, ⟨hPos, hValue, hKnown⟩, hCut, hEval⟩
  obtain ⟨hTrace, hMarks, _, hC, hE⟩ := IntervalProgram.queryAgents_spec oracle
    cmd check 1 4 agents ready
    (fun _ _ t r => ⟨t.preservesKnown r.1, t.preservesKnown r.2⟩)
    (fun _ _ _ _ t c => ⟨c.1, c.2.1, t.preservesKnown c.2.2⟩)
    hQuery (fun _ => I.1) history ⟨knownL, knownR⟩
  have hMark (i : Agent n) (hi : i ∈ roster) : check i (A.1 i) A.2 :=
    hMarks i (by simpa [agents] using hi)
  have hLen : agents.length = roster.card := Finset.length_sort _
  let S := Classical.choose (rankedFraction_exists kind roster hRoster A.1)
  obtain ⟨hDisj, hUnion, hLeft, hRight, hRank⟩ :=
    Classical.choose_spec (rankedFraction_exists kind roster hRoster A.1)
  change Disjoint S.left S.right at hDisj
  change S.left ∪ S.right = roster at hUnion
  change S.left.card = k at hLeft
  change S.right.card = roster.card - k at hRight
  have hSome (i : Agent n) (hi : i ∈ S.left ∨ i ∈ S.right) : i ∈ roster := by
    rw [← hUnion]; exact Finset.mem_union.mpr hi
  obtain ⟨j, hj, hxj⟩ := hRank.1
  change S.atPoint = A.1 j at hxj
  have hx : S.atPoint ∈ Icc I.1 I.2.1 := hxj ▸ (hMark j (hSome j (Or.inl hj))).1
  have hKnown : BoundaryKnown A.2 S.atPoint := hxj ▸ (hMark j (hSome j (Or.inl hj))).2.2
  let L := (Fallback.splitInterval I S.atPoint).1
  let R := (Fallback.splitInterval I S.atPoint).2
  obtain ⟨massL, massR⟩ := Fallback.rankedSplit_masses kind ((fun i => (profile i).toCakeMeasure)) I
    S.left S.right A.1 S.atPoint ordered hk hkm
    (fun i hi => (hMark i (hSome i hi)).2.1) hRank
  dsimp only
  rw [splitForCompletion, IntervalProgram.run_bind]
  simp only [IntervalProgram.run]
  change PrefixTrace profile history A.2 ∧ S.atPoint ∈ Icc I.1 I.2.1 ∧
      BoundaryKnown A.2 S.atPoint ∧ Disjoint S.left S.right ∧ S.left ∪ S.right = roster ∧
      S.left.card = k ∧ S.right.card = roster.card - k ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨hTrace, hx, hKnown, hDisj, hUnion, hLeft, hRight, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hLeft]
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    have main := massL i hi
    have eq := divide_fraction_eq (((profile i).toCakeMeasure).measure.real I.points) (hk.trans hkm) hk
    cases kind with
    | cake =>
      exact eq ▸ (div_le_div_of_nonneg_right main hp.le)
    | burntCake =>
      exact eq ▸ (div_le_div_of_nonneg_right main hp.le)
  · intro i hi
    rw [hRight]
    have hpos : 0 < roster.card - k := by omega
    have hp : (0 : ℝ) < (roster.card - k : ℕ) := by exact_mod_cast hpos
    have main := massR i hi
    have eq := divide_fraction_eq (((profile i).toCakeMeasure).measure.real I.points) (hk.trans hkm) hpos
    cases kind with
    | cake =>
      exact eq ▸ (div_le_div_of_nonneg_right main hp.le)
    | burntCake =>
      exact eq ▸ (div_le_div_of_nonneg_right main hp.le)
  · simpa [Q, A, hLen] using hC
  · simpa [Q, A, hLen, Nat.mul_comm] using hE

theorem RepresentedBounds.preserve {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {h g : RobertsonWebb.History (Agent n)} {D : Division n} (marks : RepresentedBounds h D)
    (trace : PrefixTrace profile h g) : RepresentedBounds g D := by
  intro j
  exact ⟨(marks j).1, trace.preservesKnown (marks j).2.1,
    trace.preservesKnown (marks j).2.2⟩

theorem RepresentedBounds.append {n : ℕ} {h : RobertsonWebb.History (Agent n)} {D E : Division n}
    (left : RepresentedBounds h D) (right : RepresentedBounds h E) :
    RepresentedBounds h (Concatenation.append D E) := by
  intro j
  change Fin (D.1 + E.1) at j
  induction j using Fin.addCases with
  | left z => simpa [Concatenation.append] using left z
  | right z => simpa [Concatenation.append] using right z

theorem LocalDivision.append_piece_left {n : ℕ} {group : Finset (Agent n)}
    {I : Interval} {D E : Division n} (e : LocalDivision group I E)
    {i : Agent n} (hi : i ∉ group) : (Concatenation.append D E).piece i = D.piece i := by
  rw [FairDivision.Cake.LocalDivision.append_piece, FairDivision.Cake.LocalDivision.piece_empty_off_roster e hi, union_empty]

theorem LocalDivision.append_piece_right {n : ℕ} {group : Finset (Agent n)}
    {I : Interval} {D E : Division n} (d : LocalDivision group I D)
    {i : Agent n} (hi : i ∉ group) : (Concatenation.append D E).piece i = E.piece i := by
  rw [FairDivision.Cake.LocalDivision.append_piece, FairDivision.Cake.LocalDivision.piece_empty_off_roster d hi, empty_union]

private theorem meets_refl (kind : Kind) (x : ℝ) : Fallback.Meets kind x x := by
  cases kind <;> exact le_rfl

theorem meets_trans {kind : Kind} {a b c : ℝ}
    (ab : Fallback.Meets kind a b) (bc : Fallback.Meets kind b c) :
    Fallback.Meets kind a c := by
  cases kind
  · exact le_trans ab bc
  · exact le_trans bc ab

private def LocalResult {n : ℕ} (kind : Kind) (group : Finset (Agent n)) (I : Interval)
    (depth : ℕ) (tree : IntervalProgram n (Division n)) : Prop :=
  ∀ (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : RobertsonWebb.History (Agent n)),
    I.1 ≤ I.2.1 → BoundaryKnown h I.1 → BoundaryKnown h I.2.1 →
    let result := tree.run oracle h
    PrefixTrace profile h result.2 ∧
    LocalDivision group I result.1 ∧ RepresentedBounds result.2 result.1 ∧
    result.1.1 ≤ group.card ∧ LocalShares kind profile group I result.1 ∧
    AddedCuts h result.2 ≤ group.card * depth ∧
    AddedEvals h result.2 ≤ 4 * group.card * depth

private theorem local_result_single {n : ℕ} (kind : Kind) (i : Agent n)
    (I : Interval) (depth : ℕ) :
    LocalResult kind {i} I depth (.done (FairDivision.Cake.LocalDivision.singleton i I)) := by
  intro profile oracle legal h ordered knownL knownR
  simp only [IntervalProgram.run]
  refine ⟨PrefixTrace.nil _, FairDivision.Cake.LocalDivision.singleton_spec i I, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨ordered, knownL, knownR⟩
  · simp [FairDivision.Cake.LocalDivision.singleton]
  · intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    simpa using meets_refl kind (((fun i => (profile i).toCakeMeasure) j).measure.real I.points)
  · simp [AddedCuts]
  · simp [AddedEvals]

private theorem local_completion_depth (kind : Kind) {n : ℕ} (depth : ℕ)
    (group : Finset (Agent n)) (I : Interval)
    (nonempty : group.Nonempty) (fits : group.card ≤ 2 ^ depth) :
    ∃ tree : IntervalProgram n (Division n), LocalResult kind group I depth tree := by
  classical
  induction depth generalizing group I with
  | zero =>
    have card : group.card = 1 := by
      have pos := Finset.card_pos.mpr nonempty
      norm_num at fits
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp card
    exact ⟨_, local_result_single kind i I 0⟩
  | succ depth IH =>
    by_cases large : 2 ≤ group.card
    · let takeChild (child : Finset (Agent n)) (span : Interval) :
          IntervalProgram n (Division n) :=
        if h : child.Nonempty ∧ child.card ≤ 2 ^ depth then
          Classical.choose (IH child span h.1 h.2)
        else .done (FairDivision.Cake.LocalDivision.singleton (nonempty.choose) span)
      have takeChild_spec (child : Finset (Agent n)) (span : Interval)
          (h : child.Nonempty ∧ child.card ≤ 2 ^ depth) :
          LocalResult kind child span depth (takeChild child span) := by
        simpa only [takeChild, dite_eq_left h] using Classical.choose_spec (IH child span h.1 h.2)
      let tree := (splitForCompletion kind group large I).bind fun s =>
        (takeChild s.left (Fallback.splitInterval I s.atPoint).1).bind fun d =>
          (takeChild s.right (Fallback.splitInterval I s.atPoint).2).bind fun e =>
            .done (Concatenation.append d e)
      refine ⟨tree, ?_⟩
      intro profile oracle legal h ordered knownL knownR
      let A := (splitForCompletion kind group large I).run oracle h
      let S := A.1
      let L := (Fallback.splitInterval I S.atPoint).1
      let R := (Fallback.splitInterval I S.atPoint).2
      obtain ⟨traceA, hx, mark, sep, together, cardL, cardR, potL, potR, cutsA, evalsA⟩ :=
        splitForCompletion_spec kind group large I profile oracle legal h ordered knownL knownR
      change PrefixTrace profile h A.2 at traceA
      change S.atPoint ∈ Icc I.1 I.2.1 at hx
      change BoundaryKnown A.2 S.atPoint at mark
      change Disjoint S.left S.right at sep
      change S.left ∪ S.right = group at together
      change S.left.card = group.card / 2 at cardL
      change S.right.card = group.card - group.card / 2 at cardR
      obtain ⟨positiveL, positiveR, fitsL, fitsR⟩ := Fallback.halfRosterFits large fits
      have okL : S.left.Nonempty ∧ S.left.card ≤ 2 ^ depth := by
        rw [← Finset.card_pos, cardL]
        exact ⟨positiveL, fitsL⟩
      have okR : S.right.Nonempty ∧ S.right.card ≤ 2 ^ depth := by
        rw [← Finset.card_pos, cardR]
        exact ⟨positiveR, fitsR⟩
      let B := (takeChild S.left L).run oracle A.2
      obtain ⟨traceB, divB, repB, entriesB, shareB, cutsB, evalsB⟩ :=
        takeChild_spec S.left L okL profile oracle legal A.2 hx.1
          (traceA.preservesKnown knownL) mark
      let C := (takeChild S.right R).run oracle B.2
      obtain ⟨traceC, divC, repC, entriesC, shareC, cutsC, evalsC⟩ :=
        takeChild_spec S.right R okR profile oracle legal B.2 hx.2
          (traceB.preservesKnown mark) ((traceA.trans traceB).preservesKnown knownR)
      have trace := (traceA.trans traceB).trans traceC
      obtain ⟨spanSep, spanCover, _, _⟩ := Fallback.splitInterval_spec I S.atPoint hx
      have divided : LocalDivision group I (Concatenation.append B.1 C.1) :=
        together ▸ FairDivision.Cake.LocalDivision.append divB divC sep spanSep spanCover
      have marked : RepresentedBounds C.2 (Concatenation.append B.1 C.1) :=
        (RepresentedBounds.preserve repB traceC).append repC
      have hc : S.left.card + S.right.card = group.card := by omega
      have entry : (Concatenation.append B.1 C.1).1 ≤ group.card := by
        change B.1.1 + C.1.1 ≤ group.card
        change B.1.1 ≤ S.left.card at entriesB
        change C.1.1 ≤ S.right.card at entriesC
        omega
      have shares : LocalShares kind profile group I (Concatenation.append B.1 C.1) := by
        intro i member
        rw [← together, Finset.mem_union] at member
        rcases member with member | member
        · rw [LocalDivision.append_piece_left divC (Finset.disjoint_left.mp sep member)]
          exact meets_trans (potL i member) (shareB i member)
        · rw [LocalDivision.append_piece_right divB (Finset.disjoint_right.mp sep member)]
          exact meets_trans (potR i member) (shareC i member)
      have cut : AddedCuts h C.2 ≤ group.card * (depth + 1) := by
        rw [PrefixTrace.addedCuts_trans (traceA.trans traceB) traceC,
          PrefixTrace.addedCuts_trans traceA traceB, Nat.mul_succ]
        have hsum := add_le_add (add_le_add cutsA cutsB) cutsC
        have heq : group.card + S.left.card * depth + S.right.card * depth =
            group.card * depth + group.card := by
          rw [add_assoc, ← Nat.add_mul, hc, add_comm]
        exact hsum.trans_eq heq
      have ev : AddedEvals h C.2 ≤ 4 * group.card * (depth + 1) := by
        rw [PrefixTrace.addedEvals_trans (traceA.trans traceB) traceC,
          PrefixTrace.addedEvals_trans traceA traceB, Nat.mul_succ]
        have hsum := add_le_add (add_le_add evalsA evalsB) evalsC
        have heq : 4 * group.card + 4 * S.left.card * depth + 4 * S.right.card * depth =
            4 * group.card * depth + 4 * group.card := by
          rw [add_assoc, ← Nat.add_mul, ← Nat.mul_add, hc, add_comm]
        exact hsum.trans_eq heq
      dsimp only
      rw [show tree.run oracle h = (Concatenation.append B.1 C.1, C.2) by
        simp only [tree, IntervalProgram.run_bind, IntervalProgram.run, A, S, B, C, L, R]]
      exact ⟨trace, divided, marked, entry, shares, cut, ev⟩
    · have card : group.card = 1 := by
        have pos := Finset.card_pos.mpr nonempty
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp card
      exact ⟨_, local_result_single kind i I (depth + 1)⟩

theorem exists_local_completion (kind : Kind) {n : ℕ} (group : Finset (Agent n))
    (I : Interval) (nonempty : group.Nonempty) :
    ∃ tree : IntervalProgram n (Division n), ∀
      (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
      (legal : oracle.Valid profile) (h : RobertsonWebb.History (Agent n)),
      I.1 ≤ I.2.1 → BoundaryKnown h I.1 → BoundaryKnown h I.2.1 →
      let result := tree.run oracle h
      PrefixTrace profile h result.2 ∧
      LocalDivision group I result.1 ∧ RepresentedBounds result.2 result.1 ∧
      result.1.1 ≤ group.card ∧ LocalShares kind profile group I result.1 ∧
      AddedCuts h result.2 ≤ group.card * Nat.clog 2 group.card ∧
      AddedEvals h result.2 ≤ 4 * group.card * Nat.clog 2 group.card := by
  exact local_completion_depth kind (Nat.clog 2 group.card) group I nonempty
    (Nat.le_pow_clog (by norm_num) _)

end FairDivision.Cake
