import CutEvalTradeoff.Statements
import FairDivision.Cake.Algorithms.PrefixMarks
import CutEvalTradeoff.Upper.IntervalProgramReplay
import FairDivision.Cake.Geometry.FiniteSorting

/-! Reserved-agent median marks and burnt-cake routing. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper

open FairDivision.Cake MeasureTheory Set

/-- The burnt-case routing rule chooses the first rank whose cost fraction is
at most its one-based rank divided by one less than the roster size. -/
theorem routingAtPoint {n : ℕ} (roster : Finset (Agent n)) (mass left : Agent n → ℝ)
    (T : ℝ) (hn : 2 ≤ roster.card)
    (hf : ∀ i ∈ roster, 0 ≤ left i ∧ left i ≤ mass i ∧ mass i ≤ (roster.card : ℝ) * T) :
    ∃ L R : Finset (Agent n),
      Disjoint L R ∧ L ∪ R = roster ∧ L.Nonempty ∧ R.Nonempty ∧
      (∀ i ∈ L, left i ≤ (L.card : ℝ) * ((roster.card : ℝ) * T / (roster.card - 1 : ℕ))) ∧
      ∀ i ∈ R, mass i - left i ≤ (R.card : ℝ) * ((roster.card : ℝ) * T / (roster.card - 1 : ℕ)) := by
  classical
  let label := roster.orderEmbOfFin rfl
  let fraction (i : Agent n) := if mass i = 0 then 0 else left i / mass i
  have fraction_nonneg (i : Agent n) (hi : i ∈ roster) : 0 ≤ fraction i := by
    obtain ⟨hleft, hmass, _⟩ := hf i hi
    exact ite_nonneg le_rfl (div_nonneg hleft (hleft.trans hmass))
  have fraction_le_one (i : Agent n) (hi : i ∈ roster) : fraction i ≤ 1 := by
    obtain ⟨hleft, hmass, _⟩ := hf i hi
    by_cases hz : mass i = 0
    · simp [fraction, hz]
    · simpa [fraction, hz] using (div_le_one (lt_of_le_of_ne (hleft.trans hmass) (Ne.symm hz))).2 hmass
  have fraction_mass (i : Agent n) (hi : i ∈ roster) : fraction i * mass i = left i := by
    by_cases hz : mass i = 0
    · have hz' : left i = 0 := le_antisymm ((hf i hi).2.1.trans_eq hz) (hf i hi).1
      simp [hz, hz']
    · simp [fraction, hz]
  let scores (r : Fin roster.card) : ℝ := fraction (label r)
  let perm := FiniteSorting.sortSlots scores label.toEmbedding
  let atRank := perm.toEmbedding.trans label.toEmbedding
  have hlabel (r : Fin roster.card) : atRank r ∈ roster :=
    roster.orderEmbOfFin_mem rfl _
  have heach (i : Agent n) (hi : i ∈ roster) : ∃ r, atRank r = i := by
    have hex : i ∈ Set.range label := (roster.range_orderEmbOfFin rfl).symm ▸ hi
    obtain ⟨r, hr⟩ := hex
    exact ⟨perm.symm r, by change label (perm (perm.symm r)) = i; simp [hr]⟩
  have hmono : Monotone (fraction ∘ atRank) := FiniteSorting.sortSlots_cost_mono scores _
  let denom : ℝ := (roster.card - 1 : ℕ)
  have hdenom : 0 < denom := by dsimp [denom]; exact_mod_cast (by omega : 0 < roster.card - 1)
  let qualifies (r : Fin roster.card) : Prop :=
    (r.val + 1) < roster.card ∧ fraction (atRank r) ≤ ((r.val : ℝ) + 1) / denom
  let eligible : Finset (Fin roster.card) := Finset.univ.filter qualifies
  have heligible : eligible.Nonempty := by
    let r : Fin roster.card := ⟨roster.card - 2, by omega⟩
    have he : r.val + 1 = roster.card - 1 := by dsimp [r]; omega
    have he' : (r.val : ℝ) + 1 = denom := by
      rw [← Nat.cast_add_one]
      exact congrArg (fun x : ℕ => (x : ℝ)) he
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨by omega, by rw [he', div_self hdenom.ne']; exact fraction_le_one _ (hlabel _)⟩
  let pivot := eligible.min' heligible
  have hp := (Finset.mem_filter.mp (Finset.min'_mem eligible heligible)).2
  let L := (Finset.Iic pivot).map atRank
  let R := (Finset.Ioi pivot).map atRank
  have hL : L.card = pivot.val + 1 := by simp [L, Fin.card_Iic]
  have hR : R.card = roster.card - 1 - pivot.val := by simp [R, Fin.card_Ioi]
  have hRdenom : (R.card : ℝ) = denom - pivot.val := by
    rw [hR, Nat.cast_sub (by omega)]
  have hposL : L.Nonempty := Finset.card_pos.mp (by omega)
  have hposR : R.Nonempty := Finset.card_pos.mp (by have := hp.1; omega)
  have hdisjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hj
    have := atRank.injective hab
    exact (not_lt_of_ge (Finset.mem_Iic.mp ha)) (this ▸ Finset.mem_Ioi.mp hb)
  have hunion : L ∪ R = roster := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with hi | hi
      all_goals obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi; exact hlabel r
    · intro hi
      obtain ⟨r, rfl⟩ := heach _ hi
      rcases le_or_gt r pivot with hr | hr
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r, Finset.mem_Iic.mpr hr, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨r, Finset.mem_Ioi.mpr hr, rfl⟩)
  have hbound (i : Agent n) (hi : i ∈ roster) (g : ℝ) (size : ℕ)
      (hg : g ≤ (size : ℝ) / denom) :
      g * mass i ≤ (size : ℝ) * ((roster.card : ℝ) * T / denom) := by
    have hnonneg := (hf i hi).1.trans (hf i hi).2.1
    calc
      g * mass i ≤ ((size : ℝ) / denom) * mass i :=
        mul_le_mul_of_nonneg_right hg hnonneg
      _ ≤ ((size : ℝ) / denom) * ((roster.card : ℝ) * T) :=
        mul_le_mul_of_nonneg_left (hf i hi).2.2 (by positivity)
      _ = (size : ℝ) * ((roster.card : ℝ) * T / denom) := by ring
  refine ⟨L, R, hdisjoint, hunion, hposL, hposR, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    rw [← fraction_mass _ (hlabel r)]
    apply hbound _ (hlabel r)
    rw [hL, Nat.cast_add, Nat.cast_one]
    exact (hmono (Finset.mem_Iic.mp hr)).trans hp.2
  · intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    rw [← fraction_mass _ (hlabel r), ← one_sub_mul]
    apply hbound _ (hlabel r)
    rw [hRdenom, sub_div, div_self hdenom.ne']
    apply sub_le_sub_left
    by_cases hz : pivot.val = 0
    · rw [hz, Nat.cast_zero, zero_div]
      exact fraction_nonneg _ (hlabel r)
    let prev : Fin roster.card := ⟨pivot.val - 1, by have := pivot.isLt; omega⟩
    have hprev : prev < pivot := by change pivot.val - 1 < pivot.val; omega
    have hp_not : ¬ qualifies prev := fun he =>
      (not_le.mpr hprev) (Finset.min'_le eligible _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    have hprev_le : prev.val + 1 < roster.card := by
      change pivot.val - 1 + 1 < roster.card
      have := pivot.isLt
      omega
    have hfprev := lt_of_not_ge (fun he => hp_not ⟨hprev_le, he⟩)
    have hcast : ((prev.val : ℝ) + 1) = pivot.val := by
      exact_mod_cast (by change pivot.val - 1 + 1 = pivot.val; omega : prev.val + 1 = pivot.val)
    rw [hcast] at hfprev
    exact hfprev.le.trans (hmono (hprev.le.trans (Finset.mem_Ioi.mp hr).le))

/-- Reservation marks with total weight on each weak side at least half. -/
theorem weightedMedian {n : ℕ} (roster : Finset (Agent n)) (marks weight : Agent n → ℝ)
    (hpos : 0 < ∑ i ∈ roster, weight i) :
    ∃ i ∈ roster,
      (∑ j ∈ roster.filter (fun j => marks j ≤ marks i), weight j) ≥
        (∑ j ∈ roster, weight j) / 2 ∧
      (∑ j ∈ roster.filter (fun j => marks i ≤ marks j), weight j) ≥
        (∑ j ∈ roster, weight j) / 2 := by
  classical
  let total := ∑ i ∈ roster, weight i
  let cumulative (x : ℝ) := ∑ i ∈ roster.filter (fun i => marks i ≤ x), weight i
  let positions := roster.image marks
  have hpositions : positions.Nonempty := by
    apply Finset.Nonempty.image
    by_contra! h
    simp [h] at hpos
  let good := positions.filter (fun x => total / 2 ≤ cumulative x)
  have hgood : good.Nonempty := by
    let largest := positions.max' hpositions
    have hmem := Finset.max'_mem positions hpositions
    have hall : roster.filter (fun i => marks i ≤ largest) = roster := by
      apply Finset.filter_eq_self.mpr
      intro i hi
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hi)
    refine ⟨largest, Finset.mem_filter.mpr ⟨hmem, ?_⟩⟩
    dsimp [cumulative]
    rw [hall]
    change total / 2 ≤ total
    linarith
  let cut := good.min' hgood
  obtain ⟨hmark, hleft⟩ := Finset.mem_filter.mp (Finset.min'_mem good hgood)
  obtain ⟨i, hi, hicut⟩ := Finset.mem_image.mp hmark
  have hbefore : (∑ j ∈ roster.filter (fun j => marks j < cut), weight j) ≤ total / 2 := by
    let before := positions.filter (fun x => x < cut)
    by_cases hbefore : before.Nonempty
    · let last := before.max' hbefore
      have hlast := Finset.mem_filter.mp (Finset.max'_mem before hbefore)
      have hin : roster.filter (fun i => marks i < cut) = roster.filter (fun i => marks i ≤ last) := by
        ext j
        simp only [Finset.mem_filter]
        refine and_congr_right (fun hj => ⟨?_, ?_⟩)
        · intro hc
          exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hj, hc⟩)
        · exact fun hl => hl.trans_lt hlast.2
      rw [hin]
      apply le_of_lt
      apply lt_of_not_ge
      intro hc
      have hm : last ∈ good := Finset.mem_filter.mpr ⟨hlast.1, hc⟩
      exact (not_le_of_gt hlast.2) (Finset.min'_le good last hm)
    · have he : roster.filter (fun i => marks i < cut) = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro H
        obtain ⟨j, hj⟩ := H
        obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
        exact hbefore ⟨marks j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hj, hj'⟩⟩
      rw [he, Finset.sum_empty]
      exact div_nonneg hpos.le (by norm_num)
  have hsum :
      (∑ j ∈ roster.filter (fun j => marks j < cut), weight j) +
      (∑ j ∈ roster.filter (fun j => cut ≤ marks j), weight j) = total := by
    simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not roster (fun j => marks j < cut) weight
  refine ⟨i, hi, ?_, ?_⟩
  · rw [hicut]
    exact hleft
  · rw [hicut]
    linarith

private theorem sum_reduced_cost {α : Type*} (roster favored : Finset α) (parent child : α → ℝ)
    (hSub : favored ⊆ roster) (hChild : ∀ i ∈ roster, child i ≤ parent i)
    (hHalf : ∀ i ∈ favored, child i ≤ parent i / 2)
    (hWeight : (∑ i ∈ favored, parent i) ≥ (∑ i ∈ roster, parent i) / 2) :
    (∑ i ∈ roster, child i) ≤ 3 / 4 * ∑ i ∈ roster, parent i := by
  classical
  let others := roster \ favored
  have hUn : favored ∪ others = roster := Finset.union_sdiff_of_subset hSub
  have hDisj : Disjoint favored others := Finset.disjoint_sdiff
  have hUpper : (∑ i ∈ favored, child i) ≤ (∑ i ∈ favored, parent i) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hHalf
  have hRest : (∑ i ∈ others, child i) ≤ ∑ i ∈ others, parent i :=
    Finset.sum_le_sum fun i hi => hChild i ((Finset.mem_sdiff.mp hi).1)
  have hPart (f : α → ℝ) :
      (∑ i ∈ favored, f i) + ∑ i ∈ others, f i = ∑ i ∈ roster, f i := by
    rw [← Finset.sum_union hDisj, hUn]
  linarith only [hUpper, hRest, hWeight, hPart parent, hPart child]

/-- A child interval pays at most three quarters of the total reserved cost. -/
theorem halving_reserved_cost {n : ℕ} (profile : NormalizedProfile n)
    (reserved : Finset (Agent n)) (I : Interval) (marks : Agent n → Point) (x : Point)
    (hx : x ∈ Icc I.1 I.2.1)
    (hMarks : ∀ j ∈ reserved, marks j ∈ Icc I.1 I.2.1 ∧
      (profile j).value I.1 (marks j) = (profile j).value I.1 I.2.1 / 2)
    (hLeft : (∑ j ∈ reserved.filter (fun j => marks j ≤ x), (profile j).value I.1 I.2.1) ≥
      (∑ j ∈ reserved, (profile j).value I.1 I.2.1) / 2)
    (hRight : (∑ j ∈ reserved.filter (fun j => x ≤ marks j), (profile j).value I.1 I.2.1) ≥
      (∑ j ∈ reserved, (profile j).value I.1 I.2.1) / 2) :
    (∑ j ∈ reserved, (profile j).value I.1 x) ≤ 3 / 4 *
      (∑ j ∈ reserved, (profile j).value I.1 I.2.1) ∧
    (∑ j ∈ reserved, (profile j).value x I.2.1) ≤ 3 / 4 *
      (∑ j ∈ reserved, (profile j).value I.1 I.2.1) := by
  classical
  let parent (j : Agent n) := (profile j).value I.1 I.2.1
  constructor
  · let favored := reserved.filter fun j => x ≤ marks j
    let child (j : Agent n) := (profile j).value I.1 x
    apply sum_reduced_cost reserved favored parent child (Finset.filter_subset _ _) _ _ hRight
    · intro j _
      exact (profile j).value_mono le_rfl hx.2
    · intro j hj
      obtain ⟨hr, hxj⟩ := Finset.mem_filter.mp hj
      have hl := (profile j).value_mono (innerLeft := I.1) le_rfl hxj
      rw [(hMarks j hr).2] at hl
      exact hl
  · let favored := reserved.filter fun j => marks j ≤ x
    let child (j : Agent n) := (profile j).value x I.2.1
    apply sum_reduced_cost reserved favored parent child (Finset.filter_subset _ _) _ _ hLeft
    · intro j _
      exact (profile j).value_mono hx.1 le_rfl
    · intro j hj
      obtain ⟨hr, hjx⟩ := Finset.mem_filter.mp hj
      have hr' := hMarks j hr
      have hAdd := (profile j).value_add hr'.1.1 hr'.1.2
      have hBound := (profile j).value_mono (innerRight := I.2.1) hjx le_rfl
      change child j ≤ parent j / 2
      dsimp [child, parent]
      linarith only [hAdd, hBound, hr'.2]

/-- Reserve weight of a physical span. -/
def reserveCost {n : ℕ} (profile : NormalizedProfile n) (reserved : Finset (Agent n))
    (I : Interval) : ℝ :=
  ∑ j ∈ reserved, (profile j).value I.1 I.2.1

private def readMasses {n : ℕ} (agents : Finset (Agent n)) (I : Interval) :
    IntervalProgram n (Agent n → ℝ) :=
  IntervalProgram.queryAgents (fun j => readInterval j I) (agents.sort (· ≤ ·)) (fun _ => 0)

private def readHalves {n : ℕ} (agents : Finset (Agent n)) (I : Interval) :
    IntervalProgram n (Agent n → Point) :=
  IntervalProgram.queryAgents (fun j => halfMark j I) (agents.sort (· ≤ ·)) (fun _ => I.1)

private def queryBeforeAfter {n : ℕ} (i : Agent n) (I : Interval) (x : Point) :
    IntervalProgram n (ℝ × ℝ) :=
  (readInterval i I).bind fun total =>
    (readInterval i (Fallback.splitInterval I x).1).bind fun left => .done (total, left)

private def CompatibleRoutingData {n : ℕ} (routed : Finset (Agent n))
    (data : Agent n → ℝ × ℝ) (allowance : ℝ) : Prop :=
  ∀ i ∈ routed, 0 ≤ (data i).2 ∧ (data i).2 ≤ (data i).1 ∧
    (data i).1 ≤ (routed.card : ℝ) * allowance

private def RoutedSplit {n : ℕ} (routed : Finset (Agent n)) (data : Agent n → ℝ × ℝ)
    (allowance : ℝ) (L R : Finset (Agent n)) : Prop :=
  Disjoint L R ∧ L ∪ R = routed ∧ L.Nonempty ∧ R.Nonempty ∧
    (∀ i ∈ L, (data i).2 ≤ (L.card : ℝ) *
      ((routed.card : ℝ) * allowance / (routed.card - 1 : ℕ))) ∧
    ∀ i ∈ R, (data i).1 - (data i).2 ≤ (R.card : ℝ) *
      ((routed.card : ℝ) * allowance / (routed.card - 1 : ℕ))

private theorem routedSplit_exists {n : ℕ} (routed : Finset (Agent n))
    (data : Agent n → ℝ × ℝ) (allowance : ℝ) (hr : 2 ≤ routed.card)
    (h : CompatibleRoutingData routed data allowance) :
    ∃ groups : Finset (Agent n) × Finset (Agent n),
      RoutedSplit routed data allowance groups.1 groups.2 := by
  obtain ⟨L, R, hL, hR, hn, hm, hl, hr⟩ :=
    routingAtPoint routed (fun i => (data i).1) (fun i => (data i).2) allowance hr h
  exact ⟨(L, R), hL, hR, hn, hm, hl, hr⟩

/-- A positive reserve weight produces a routed split at an observed median
mark. A zero reserve weight leaves the current cell available for assignment. -/
def routeAtMedian {n : ℕ} (reserved routed : Finset (Agent n)) (I : Interval)
    (allowance : ℝ) (hRouted : 2 ≤ routed.card) : IntervalProgram n (Option (HalfSplit n)) := by
  classical
  exact (readMasses reserved I).bind fun masses =>
    if hW : 0 < ∑ j ∈ reserved, masses j then
      (readHalves reserved I).bind fun marks =>
        let median := Classical.choose (weightedMedian reserved (fun j => (marks j).val) masses hW)
        let x := marks median
        (IntervalProgram.queryAgents (fun i => queryBeforeAfter i I x)
          (routed.sort (· ≤ ·)) (fun _ => (0, 0))).bind fun data =>
            if h : CompatibleRoutingData routed data allowance then
              let groups := Classical.choose (routedSplit_exists routed data allowance hRouted h)
              .done (some ⟨groups.1, groups.2, x⟩)
            else .done none
    else .done none

private theorem readMasses_spec {n : ℕ} (roster : Finset (Agent n)) (I : Interval)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : DetHistory n) (ordered : I.1 ≤ I.2.1)
    (knownL : BoundaryKnown h I.1) (knownR : BoundaryKnown h I.2.1) :
    let result := (readMasses roster I).run oracle h
    PrefixTrace profile h result.2 ∧
      (∀ i ∈ roster, result.1 i = (profile i).value I.1 I.2.1) ∧
      AddedCuts h result.2 ≤ 0 ∧ AddedEvals h result.2 ≤ 2 * roster.card := by
  let agents := roster.sort (· ≤ ·)
  let ready (h : DetHistory n) := BoundaryKnown h I.1 ∧ BoundaryKnown h I.2.1
  let check (i : Agent n) (v : ℝ) (_ : DetHistory n) := v = (profile i).value I.1 I.2.1
  have hQuery (i : Agent n) (_ : i ∈ agents) (g : DetHistory n) (hr : ready g) :
      let result := (readInterval i I).run oracle g
      PrefixTrace profile g result.2 ∧ check i result.1 result.2 ∧
        AddedCuts g result.2 ≤ 0 ∧ AddedEvals g result.2 ≤ 2 := by
    obtain ⟨hp, hv, hc, he⟩ := readInterval_spec i I profile oracle legal g ordered hr.1 hr.2
    exact ⟨hp, hv, hc.le, he.le⟩
  obtain ⟨ht, hv, _, hc, he⟩ := IntervalProgram.queryAgents_spec oracle
    (fun i => readInterval i I) check 0 2 agents ready
    (fun _ _ htrace hr => ⟨htrace.preservesKnown hr.1, htrace.preservesKnown hr.2⟩)
    (fun _ _ _ _ _ hf => hf) hQuery (fun _ => 0) h ⟨knownL, knownR⟩
  refine ⟨ht, fun i hi => hv i (by simpa [agents] using hi), ?_, ?_⟩
  · simpa [readMasses, agents] using hc
  · simpa [readMasses, agents, Nat.mul_comm] using he

private theorem readHalves_spec {n : ℕ} (roster : Finset (Agent n)) (I : Interval)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : DetHistory n) (ordered : I.1 ≤ I.2.1)
    (knownL : BoundaryKnown h I.1) (knownR : BoundaryKnown h I.2.1) :
    let result := (readHalves roster I).run oracle h
    PrefixTrace profile h result.2 ∧
      (∀ i ∈ roster, result.1 i ∈ Icc I.1 I.2.1 ∧
        (profile i).value I.1 (result.1 i) = (profile i).value I.1 I.2.1 / 2 ∧
        BoundaryKnown result.2 (result.1 i)) ∧
      AddedCuts h result.2 ≤ roster.card ∧ AddedEvals h result.2 ≤ 4 * roster.card := by
  let agents := roster.sort (· ≤ ·)
  let ready (h : DetHistory n) := BoundaryKnown h I.1 ∧ BoundaryKnown h I.2.1
  let check (i : Agent n) (mark : Point) (h : DetHistory n) :=
    mark ∈ Icc I.1 I.2.1 ∧ (profile i).value I.1 mark = (profile i).value I.1 I.2.1 / 2 ∧
      BoundaryKnown h mark
  have hQuery (i : Agent n) (_ : i ∈ agents) (g : DetHistory n) (hr : ready g) :
      let result := (halfMark i I).run oracle g
      PrefixTrace profile g result.2 ∧ check i result.1 result.2 ∧
        AddedCuts g result.2 ≤ 1 ∧ AddedEvals g result.2 ≤ 4 := by
    obtain ⟨hp, ha, hv, hk, hc, he⟩ := halfMark_spec i I profile oracle legal g ordered hr.1 hr.2
    exact ⟨hp, ⟨ha, hv, hk⟩, hc, he⟩
  obtain ⟨ht, hv, _, hc, he⟩ := IntervalProgram.queryAgents_spec oracle
    (fun i => halfMark i I) check 1 4 agents ready
    (fun _ _ htrace hr => ⟨htrace.preservesKnown hr.1, htrace.preservesKnown hr.2⟩)
    (fun _ _ _ _ htrace hf => ⟨hf.1, hf.2.1, htrace.preservesKnown hf.2.2⟩)
    hQuery (fun _ => I.1) h ⟨knownL, knownR⟩
  refine ⟨ht, fun i hi => hv i (by simpa [agents] using hi), ?_, ?_⟩
  · simpa [readHalves, agents] using hc
  · simpa [readHalves, agents, Nat.mul_comm] using he

private theorem queryBeforeAfter_spec {n : ℕ} (i : Agent n) (I : Interval) (x : Point)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : DetHistory n) (hx : x ∈ Icc I.1 I.2.1)
    (knownL : BoundaryKnown h I.1) (knownR : BoundaryKnown h I.2.1) (knownX : BoundaryKnown h x) :
    let result := (queryBeforeAfter i I x).run oracle h
    PrefixTrace profile h result.2 ∧
      result.1.1 = (profile i).value I.1 I.2.1 ∧ result.1.2 = (profile i).value I.1 x ∧
      AddedCuts h result.2 ≤ 0 ∧ AddedEvals h result.2 ≤ 4 := by
  let A := (readInterval i I).run oracle h
  obtain ⟨hTrace, hValue, hCuts, hEvals⟩ :=
    readInterval_spec i I profile oracle legal h (hx.1.trans hx.2) knownL knownR
  obtain ⟨hTraceB, hValueB, hCutsB, hEvalsB⟩ := readInterval_spec i
    (Fallback.splitInterval I x).1 profile oracle legal A.2 hx.1
      (hTrace.preservesKnown knownL) (hTrace.preservesKnown knownX)
  dsimp only
  rw [queryBeforeAfter, IntervalProgram.run_bind, IntervalProgram.run_bind]
  simp only [IntervalProgram.run]
  refine ⟨hTrace.trans hTraceB, hValue, hValueB, ?_, ?_⟩
  · rw [hTrace.addedCuts_trans hTraceB, hCuts, hCutsB]
  · rw [hTrace.addedEvals_trans hTraceB, hEvals, hEvalsB]

theorem routeAtMedian_spec {n : ℕ} (reserved routed : Finset (Agent n)) (I : Interval)
    (allowance : ℝ) (hRouted : 2 ≤ routed.card)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : DetHistory n) (ordered : I.1 ≤ I.2.1)
    (knownL : BoundaryKnown h I.1) (knownR : BoundaryKnown h I.2.1)
    (feasible : TargetFeasible .burntCake profile routed I allowance) :
    let result := (routeAtMedian reserved routed I allowance hRouted).run oracle h
    PrefixTrace profile h result.2 ∧ AddedCuts h result.2 ≤ reserved.card ∧
      AddedEvals h result.2 ≤ 6 * reserved.card + 4 * routed.card ∧
      match result.1 with
      | none => reserveCost profile reserved I = 0
      | some out =>
        out.atPoint ∈ Icc I.1 I.2.1 ∧ BoundaryKnown result.2 out.atPoint ∧
        Disjoint out.left out.right ∧ out.left ∪ out.right = routed ∧
        out.left.Nonempty ∧ out.right.Nonempty ∧
        let parts := Fallback.splitInterval I out.atPoint
        let next := (routed.card : ℝ) * allowance / (routed.card - 1 : ℕ)
        TargetFeasible .burntCake profile out.left parts.1 next ∧
        TargetFeasible .burntCake profile out.right parts.2 next ∧
        reserveCost profile reserved parts.1 ≤ 3 / 4 * reserveCost profile reserved I ∧
        reserveCost profile reserved parts.2 ≤ 3 / 4 * reserveCost profile reserved I := by
  classical
  let A := (readMasses reserved I).run oracle h
  obtain ⟨hTrace, hMasses, hCut, hEval⟩ :=
    readMasses_spec reserved I profile oracle legal h ordered knownL knownR
  change PrefixTrace profile h A.2 at hTrace
  change AddedCuts h A.2 ≤ 0 at hCut
  change AddedEvals h A.2 ≤ 2 * reserved.card at hEval
  have hCost :
      (∑ i ∈ reserved, A.1 i) = reserveCost profile reserved I :=
    Finset.sum_congr rfl (fun i hi => hMasses i hi)
  dsimp only
  rw [routeAtMedian, IntervalProgram.run_bind]
  by_cases hW : 0 < ∑ i ∈ reserved, A.1 i
  · rw [dite_eq_left hW, IntervalProgram.run_bind]
    let B := (readHalves reserved I).run oracle A.2
    obtain ⟨hTraceB, hMarks, hCutsB, hEvalsB⟩ :=
      readHalves_spec reserved I profile oracle legal A.2 ordered
        (hTrace.preservesKnown knownL) (hTrace.preservesKnown knownR)
    change PrefixTrace profile A.2 B.2 at hTraceB
    change AddedCuts A.2 B.2 ≤ reserved.card at hCutsB
    change AddedEvals A.2 B.2 ≤ 4 * reserved.card at hEvalsB
    let median := Classical.choose (weightedMedian reserved (fun j => (B.1 j).val) A.1 hW)
    let x := B.1 median
    obtain ⟨hMed, hLeft, hRight⟩ :=
      Classical.choose_spec (weightedMedian reserved (fun j => (B.1 j).val) A.1 hW)
    have hx : x ∈ Icc I.1 I.2.1 := (hMarks median hMed).1
    have hKnownX : BoundaryKnown B.2 x := (hMarks median hMed).2.2
    have hhL : (∑ i ∈ reserved.filter (fun i => B.1 i ≤ x), (profile i).value I.1 I.2.1) ≥
        (∑ i ∈ reserved, (profile i).value I.1 I.2.1) / 2 := by
      have hh := Finset.sum_congr (rfl : reserved.filter (fun i => B.1 i ≤ x) = _)
        (fun i hi => hMasses i (Finset.mem_filter.mp hi).1)
      rw [← hh]
      change (∑ i ∈ reserved.filter (fun i => B.1 i ≤ x), A.1 i) ≥
        reserveCost profile reserved I / 2
      rw [← hCost]
      exact hLeft
    have hhR : (∑ i ∈ reserved.filter (fun i => x ≤ B.1 i), (profile i).value I.1 I.2.1) ≥
        (∑ i ∈ reserved, (profile i).value I.1 I.2.1) / 2 := by
      have hh := Finset.sum_congr (rfl : reserved.filter (fun i => x ≤ B.1 i) = _)
        (fun i hi => hMasses i (Finset.mem_filter.mp hi).1)
      rw [← hh]
      change (∑ i ∈ reserved.filter (fun i => x ≤ B.1 i), A.1 i) ≥
        reserveCost profile reserved I / 2
      rw [← hCost]
      exact hRight
    have hDecay := halving_reserved_cost profile reserved I B.1 x hx
      (fun j hj => ⟨(hMarks j hj).1, (hMarks j hj).2.1⟩) hhL hhR
    let labels := routed.sort (· ≤ ·)
    let start (g : DetHistory n) := BoundaryKnown g I.1 ∧ BoundaryKnown g I.2.1 ∧ BoundaryKnown g x
    let check (i : Agent n) (v : ℝ × ℝ) (_ : DetHistory n) :=
      v.1 = (profile i).value I.1 I.2.1 ∧ v.2 = (profile i).value I.1 x
    let F := (IntervalProgram.queryAgents (fun i => queryBeforeAfter i I x) labels
      (fun _ => (0, 0))).run oracle B.2
    have hQuery (i : Agent n) (_ : i ∈ labels) (g : DetHistory n) (hg : start g) :
        let result := (queryBeforeAfter i I x).run oracle g
        PrefixTrace profile g result.2 ∧ check i result.1 result.2 ∧
          AddedCuts g result.2 ≤ 0 ∧ AddedEvals g result.2 ≤ 4 := by
      obtain ⟨ht, hm, hl, hc, he⟩ :=
        queryBeforeAfter_spec i I x profile oracle legal g hx hg.1 hg.2.1 hg.2.2
      exact ⟨ht, ⟨hm, hl⟩, hc, he⟩
    obtain ⟨hTraceF, hData, _, hCutsF, hEvalsF⟩ := IntervalProgram.queryAgents_spec oracle
      (fun i => queryBeforeAfter i I x) check 0 4 labels start
      (fun _ _ ht hr => ⟨ht.preservesKnown hr.1, ht.preservesKnown hr.2.1, ht.preservesKnown hr.2.2⟩)
      (fun _ _ _ _ _ hc => hc) hQuery (fun _ => (0, 0)) B.2
      ⟨(hTrace.trans hTraceB).preservesKnown knownL, (hTrace.trans hTraceB).preservesKnown knownR, hKnownX⟩
    change PrefixTrace profile B.2 F.2 at hTraceF
    have hCF : AddedCuts B.2 F.2 ≤ 0 := by simpa [labels] using hCutsF
    have hEF : AddedEvals B.2 F.2 ≤ 4 * routed.card := by simpa [labels, Nat.mul_comm] using hEvalsF
    have hData' (i : Agent n) (hi : i ∈ routed) :
        (F.1 i).1 = (profile i).value I.1 I.2.1 ∧ (F.1 i).2 = (profile i).value I.1 x :=
      hData i (by simpa [labels] using hi)
    have hCompatible : CompatibleRoutingData routed F.1 allowance := by
      intro i hi
      rw [(hData' i hi).1, (hData' i hi).2]
      exact ⟨(profile i).value_nonneg _ _, (profile i).value_mono le_rfl hx.2, feasible i hi⟩
    rw [IntervalProgram.run_bind, dite_eq_left hCompatible]
    let child := Classical.choose (routedSplit_exists routed F.1 allowance hRouted hCompatible)
    obtain ⟨hDisj, hCover, hNLeft, hNRight, hSafeL, hSafeR⟩ :=
      Classical.choose_spec (routedSplit_exists routed F.1 allowance hRouted hCompatible)
    let next := (routed.card : ℝ) * allowance / (routed.card - 1 : ℕ)
    let parts := Fallback.splitInterval I x
    change PrefixTrace profile h F.2 ∧ AddedCuts h F.2 ≤ reserved.card ∧
      AddedEvals h F.2 ≤ 6 * reserved.card + 4 * routed.card ∧
      x ∈ Icc I.1 I.2.1 ∧ BoundaryKnown F.2 x ∧ Disjoint child.1 child.2 ∧
      child.1 ∪ child.2 = routed ∧ child.1.Nonempty ∧ child.2.Nonempty ∧
      TargetFeasible .burntCake profile child.1 parts.1 next ∧
      TargetFeasible .burntCake profile child.2 parts.2 next ∧
      reserveCost profile reserved parts.1 ≤ 3 / 4 * reserveCost profile reserved I ∧
      reserveCost profile reserved parts.2 ≤ 3 / 4 * reserveCost profile reserved I
    refine ⟨hTrace.trans (hTraceB.trans hTraceF), ?_, ?_, hx, hTraceF.preservesKnown hKnownX,
      hDisj, hCover, hNLeft, hNRight, ?_, ?_, hDecay.1, hDecay.2⟩
    · rw [hTrace.addedCuts_trans (hTraceB.trans hTraceF), hTraceB.addedCuts_trans hTraceF]
      omega
    · rw [hTrace.addedEvals_trans (hTraceB.trans hTraceF), hTraceB.addedEvals_trans hTraceF]
      omega
    · intro i hi
      have hr : i ∈ routed := hCover ▸ Finset.mem_union_left _ hi
      have hh := hSafeL i hi
      rw [(hData' i hr).2] at hh
      exact hh
    · intro i hi
      have hr : i ∈ routed := hCover ▸ Finset.mem_union_right _ hi
      have hh := hSafeR i hi
      rw [(hData' i hr).1, (hData' i hr).2] at hh
      have ha := (profile i).value_add hx.1 hx.2
      change (profile i).value x I.2.1 ≤ (child.2.card : ℝ) * next
      change (profile i).value I.1 I.2.1 - (profile i).value I.1 x ≤
        (child.2.card : ℝ) * next at hh
      linarith only [hh, ha]
  · rw [dite_eq_right hW]
    change PrefixTrace profile h A.2 ∧ AddedCuts h A.2 ≤ reserved.card ∧
      AddedEvals h A.2 ≤ 6 * reserved.card + 4 * routed.card ∧ reserveCost profile reserved I = 0
    have hNonnegative : 0 ≤ reserveCost profile reserved I :=
      Finset.sum_nonneg fun i _ => (profile i).value_nonneg _ _
    refine ⟨hTrace, hCut.trans (Nat.zero_le _), hEval.trans (by omega), ?_⟩
    exact le_antisymm (hCost ▸ le_of_not_gt hW) hNonnegative


end CutEvalTradeoff.Upper
