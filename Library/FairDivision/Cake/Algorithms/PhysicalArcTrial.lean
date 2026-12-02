import FairDivision.Cake.Geometry.MeasureIntervals
import FairDivision.Cake.Geometry.RankFibers
import FairDivision.Cake.Probability.CircleTrial

/-!
# Physical realization of one circle trial on a local span

Span masses are inputs from earlier evaluations. The trial requests each distinct
interior rank at most once. Seam points use inherited boundaries; only nonempty
physical fragments require an evaluation of the other agent's mass.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.PhysicalArcTrial

open Set MeasureTheory
open scoped Function BigOperators ENNReal
open CircleTrial (TrialSeed arcRanks)

abbrev Span := Point × Point
abbrev Slot := Fin 4

/-- The one-arc branch pads the unused second arc with two coincident endpoints. -/
def lifts (α : ℝ) (u : TrialSeed) : Slot → ℝ :=
  if (u 3).val < 1 / 2 then
    ![(u 0).val, (u 0).val + α, (u 0).val + α, (u 0).val + α]
  else
    let (a, b, c, d) := arcRanks α u
    ![a, b, c, d]

private theorem lifts_spec (α : ℝ) (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed) :
    let r := lifts α u
    0 ≤ r 0 ∧ r 0 ≤ r 1 ∧ r 1 ≤ r 2 ∧ r 2 ≤ r 3 ∧ r 3 < 2 ∧
      r 3 < r 0 + 1 ∧ (r 1 - r 0) + (r 3 - r 2) = α := by
  have ha := (u 0).property
  have ho := CircleTrial.arcRanks_ordered α hα u
  dsimp [arcRanks] at ho
  unfold lifts
  split
  · let x := (u 0).val
    change 0 ≤ x ∧ x ≤ x + α ∧ x + α ≤ x + α ∧ x + α ≤ x + α ∧
      x + α < 2 ∧ x + α < x + 1 ∧ (x + α - x) + (x + α - (x + α)) = α
    exact ⟨ha.1, by dsimp [x]; linarith [hα.1], le_rfl, le_rfl,
      by dsimp [x]; linarith [ha.2, hα.2], by linarith [hα.2], by ring⟩
  · exact ⟨ha.1, ho.1, ho.2.1, ho.2.2.1.le, (show _ + _ + α < (2 : ℝ) from by linarith [ha.2, ho.2.2.2.1]),
      ho.2.2.2.1, ho.2.2.2.2⟩

/-- Choice of period for lifts in `[0,2)`. Rank zero always takes the left seam. -/
def wrap (x : ℝ) : ℝ := if x < 1 then x else x - 1

def ranks (α : ℝ) (u : TrialSeed) (i : Slot) : ℝ := wrap (lifts α u i)

private theorem wrap_range {r : ℝ} (h₀ : 0 ≤ r) (h₂ : r < 2) : wrap r ∈ Ico 0 1 := by
  unfold wrap
  split
  · exact ⟨h₀, by assumption⟩
  · exact ⟨by linarith [le_of_not_gt (show ¬r < 1 by assumption)], by linarith⟩

private theorem turn_wrap (x : ℝ) : CircleTrial.turn (wrap x) = CircleTrial.turn x := by
  unfold wrap
  split
  · rfl
  · change ((x - 1 : ℝ) : CircleTrial.Circle) = (x : CircleTrial.Circle)
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

private theorem lifts_range (α : ℝ) (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed)
    (i : Slot) : lifts α u i ∈ Ico 0 2 := by
  obtain ⟨h0, h01, h12, h23, hthree, _, _⟩ := lifts_spec α hα u
  fin_cases i
  · exact ⟨h0, h01.trans_lt (h12.trans_lt (h23.trans_lt hthree))⟩
  · exact ⟨h0.trans h01, h12.trans_lt (h23.trans_lt hthree)⟩
  · exact ⟨h0.trans (h01.trans h12), h23.trans_lt hthree⟩
  · exact ⟨h0.trans (h01.trans (h12.trans h23)), hthree⟩

/-- Index of the first occurrence of an equal rank. -/
def firstSlot (r : Slot → ℝ) (i : Slot) : Slot :=
  if r 0 = r i then 0 else if r 1 = r i then 1 else if r 2 = r i then 2 else 3

private theorem firstSlot_rank (r : Slot → ℝ) (i : Slot) : r (firstSlot r i) = r i := by
  fin_cases i <;> simp [firstSlot] <;> split_ifs <;> simp_all

private theorem firstSlot_same {r : Slot → ℝ} {i j : Slot} (h : r i = r j) :
    firstSlot r i = firstSlot r j := by simp only [firstSlot, h]

private theorem firstSlot_idem (r : Slot → ℝ) (i : Slot) :
    firstSlot r (firstSlot r i) = firstSlot r i :=
  firstSlot_same (firstSlot_rank r i)

/-- Each of four stages asks only at a new non-seam rank. `mass` is observed. -/
def cutRequest (smaller : Agent 2) (I : Span) (mass α : ℝ) (u : TrialSeed) (i : Slot) :
    CutQuery 2 ⊕ Unit :=
  let r := ranks α u
  if r i = 0 ∨ firstSlot r i ≠ i then .inr () else .inl (smaller, I.1, r i * mass)

/-- Inactive slots may use any placeholder input; none of those inputs is read. -/
def endpoint (I : Span) (α : ℝ) (u : TrialSeed) (reply : Slot → Point) (i : Slot) : Point :=
  let r := ranks α u
  if r i = 0 then I.1 else reply (firstSlot r i)

def LegalReplies (profile : Profile 2) (smaller : Agent 2) (I : Span)
    (mass α : ℝ) (u : TrialSeed) (reply : Slot → Point) : Prop :=
  ∀ i q, cutRequest smaller I mass α u i = .inl q → q.Answers profile (reply i)

/-- Every requested amount is feasible; strict amounts never leave the span. -/
theorem cutRequest_feasible (profile : Profile 2) (smaller : Agent 2) (I : Span)
    {α : ℝ} (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed)
    (hpos : 0 < (profile smaller).eval I.1 I.2) {i : Slot} {q : CutQuery 2}
    (hq : cutRequest smaller I ((profile smaller).eval I.1 I.2) α u i = .inl q) :
    q.Feasible profile := by
  have h := lifts_range α hα u i
  have hr := wrap_range h.1 h.2
  dsimp [cutRequest] at hq
  split at hq
  · contradiction
  · injection hq with heq
    subst q
    exact ⟨mul_nonneg hr.1 hpos.le,
      (mul_le_of_le_one_left hpos.le hr.2.le).trans
        ((profile smaller).monotone_eval_right I.1 le_top)⟩

/-- Every decoded endpoint has the requested prefix value, including inherited seams. -/
theorem endpoint_prefix (profile : Profile 2) (smaller : Agent 2) (I : Span)
    (hI : I.1 ≤ I.2) {α : ℝ} (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed)
    (hpos : 0 < (profile smaller).eval I.1 I.2) (reply : Slot → Point)
    (hlegal : LegalReplies profile smaller I ((profile smaller).eval I.1 I.2) α u reply)
    (i : Slot) :
    endpoint I α u reply i ∈ Icc I.1 I.2 ∧
      (profile smaller).eval I.1 (endpoint I α u reply i) =
        ranks α u i * (profile smaller).eval I.1 I.2 := by
  let r := ranks α u
  by_cases hr : r i = 0
  · simpa [endpoint, r, hr, CakeMeasure.eval_self] using hI
  · let j := firstSlot r i
    have hj : r j = r i := firstSlot_rank r i
    have hn : r j ≠ 0 := hj ▸ hr
    have hreq : cutRequest smaller I ((profile smaller).eval I.1 I.2) α u j =
        .inl (smaller, I.1, r j * (profile smaller).eval I.1 I.2) := by
      unfold cutRequest
      change (if r j = 0 ∨ firstSlot r j ≠ j then Sum.inr ()
        else Sum.inl (smaller, I.1, r j * (profile smaller).eval I.1 I.2)) = _
      rw [ite_eq_right (not_or.mpr ⟨hn, not_not.mpr (firstSlot_idem r i)⟩)]
    have hreply := hlegal j _ hreq
    have hs := lifts_range α hα u i
    have hri : r i ∈ Ico 0 1 := wrap_range hs.1 hs.2
    have hstrict := RankFibers.strictPrefixCut_local profile smaller
      (show 0 < r j * (profile smaller).eval I.1 I.2 by
        rw [hj]; exact mul_pos (lt_of_le_of_ne hri.1 (Ne.symm hr)) hpos)
      (show r j * (profile smaller).eval I.1 I.2 < (profile smaller).eval I.1 I.2 by
        rw [hj]; exact mul_lt_of_lt_one_left hpos hri.2) hreply
    have he : endpoint I α u reply i = reply j := ite_eq_right hr
    rw [he]
    refine ⟨⟨hstrict.1.le, hstrict.2.le⟩, ?_⟩
    have hreply' := hreply.2
    change (profile smaller).eval I.1 (reply j) = r j * _ at hreply'
    simpa only [hj] using hreply'

private theorem ordered_endpoints (profile : Profile 2) (smaller : Agent 2) (I : Span)
    (hI : I.1 ≤ I.2) {α : ℝ} (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed)
    (hpos : 0 < (profile smaller).eval I.1 I.2) (reply : Slot → Point)
    (hlegal : LegalReplies profile smaller I ((profile smaller).eval I.1 I.2) α u reply)
    {i j : Slot} (hij : ranks α u i ≤ ranks α u j) :
    endpoint I α u reply i ≤ endpoint I α u reply j := by
  rcases lt_or_eq_of_le hij with hlt | heq
  · have hi := endpoint_prefix profile smaller I hI hα u hpos reply hlegal i
    have hj := endpoint_prefix profile smaller I hI hα u hpos reply hlegal j
    by_contra! h
    have hm := (profile smaller).monotone_eval_right I.1 h.le
    rw [hi.2, hj.2] at hm
    exact (mul_lt_mul_of_pos_right hlt hpos).not_ge hm
  · exact le_of_eq (by simp only [endpoint, heq, firstSlot_same heq])

/-- The two physical fragments of a lifted arc; the second is empty without a wrap. -/
def arcParts (I : Span) (a b : ℝ) (x y : Point) : Span × Span :=
  if a < 1 ∧ 1 ≤ b then ((x, I.2), (I.1, y)) else ((x, y), (I.1, I.1))

def fragments (I : Span) (α : ℝ) (u : TrialSeed) (reply : Slot → Point) : Slot → Span :=
  let r := lifts α u
  let p := endpoint I α u reply
  let A := arcParts I (r 0) (r 1) (p 0) (p 1)
  let B := arcParts I (r 2) (r 3) (p 2) (p 3)
  ![A.1, A.2, B.1, B.2]

private def fragmentSet (F : Slot → Span) (i : Slot) : Set Point := Ico (F i).1 (F i).2

/-- The offer is a literal union of half-open physical intervals. Right-seam
ownership can be assigned separately without affecting either atomless measure. -/
def offer (F : Slot → Span) : Set Point := ⋃ i, fragmentSet F i

private theorem disjoint_of_end_le {a b c d : Point} (h : b ≤ c) :
    Disjoint (Ico a b) (Ico c d) :=
  disjoint_left.mpr fun _ hx hy => hx.2.not_ge (h.trans hy.1)

private theorem fragments_pairwise (I : Span) (r : Slot → ℝ) (p : Slot → Point)
    (h01 : r 0 ≤ r 1) (h12 : r 1 ≤ r 2) (h23 : r 2 ≤ r 3) (h3 : r 3 < r 0 + 1)
    (hm : ∀ i j, wrap (r i) ≤ wrap (r j) → p i ≤ p j) :
    let A := arcParts I (r 0) (r 1) (p 0) (p 1)
    let B := arcParts I (r 2) (r 3) (p 2) (p 3)
    Pairwise (Disjoint on fragmentSet ![A.1, A.2, B.1, B.2]) := by
  have hsame (i j : Slot) (hij : r i ≤ r j) (hi : r i < 1 ↔ r j < 1) : p i ≤ p j := by
    apply hm
    by_cases h : r i < 1
    · simpa only [wrap, ite_eq_left h, ite_eq_left (hi.mp h)] using hij
    · simpa only [wrap, ite_eq_right h, ite_eq_right (mt hi.mpr h), sub_le_sub_iff_right] using hij
  have hacross : r 0 < 1 → ¬r 3 < 1 → p 3 ≤ p 0 := by
    intro h0 h3'
    apply hm
    simp only [wrap, ite_eq_right h3', ite_eq_left h0]
    linarith
  have hplain (hp : p 1 ≤ p 2 ∨ p 3 ≤ p 0) :
      Pairwise (Disjoint on fragmentSet ![(p 0, p 1), (I.1, I.1), (p 2, p 3), (I.1, I.1)]) := by
    have hh : Disjoint (Ico (p 0) (p 1)) (Ico (p 2) (p 3)) :=
      hp.elim disjoint_of_end_le (fun h => (disjoint_of_end_le h).symm)
    intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      change Disjoint (Ico _ _) (Ico _ _)
      first | exact hh | exact hh.symm | simp
  by_cases h0 : r 0 < 1
  · by_cases h1 : r 1 < 1
    · by_cases h2 : r 2 < 1
      · by_cases h3' : r 3 < 1
        · simpa [arcParts, h0, h1, h2, h3', not_le.mpr h1, not_le.mpr h3'] using
            hplain (Or.inl (hsame 1 2 h12 (iff_of_true h1 h2)))
        · have hp12 := hsame 1 2 h12 (iff_of_true h1 h2)
          have hp30 := hacross h0 h3'
          have hp32 : p 3 ≤ p 2 := hp30.trans (hsame 0 2 (h01.trans h12) (iff_of_true h0 h2))
          simp only [arcParts, h0, h2, not_le.mpr h1, le_of_not_gt h3', and_true,
            and_false, ite_true, ite_false]
          intro i j hij
          fin_cases i <;> fin_cases j <;> try contradiction
          all_goals
            change Disjoint (Ico _ _) (Ico _ _)
            first | exact disjoint_of_end_le hp12 | exact (disjoint_of_end_le hp12).symm
                  | exact disjoint_of_end_le hp30 | exact (disjoint_of_end_le hp30).symm
                  | exact disjoint_of_end_le hp32 | exact (disjoint_of_end_le hp32).symm
                  | simp
      · have h3' : ¬r 3 < 1 := fun h => h2 (h23.trans_lt h)
        simpa [arcParts, h0, h1, h2, not_le.mpr h1] using hplain (Or.inr (hacross h0 h3'))
    · have h2 : ¬r 2 < 1 := fun h => h1 (h12.trans_lt h)
      have h3' : ¬r 3 < 1 := fun h => h2 (h23.trans_lt h)
      have hp12 := hsame 1 2 h12 (iff_of_false h1 h2)
      have hp30 := hacross h0 h3'
      have hp10 : p 1 ≤ p 0 := (hsame 1 3 (h12.trans h23) (iff_of_false h1 h3')).trans hp30
      simp only [arcParts, h0, h2, le_of_not_gt h1, and_true, and_self, false_and,
        ite_true, ite_false]
      intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals
        change Disjoint (Ico _ _) (Ico _ _)
        first | exact disjoint_of_end_le hp12 | exact (disjoint_of_end_le hp12).symm
              | exact disjoint_of_end_le hp30 | exact (disjoint_of_end_le hp30).symm
              | exact disjoint_of_end_le hp10 | exact (disjoint_of_end_le hp10).symm
              | simp
  · have h1 : ¬r 1 < 1 := fun h => h0 (h01.trans_lt h)
    have h2 : ¬r 2 < 1 := fun h => h1 (h12.trans_lt h)
    simpa [arcParts, h0, h2] using hplain (Or.inl (hsame 1 2 h12 (iff_of_false h1 h2)))

private theorem arcParts_mass (μ : CakeMeasure) (I : Span) (a b : ℝ) (x y : Point)
    (hxy : wrap a ≤ wrap b → x ≤ y) (hab : a ≤ b)
    (hx : x ∈ Icc I.1 I.2) (_hy : y ∈ Icc I.1 I.2)
    (hX : μ.eval I.1 x = wrap a * μ.eval I.1 I.2)
    (hY : μ.eval I.1 y = wrap b * μ.eval I.1 I.2) :
    let P := arcParts I a b x y
    μ.eval P.1.1 P.1.2 + μ.eval P.2.1 P.2.2 = (b - a) * μ.eval I.1 I.2 := by
  by_cases ha : a < 1 <;> by_cases hb : b < 1
  · have h := μ.eval_add hx.1 (hxy (by simpa [wrap, ha, hb] using hab))
    simp only [wrap, ite_eq_left ha, ite_eq_left hb] at hX hY
    simp only [arcParts, ha, not_le.mpr hb, and_false, ite_false, CakeMeasure.eval_self, add_zero]
    rw [hX, hY] at h
    linarith
  · have h := μ.eval_add hx.1 hx.2
    simp only [wrap, ite_eq_left ha, ite_eq_right hb] at hX hY
    simp only [arcParts, ha, le_of_not_gt hb, and_self, ite_true]
    rw [hX] at h
    rw [hY]
    linarith [show (b - 1) * μ.eval I.1 I.2 = b * μ.eval I.1 I.2 - μ.eval I.1 I.2 by ring]
  · exact False.elim (ha (hab.trans_lt hb))
  · have h := μ.eval_add hx.1 (hxy (by simpa [wrap, ha, hb] using hab))
    simp only [wrap, ite_eq_right ha, ite_eq_right hb] at hX hY
    simp only [arcParts, ha, false_and, ite_false, CakeMeasure.eval_self, add_zero]
    rw [hX, hY] at h
    linarith [show (b - 1) * μ.eval I.1 I.2 - (a - 1) * μ.eval I.1 I.2 =
      (b - a) * μ.eval I.1 I.2 by ring]

private theorem measure_offer (μ : CakeMeasure) (F : Slot → Span)
    (hd : Pairwise (Disjoint on fragmentSet F)) :
    μ.measure.real (offer F) = ∑ i, μ.eval (F i).1 (F i).2 := by
  unfold offer
  rw [measureReal_iUnion_fintype (μ := μ.measure) (f := fragmentSet F) hd
    (fun _ => measurableSet_Ico)]
  apply Finset.sum_congr rfl
  intro i _
  exact measureReal_congr Ico_ae_eq_Icc

/-- Every legal realization gives the smaller agent exactly the offered fraction. -/
theorem offer_exact (profile : Profile 2) (smaller : Agent 2) (I : Span)
    (hI : I.1 ≤ I.2) {α : ℝ} (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed)
    (hpos : 0 < (profile smaller).eval I.1 I.2) (reply : Slot → Point)
    (hlegal : LegalReplies profile smaller I ((profile smaller).eval I.1 I.2) α u reply) :
    (profile smaller).measure.real (offer (fragments I α u reply)) =
      α * (profile smaller).eval I.1 I.2 := by
  obtain ⟨_, h01, h12, h23, _, h3, hmass⟩ := lifts_spec α hα u
  have h := endpoint_prefix profile smaller I hI hα u hpos reply hlegal
  have hm := fun i j => @ordered_endpoints profile smaller I hI α hα u hpos reply hlegal i j
  have hd : Pairwise (Disjoint on fragmentSet (fragments I α u reply)) :=
    fragments_pairwise I (lifts α u) (endpoint I α u reply) h01 h12 h23 h3 hm
  rw [measure_offer (profile smaller) (fragments I α u reply) hd, Fin.sum_univ_four]
  have ha := arcParts_mass (profile smaller) I _ _ _ _ (hm 0 1) h01
    (h 0).1 (h 1).1 (h 0).2 (h 1).2
  have hb := arcParts_mass (profile smaller) I _ _ _ _ (hm 2 3) h23
    (h 2).1 (h 3).1 (h 2).2 (h 3).2
  dsimp [fragments] at ha hb ⊢
  linarith [congrArg (fun x => x * (profile smaller).eval I.1 I.2) hmass]

/-- Evaluate exactly the nonempty physical fragments for the other agent. -/
def evalRequest (other : Agent 2) (F : Slot → Span) (i : Slot) : EvalQuery 2 ⊕ Unit :=
  if (F i).1 < (F i).2 then .inl (other, F i) else .inr ()

def Observations (profile : Profile 2) (other : Agent 2) (F : Slot → Span)
    (values : Slot → ℝ) : Prop :=
  ∀ i q, evalRequest other F i = .inl q → values i = (profile q.1).eval q.2.1 q.2.2

def observedMass (F : Slot → Span) (values : Slot → ℝ) : ℝ :=
  ∑ i, if (F i).1 < (F i).2 then values i else 0

/-- The trial compares observed offer mass against the already measured span mass. -/
def accept (α otherMass : ℝ) (F : Slot → Span) (values : Slot → ℝ) : Prop :=
  observedMass F values ≤ α * otherMass

private theorem observedMass_eq (profile : Profile 2) (other : Agent 2) (F : Slot → Span)
    (values : Slot → ℝ) (hobs : Observations profile other F values) :
    observedMass F values = ∑ i, (profile other).eval (F i).1 (F i).2 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (F i).1 < (F i).2
  · rw [ite_eq_left h]
    exact hobs i (other, F i) (by simp [evalRequest, h])
  · rw [ite_eq_right h]
    rcases lt_or_eq_of_le (le_of_not_gt h) with h' | h'
    · simp [CakeMeasure.eval, Icc_eq_empty_of_lt h']
    · rw [h', CakeMeasure.eval_self]

/-- On any accepted legal execution, the other agent assigns at most the offered fraction. -/
theorem offer_other_le (profile : Profile 2) (smaller other : Agent 2) (I : Span)
    (hI : I.1 ≤ I.2) {α : ℝ} (hα : α ∈ Icc (1 / 4 : ℝ) (1 / 2)) (u : TrialSeed)
    (hpos : 0 < (profile smaller).eval I.1 I.2) (reply : Slot → Point)
    (hlegal : LegalReplies profile smaller I ((profile smaller).eval I.1 I.2) α u reply)
    (values : Slot → ℝ) (hobs : Observations profile other (fragments I α u reply) values)
    (haccept : accept α ((profile other).eval I.1 I.2) (fragments I α u reply) values) :
    (profile other).measure.real (offer (fragments I α u reply)) ≤
      α * (profile other).eval I.1 I.2 := by
  obtain ⟨_, h01, h12, h23, _, h3, _⟩ := lifts_spec α hα u
  have hm := fun i j => @ordered_endpoints profile smaller I hI α hα u hpos reply hlegal i j
  have hd : Pairwise (Disjoint on fragmentSet (fragments I α u reply)) :=
    fragments_pairwise I (lifts α u) (endpoint I α u reply) h01 h12 h23 h3 hm
  rw [measure_offer (profile other) (fragments I α u reply) hd,
    ← observedMass_eq profile other _ _ hobs]
  exact haccept

/-- Every decoded endpoint is inherited or is the value of an actual cut stage. -/
theorem endpoint_provenance (smaller : Agent 2) (I : Span) (mass α : ℝ) (u : TrialSeed)
    (reply : Slot → Point) (i : Slot) :
    endpoint I α u reply i = I.1 ∨ ∃ j q,
      cutRequest smaller I mass α u j = .inl q ∧ endpoint I α u reply i = reply j := by
  let r := ranks α u
  by_cases h : r i = 0
  · exact Or.inl (ite_eq_left h)
  · let j := firstSlot r i
    have hj : r j ≠ 0 := firstSlot_rank r i ▸ h
    have he := firstSlot_idem r i
    exact Or.inr ⟨j, (smaller, I.1, r j * mass),
      ite_eq_right (not_or.mpr ⟨hj, not_not.mpr he⟩), ite_eq_right h⟩

/-- A finite superset of the new boundaries, excluding inherited span endpoints. -/
noncomputable def newBoundaries (I : Span) (α : ℝ) (u : TrialSeed) (reply : Slot → Point) :
    Finset Point :=
  (Finset.univ.image (endpoint I α u reply)) \ {I.1, I.2}

theorem newBoundaries_card (I : Span) (α : ℝ) (u : TrialSeed) (reply : Slot → Point) :
    (newBoundaries I α u reply).card ≤ 4 := by
  exact (Finset.card_le_card Finset.sdiff_subset).trans
    ((Finset.card_image_le (s := (Finset.univ : Finset Slot))).trans (by simp))

def queryCost (smaller other : Agent 2) (I : Span) (mass α : ℝ) (u : TrialSeed)
    (reply : Slot → Point) : ℕ :=
  (Finset.univ.filter fun i : Slot => (cutRequest smaller I mass α u i).isLeft).card +
    (Finset.univ.filter fun i : Slot => (evalRequest other (fragments I α u reply) i).isLeft).card

/-- Each scheduled stage emits at most one query; the span masses are cached inputs. -/
theorem queryCost_le (smaller other : Agent 2) (I : Span) (mass α : ℝ) (u : TrialSeed)
    (reply : Slot → Point) : queryCost smaller other I mass α u reply ≤ 8 := by
  unfold queryCost
  have h : 8 = 4 + 4 := rfl
  rw [h]
  apply add_le_add
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · exact (Finset.card_filter_le _ _).trans (by simp)

/-- At least one strict interior rank is queried on every tape, including seam ranks. -/
theorem cutRequest_exists (smaller : Agent 2) (I : Span) (mass α : ℝ)
    (hα : α ∈ Icc (1 / 4) (1 / 2)) (u : TrialSeed) :
    ∃ i q, cutRequest smaller I mass α u i = Sum.inl q := by
  suffices h : ∃ i, ranks α u i ≠ 0 by
    obtain ⟨i, hi⟩ := h
    let j := firstSlot (ranks α u) i
    have hne : ranks α u j ≠ 0 := firstSlot_rank (ranks α u) i ▸ hi
    exact ⟨j, (smaller, I.1, ranks α u j * mass),
      ite_eq_right (not_or.mpr ⟨hne, not_not.mpr (firstSlot_idem (ranks α u) i)⟩)⟩
  by_contra! h
  have hz (i : Slot) : CircleTrial.turn (lifts α u i) = 0 := by
    rw [← turn_wrap, show wrap (lifts α u i) = 0 from h i]
    rfl
  have hsmall (i j : Slot) (hp : lifts α u i ≤ lifts α u j)
      (hq : lifts α u j < lifts α u i + 1) : lifts α u j - lifts α u i = 0 := by
    have ht : CircleTrial.turn (lifts α u j - lifts α u i) = 0 := by
      change ((lifts α u j - lifts α u i : ℝ) : CircleTrial.Circle) = 0
      rw [AddCircle.coe_sub]
      exact (sub_eq_zero.mpr ((hz j).trans (hz i).symm))
    exact (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (a := lifts α u j - lifts α u i) ⟨by linarith, by linarith⟩).mp ht
  obtain ⟨_, h01, h12, h23, _, h3, hmass⟩ := lifts_spec α hα u
  have ha := hsmall 0 1 h01 (h12.trans_lt (h23.trans_lt h3))
  have hb := hsmall 2 3 h23 (h3.trans_le (add_le_add_left (h01.trans h12) _))
  linarith [hα.1]

private def circleRank (z : CircleTrial.Circle) : Point :=
  let w := AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 z
  ⟨w.val, by simpa only [zero_add] using Ico_subset_Icc_self w.property⟩

private theorem measurable_circleRank : Measurable circleRank :=
  (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable).subtype_mk

private theorem circleRank_turn {x : ℝ} (hx : x ∈ Ico 0 2) :
    (circleRank (CircleTrial.turn x)).val = wrap x := by
  rw [← turn_wrap x]
  exact AddCircle.equivIco_coe_of_mem
    (show wrap x ∈ Ico 0 (0 + 1) by simpa only [zero_add] using wrap_range hx.1 hx.2)

private theorem other_arc_mass (μ : CakeMeasure) (I : Span) (a b : ℝ) (x y : Point)
    (hxy : wrap a ≤ wrap b → x ≤ y) (hab : a ≤ b) (hx : x ∈ Icc I.1 I.2)
    (hM : 0 < μ.eval I.1 I.2) :
    let P := arcParts I a b x y
    let M := μ.eval I.1 I.2
    let X := μ.eval I.1 x / M - wrap a
    let Y := μ.eval I.1 y / M - wrap b
    μ.eval P.1.1 P.1.2 + μ.eval P.2.1 P.2.2 = ((b - a) + (Y - X)) * M := by
  have hX : μ.eval I.1 x / μ.eval I.1 I.2 * μ.eval I.1 I.2 = μ.eval I.1 x :=
    div_mul_cancel₀ _ hM.ne'
  have hY : μ.eval I.1 y / μ.eval I.1 I.2 * μ.eval I.1 I.2 = μ.eval I.1 y :=
    div_mul_cancel₀ _ hM.ne'
  dsimp only
  by_cases ha : a < 1 <;> by_cases hb : b < 1
  · have h := μ.eval_add hx.1 (hxy (by simpa [wrap, ha, hb] using hab))
    simp only [arcParts, wrap, ha, hb, not_le.mpr hb, and_false, ite_false, ite_true,
      CakeMeasure.eval_self, add_zero]
    linear_combination h + hX - hY
  · have h := μ.eval_add hx.1 hx.2
    simp only [arcParts, wrap, ha, le_of_not_gt hb, and_self, ite_true, ite_eq_right hb]
    linear_combination hX - hY + h
  · exact False.elim (ha (hab.trans_lt hb))
  · have h := μ.eval_add hx.1 (hxy (by simpa [wrap, ha, hb] using hab))
    simp only [arcParts, wrap, ha, hb, false_and, ite_false, CakeMeasure.eval_self, add_zero]
    linear_combination hX - hY + h

/-- Measurable analytic success forces acceptance for every legal reply rule off one fixed
null event. The exceptional set depends on the smaller claimant and the span only. -/
theorem success_for_arbitrary_replies (profile : Profile 2) (smaller other : Agent 2)
    (I : Span) (hI : I.1 ≤ I.2) {α : ℝ} (hα : α ∈ Icc (1 / 4) (1 / 2))
    (hpos : 0 < (profile smaller).eval I.1 I.2)
    (hother : 0 < (profile other).eval I.1 I.2)
    (reply : TrialSeed → Slot → Point) (values : TrialSeed → Slot → ℝ)
    (hlegal : ∀ u, LegalReplies profile smaller I ((profile smaller).eval I.1 I.2) α u (reply u))
    (hobs : ∀ u, Observations profile other (fragments I α u (reply u)) (values u)) :
    (1 / 1152 : ℝ≥0∞) ≤ CircleTrial.trialLaw
      {u | accept α ((profile other).eval I.1 I.2) (fragments I α u (reply u)) (values u)} := by
  let clip := Set.projIcc (0 : ℝ) 1 zero_le_one
  let M := (profile smaller).eval I.1 I.2
  let N := (profile other).eval I.1 I.2
  let f (x : ℝ) := (profile smaller).eval I.1 (clip x) / M
  have hclip (x : Point) : clip x.val = x := Set.projIcc_of_mem zero_le_one x.property
  have hcont : Continuous f :=
    (((profile smaller).continuous_cumulative I.1).comp continuous_projIcc).div_const _
  have hmono : Monotone f :=
    fun _ _ h => div_le_div_of_nonneg_right
      ((profile smaller).monotone_eval_right I.1 (Set.monotone_projIcc zero_le_one h)) hpos.le
  have hzero : f I.1.val = 0 := by simp [f, hclip, CakeMeasure.eval_self]
  have hone : f I.2.val = 1 := by simp [f, hclip, M, hpos.ne']
  obtain ⟨hflat, s, hsmeas, _, hs⟩ :=
    RankFibers.rankFibers hI f hcont.continuousOn (hmono.monotoneOn _) hzero hone
  let B := CircleTrial.turn '' RankFibers.flatRanks I.1.val I.2.val f
  let ξ (z : CircleTrial.Circle) :=
    (profile other).eval I.1 (clip (s (circleRank z))) / N - (circleRank z).val
  have hξ : Measurable ξ :=
    (((((profile other).continuous_cumulative I.1).measurable.comp
      continuous_projIcc.measurable).comp (hsmeas.comp measurable_circleRank)).div_const _).sub
      (measurable_subtype_coe.comp measurable_circleRank)
  refine (CircleTrial.circleTrial α hα ξ hξ).trans (measure_mono_ae ?_)
  filter_upwards [CircleTrial.arcRanks_avoid α hα B (hflat.image _)] with u hu
  intro hsuccess
  let r := lifts α u
  let p := endpoint I α u (reply u)
  have hav (i : Slot) : CircleTrial.turn (r i) ∉ B := by
    dsimp [CircleTrial.arcRanks] at hu
    by_cases hc : (u 3).val < 1 / 2
    · unfold r lifts
      rw [ite_eq_left hc]
      fin_cases i
      · exact hu.1
      · exact hu.2.2.2.2
      · exact hu.2.2.2.2
      · exact hu.2.2.2.2
    · unfold r lifts
      rw [ite_eq_right hc]
      fin_cases i
      · exact hu.1
      · exact hu.2.1
      · exact hu.2.2.1
      · exact hu.2.2.2.1
  have he i := endpoint_prefix profile smaller I hI hα u hpos (reply u) (hlegal u) i
  have hcR (i : Slot) : (circleRank (CircleTrial.turn (r i))).val = ranks α u i :=
    circleRank_turn (lifts_range α hα u i)
  have hrep (i : Slot) : clip (s (circleRank (CircleTrial.turn (r i)))) = p i := by
    have hf : ranks α u i ∉ RankFibers.flatRanks I.1.val I.2.val f := by
      intro hit
      exact hav i ⟨ranks α u i, hit, turn_wrap (r i)⟩
    have hfp : f (p i).val = ranks α u i := by
      change (profile smaller).eval I.1 (clip (p i).val) / M = _
      rw [hclip, (he i).2, mul_div_cancel_right₀ _ hpos.ne']
    have hsr := hs (circleRank (CircleTrial.turn (r i)))
    have eq := RankFibers.eq_of_mem_prefixFiber_of_not_mem_flatRanks hf
      (show s (circleRank (CircleTrial.turn (r i))) ∈
        RankFibers.prefixFiber I.1.val I.2.val f (ranks α u i) from
          ⟨hsr.1, hsr.2.trans (hcR i)⟩)
      (show (p i).val ∈ RankFibers.prefixFiber I.1.val I.2.val f (ranks α u i) from
          ⟨(he i).1, hfp⟩)
    rw [eq, hclip]
  have hscore (i : Slot) :
      ξ (CircleTrial.turn (r i)) = (profile other).eval I.1 (p i) / N - wrap (r i) := by
    unfold ξ
    rw [hrep, hcR]
    rfl
  obtain ⟨_, h01, _, h23, _, _, hmass⟩ := lifts_spec α hα u
  have hm := fun i j => @ordered_endpoints profile smaller I hI α hα u hpos (reply u) (hlegal u) i j
  have ha := other_arc_mass (profile other) I (r 0) (r 1) (p 0) (p 1)
    (hm 0 1) h01 (he 0).1 hother
  have hb := other_arc_mass (profile other) I (r 2) (r 3) (p 2) (p 3)
    (hm 2 3) h23 (he 2).1 hother
  change (profile other).eval _ _ + (profile other).eval _ _ =
    ((r 1 - r 0) + (_ - _)) * N at ha
  change (profile other).eval _ _ + (profile other).eval _ _ =
    ((r 3 - r 2) + (_ - _)) * N at hb
  rw [← hscore 0, ← hscore 1] at ha
  rw [← hscore 2, ← hscore 3] at hb
  have hsign : ξ (CircleTrial.turn (r 1)) - ξ (CircleTrial.turn (r 0)) +
      (ξ (CircleTrial.turn (r 3)) - ξ (CircleTrial.turn (r 2))) ≤ 0 := by
    change CircleTrial.analyticAccept α ξ u at hsuccess
    by_cases hc : (u 3).val < 1 / 2
    · simp only [CircleTrial.analyticAccept, CircleTrial.arcRanks, hc, ite_true] at hsuccess
      unfold r lifts
      rw [ite_eq_left hc]
      change ξ (CircleTrial.turn ((u 0).val + α)) - ξ (CircleTrial.turn (u 0).val) +
        (ξ (CircleTrial.turn ((u 0).val + α)) - ξ (CircleTrial.turn ((u 0).val + α))) ≤ 0
      simpa only [sub_self, add_zero, sub_nonpos] using hsuccess
    · simp only [CircleTrial.analyticAccept, CircleTrial.arcRanks, ite_eq_right hc] at hsuccess
      unfold r lifts
      rw [ite_eq_right hc]
      exact hsuccess
  change observedMass (fragments I α u (reply u)) (values u) ≤ α * N
  rw [observedMass_eq profile other _ _ (hobs u), Fin.sum_univ_four]
  have hx : 0 ≤ -(ξ (CircleTrial.turn (r 1)) - ξ (CircleTrial.turn (r 0)) +
      (ξ (CircleTrial.turn (r 3)) - ξ (CircleTrial.turn (r 2)))) * N :=
    mul_nonneg (neg_nonneg.mpr hsign) hother.le
  let A := arcParts I (r 0) (r 1) (p 0) (p 1)
  let C := arcParts I (r 2) (r 3) (p 2) (p 3)
  change (profile other).eval A.1.1 A.1.2 + (profile other).eval A.2.1 A.2.2 +
    (profile other).eval C.1.1 C.1.2 + (profile other).eval C.2.1 C.2.2 ≤ α * N
  change (profile other).eval A.1.1 A.1.2 + (profile other).eval A.2.1 A.2.2 = _ at ha
  change (profile other).eval C.1.1 C.1.2 + (profile other).eval C.2.1 C.2.2 = _ at hb
  change r 1 - r 0 + (r 3 - r 2) = α at hmass
  nlinarith only [ha, hb, hx, congrArg (fun a => a * N) hmass]

end FairDivision.Cake.PhysicalArcTrial
