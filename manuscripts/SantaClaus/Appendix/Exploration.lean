import SantaClaus.Appendix.TreeLabels

/-! First moment and almost-sure termination for the shared-label exploration. -/
namespace SantaClaus
noncomputable section
open MeasureTheory
open scoped ENNReal

def reducedVertex {n : ℕ} (v : ColorVertex n) :=
  Monoid.CoprodI.Word.equiv v

def vertexDepth {n : ℕ} (v : ColorVertex n) := (reducedVertex v).toList.length

/-- At the current vertex, each permitted color leads away from the root. All
already recorded edges have both endpoints no deeper than the current vertex. -/
def Outward {n : ℕ} (v : ColorVertex n) (A : Finset (Fin n)) (F : Finset (ColorEdge n)) : Prop :=
  (∀ j ∈ A, (reducedVertex v).fstIdx ≠ some j) ∧
    ∀ e ∈ F, ∀ w ∈ e.val.2, vertexDepth w ≤ vertexDepth v

theorem outwardRoot (n : ℕ) : Outward (1 : ColorVertex n) Finset.univ ∅ := by
  have h : reducedVertex (1 : ColorVertex n) = Monoid.CoprodI.Word.empty := by
    apply Monoid.CoprodI.Word.equiv.symm.injective
    rw [reducedVertex, Equiv.symm_apply_apply]
    exact Monoid.CoprodI.Word.prod_empty.symm
  simp [Outward, h, Monoid.CoprodI.Word.fstIdx]

theorem outwardStep {n : ℕ} {v : ColorVertex n} {A : Finset (Fin n)} {F : Finset (ColorEdge n)}
    (h : Outward v A F) {j : Fin n} (hj : j ∈ A) :
    edgeAt j v ∉ F ∧ Outward (colorStep j * v) (Finset.univ.erase j) (insert (edgeAt j v) F) := by
  let a := Multiplicative.ofAdd (1 : ZMod 2)
  have ha : a ≠ 1 := by decide
  have hcons : reducedVertex (colorStep j * v) =
      Monoid.CoprodI.Word.cons (M := fun _ : Fin n => Multiplicative (ZMod 2)) (i := j) a (reducedVertex v) (h.1 j hj) ha := by
    apply Monoid.CoprodI.Word.equiv.symm.injective
    unfold reducedVertex
    rw [Equiv.symm_apply_apply]
    change _ = Monoid.CoprodI.Word.prod _
    rw [Monoid.CoprodI.Word.prod_cons]
    exact congrArg (colorStep j * ·) (Monoid.CoprodI.Word.equiv.symm_apply_apply v).symm
  have hd : vertexDepth (colorStep j * v) = vertexDepth v + 1 := by
    rw [vertexDepth, hcons, Monoid.CoprodI.Word.cons_toList, List.length_cons]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have hc := h.2 _ hm _ (Sym2.mem_mk_right v (colorStep j * v))
    omega
  · intro i hi
    have hij := (Finset.mem_erase.mp hi).1
    rw [hcons, Monoid.CoprodI.Word.fstIdx_cons]
    exact fun he => hij (Option.some.inj he.symm)
  · intro e he w hw
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> omega
    · exact (h.2 _ he _ hw).trans (by omega)

def prefixKept {I : Inst} (g : Fin I.m) (F : Finset (ColorEdge I.n)) : Set (Labeling I) :=
  (F : Set (ColorEdge I.n)).pi fun _ => {B | g ∈ B}

theorem measurable_prefixKept {I : Inst} (g : Fin I.m) (F : Finset (ColorEdge I.n)) :
    MeasurableSet (prefixKept (I := I) g F) := by
  exact MeasurableSet.pi F.countable_toSet fun _ _ => (Set.toFinite _).measurableSet

-- uses: requestProb_nonneg
theorem requestPMF_mem {I : Inst} (D : RequestLaw I) (i : Fin I.n) (g : Fin I.m) :
    (requestPMF D i).toMeasure {B | g ∈ B} = ENNReal.ofReal (D.prob i (g ∈ ·) : ℝ) := by
  classical
  have aux (l : List (Finset (Fin I.m) × ℚ)) :
      (∑ B : Finset (Fin I.m) with g ∈ B,
        (l.map fun x => if x.1 = B then x.2 else 0).sum) =
      (l.map fun x => if g ∈ x.1 then x.2 else 0).sum := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih]
      simp
  have h : (∑ B : Finset (Fin I.m) with g ∈ B, D.prob i (· = B)) = D.prob i (g ∈ ·) := by
    unfold RequestLaw.prob
    convert aux (D.rows i) using 1 <;> congr! 8
  rw [PMF.toMeasure_apply_eq_tsum, tsum_fintype]
  calc
    _ = ∑ B : Finset (Fin I.m) with g ∈ B, ENNReal.ofReal (D.prob i (· = B) : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B _
      by_cases hB : g ∈ B
      · rw [Set.indicator_of_mem (show B ∈ {B | g ∈ B} from hB)]
        simp only [hB, ↓reduceIte]
        rfl
      · simp [Set.indicator, hB]
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (by intro B _; exact_mod_cast requestProb_nonneg D i (· = B))]
      exact congrArg ENNReal.ofReal (by exact_mod_cast h)

-- uses: requestPMF_mem
theorem prefixKept_insert {I : Inst} (D : RequestLaw I) (g : Fin I.m)
    {F : Finset (ColorEdge I.n)} {e : ColorEdge I.n} (he : e ∉ F) :
    edgeMeasure D (prefixKept g (insert e F)) =
      ENNReal.ofReal (D.prob e.val.1 (g ∈ ·) : ℝ) * edgeMeasure D (prefixKept g F) := by
  unfold edgeMeasure prefixKept
  rw [Measure.infinitePi_pi _ (fun _ _ => (Set.toFinite _).measurableSet),
    Measure.infinitePi_pi _ (fun _ _ => (Set.toFinite _).measurableSet),
    Finset.prod_insert he, requestPMF_mem]

/-- Count the visited vertices of a depth-limited traversal. F is the set of
edges along the path to v. Only vertices with all of F kept contribute. -/
def visits {I : Inst} (g : Fin I.m) :
    ℕ → ColorVertex I.n → Finset (Fin I.n) → Finset (ColorEdge I.n) → Labeling I → ℕ
  | 0, _, _, F, ω => (prefixKept g F).indicator (fun _ => 1) ω
  | d+1, v, A, F, ω => (prefixKept g F).indicator (fun _ => 1) ω +
      ∑ j ∈ A, visits g d (colorStep j * v) (Finset.univ.erase j) (insert (edgeAt j v) F) ω

-- uses: measurable_prefixKept
theorem measurable_visits {I : Inst} (g : Fin I.m) (d : ℕ)
    (v : ColorVertex I.n) (A : Finset (Fin I.n)) (F : Finset (ColorEdge I.n)) :
    Measurable (fun ω : Labeling I => (visits g d v A F ω : ℝ≥0∞)) := by
  have hm : Measurable (visits g d v A F : Labeling I → ℕ) := by
    induction d generalizing v A F with
    | zero =>
      exact measurable_const.indicator (measurable_prefixKept g F)
    | succ d ih =>
      change Measurable fun ω : Labeling I => (prefixKept g F).indicator (fun _ => (1:ℕ)) ω +
        ∑ j ∈ A, visits g d (colorStep j * v) (Finset.univ.erase j) (insert (edgeAt j v) F) ω
      exact (measurable_const.indicator (measurable_prefixKept g F)).add
        (Finset.measurable_sum A fun _ _ => ih _ _ _)
  exact (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞))).comp hm

theorem visits_mono {I : Inst} (g : Fin I.m)
    (v : ColorVertex I.n) (A : Finset (Fin I.n)) (F : Finset (ColorEdge I.n)) :
    Monotone (fun d ω => visits (I := I) g d v A F ω) := by
  apply monotone_nat_of_le_succ
  intro d
  change ∀ ω : Labeling I, visits g d v A F ω ≤ visits g (d+1) v A F ω
  induction d generalizing v A F with
  | zero =>
    intro ω
    conv_lhs => rw [visits]
    conv_rhs => rw [visits]
    exact Nat.le_add_right _ _
  | succ d ih =>
    intro ω
    conv_lhs => rw [visits]
    conv_rhs => rw [visits]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => ih _ _ _ ω) _

theorem branchExpected_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (d : ℕ) (A : Finset (Fin n)) : 0 ≤ branchExpected p d A := by
  induction d generalizing A with
  | zero => simp [branchExpected]
  | succ d ih =>
    rw [branchExpected]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (ih _))

-- uses: measurable_visits measurable_prefixKept branchExpected_nonneg prefixKept_insert outwardStep requestProb_nonneg
theorem integral_visits {I : Inst} (D : RequestLaw I) (g : Fin I.m) (d : ℕ)
    {v : ColorVertex I.n} {A : Finset (Fin I.n)} {F : Finset (ColorEdge I.n)} (h : Outward v A F) :
    (∫⁻ ω, (visits g d v A F ω : ℝ≥0∞) ∂edgeMeasure D) =
      ENNReal.ofReal (branchExpected (fun j => (D.prob j (g ∈ ·) : ℝ)) d A) *
        edgeMeasure D (prefixKept g F) := by
  let p := fun j => (D.prob j (g ∈ ·) : ℝ)
  have hp (j : Fin I.n) : 0 ≤ p j := by dsimp [p]; exact_mod_cast requestProb_nonneg D j (g ∈ ·)
  have hcast (F : Finset (ColorEdge I.n)) (ω : Labeling I) :
      (((prefixKept g F).indicator (fun _ => (1:ℕ)) ω : ℕ) : ℝ≥0∞) =
        (prefixKept g F).indicator (fun _ => (1:ℝ≥0∞)) ω := by
    by_cases hh : ω ∈ prefixKept g F <;> simp [hh]
  induction d generalizing v A F with
  | zero =>
    simp only [visits, hcast]
    rw [lintegral_indicator_const (measurable_prefixKept g F), branchExpected, ENNReal.ofReal_one]
  | succ d ih =>
    have hmul (j : Fin I.n) (_ : j ∈ A) :
        0 ≤ p j * branchExpected p d (Finset.univ.erase j) :=
      mul_nonneg (hp j) (branchExpected_nonneg p hp d _)
    let X := fun (j : Fin I.n) (ω : Labeling I) =>
      (visits g d (colorStep j * v) (Finset.univ.erase j) (insert (edgeAt j v) F) ω : ℝ≥0∞)
    have hx (j : Fin I.n) (_ : j ∈ A) : Measurable (X j) := measurable_visits _ _ _ _ _
    simp only [visits, Nat.cast_add, Nat.cast_sum, hcast]
    rw [lintegral_add_left (measurable_const.indicator (measurable_prefixKept g F)),
      lintegral_indicator_const (measurable_prefixKept g F), lintegral_finsetSum A hx,
      branchExpected, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg hmul), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg hmul, add_mul, Finset.sum_mul]
    refine congrArg (fun x => 1 * edgeMeasure D (prefixKept g F) + x) ?_
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne, hnext⟩ := outwardStep h hj
    unfold X
    rw [ih hnext, prefixKept_insert D g hne, ENNReal.ofReal_mul (hp j)]
    rw [mul_left_comm, ← mul_assoc]
    rfl

def totalVisits {I : Inst} (g : Fin I.m) (ω : Labeling I) : ℝ≥0∞ :=
  ⨆ d : ℕ, (visits g d 1 Finset.univ ∅ ω : ℝ≥0∞)

-- uses: integral_visits measurable_visits visits_mono outwardRoot branchExpected_bound requestProb_nonneg
theorem totalVisits_bound {I : Inst} (D : RequestLaw I) (hD : D.fits) (g : Fin I.m) :
    (∫⁻ ω, totalVisits g ω ∂edgeMeasure D) ≤ 2 * (I.n : ℝ≥0∞) := by
  let V := fun (d : ℕ) (ω : Labeling I) => (visits g d 1 Finset.univ ∅ ω : ℝ≥0∞)
  have hm (d : ℕ) : Measurable (V d) := measurable_visits _ _ _ _ _
  have hmono : Monotone V :=
    fun _ _ h ω => Nat.cast_le.mpr (visits_mono g 1 Finset.univ ∅ h ω)
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  unfold totalVisits
  rw [lintegral_iSup hm hmono]
  apply iSup_le
  intro d
  unfold V
  have he : prefixKept (I := I) g ∅ = Set.univ := by ext; simp [prefixKept]
  rw [integral_visits D g d (outwardRoot _), he, measure_univ, mul_one]
  have hp (i : Fin I.n) : 0 ≤ (D.prob i (g ∈ ·) : ℝ) := by
    exact_mod_cast requestProb_nonneg D i (g ∈ ·)
  refine (ENNReal.ofReal_le_ofReal
    (branchExpected_bound I.hn _ hp (by exact_mod_cast hD g) _ _)).trans ?_
  simp

-- uses: totalVisits_bound measurable_visits visits_mono
theorem explorationTerminates {I : Inst} (D : RequestLaw I) (hD : D.fits) :
    ∀ᵐ ω ∂edgeMeasure D, ∀ g : Fin I.m, ∃ d : ℕ, ∀ k ≥ d,
      visits g k 1 Finset.univ ∅ ω = visits g d 1 Finset.univ ∅ ω := by
  rw [ae_all_iff]
  intro g
  have hm : Measurable (totalVisits (I := I) g) :=
    Measurable.iSup (fun d => measurable_visits g d 1 Finset.univ ∅)
  have hf := ae_lt_top hm (ne_top_of_le_ne_top (by finiteness) (totalVisits_bound D hD g))
  filter_upwards [hf] with ω hω
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
  let X := fun d => visits g d 1 Finset.univ ∅ ω
  have hb : BddAbove (Set.range X) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact Nat.cast_le (α := ℝ≥0∞) |>.mp ((le_iSup (fun k => (X k : ℝ≥0∞)) d).trans hn.le)
  obtain ⟨d, hd⟩ := Nat.sSup_mem (Set.range_nonempty X) hb
  refine ⟨d, fun k hk => le_antisymm ?_ (visits_mono g 1 Finset.univ ∅ hk ω)⟩
  change X k ≤ X d
  rw [hd]
  exact le_csSup hb (Set.mem_range_self k)

-- uses: totalVisits_bound measurable_visits
theorem explorationQueries_bound {I : Inst} (D : RequestLaw I) (hD : D.fits) :
    (∫⁻ ω, ∑ g : Fin I.m, (I.n : ℝ≥0∞) * totalVisits g ω ∂edgeMeasure D) ≤
      2 * (I.m : ℝ≥0∞) * I.n ^ 2 := by
  have hm (g : Fin I.m) : Measurable (totalVisits (I := I) g) :=
    Measurable.iSup (fun d => measurable_visits g d 1 Finset.univ ∅)
  rw [lintegral_finsetSum _ (f := fun (g : Fin I.m) (ω : Labeling I) =>
    (I.n : ℝ≥0∞) * totalVisits g ω) (fun g _ => measurable_const.mul (hm g))]
  calc
    _ ≤ ∑ _ : Fin I.m, (I.n : ℝ≥0∞) * (2 * I.n) := by
      apply Finset.sum_le_sum
      intro g _
      rw [lintegral_const_mul _ (hm g)]
      exact mul_le_mul_of_nonneg_left (totalVisits_bound D hD g) zero_le
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end
end SantaClaus
