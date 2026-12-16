import SantaClaus.Appendix.Exploration

/-! Disjoint descendants of a colored vertex use independent label coordinates. -/
namespace SantaClaus
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def coneEdges {n : ℕ} (v : ColorVertex n) : Set (ColorEdge n) :=
  {e | ∀ w ∈ e.val.2, (reducedVertex v).toList <:+ (reducedVertex w).toList}

def childEdges {n : ℕ} (v : ColorVertex n) (j : Fin n) : Set (ColorEdge n) :=
  insert (edgeAt j v) (coneEdges (colorStep j * v))

theorem reduced_child {n : ℕ} {v : ColorVertex n} {j : Fin n}
    (h : (reducedVertex v).fstIdx ≠ some j) :
    (reducedVertex (colorStep j * v)).toList =
      ⟨j, Multiplicative.ofAdd (1 : ZMod 2)⟩ :: (reducedVertex v).toList := by
  let a := Multiplicative.ofAdd (1 : ZMod 2)
  have ha : a ≠ 1 := by decide
  have hc : reducedVertex (colorStep j * v) =
      Monoid.CoprodI.Word.cons (M := fun _ : Fin n => Multiplicative (ZMod 2))
        (i := j) a (reducedVertex v) h ha := by
    rw [Monoid.CoprodI.Word.cons_eq_smul]
    exact mul_smul (colorStep j) v (Monoid.CoprodI.Word.empty (M := fun _ : Fin n => Multiplicative (ZMod 2)))
  rw [hc, Monoid.CoprodI.Word.cons_toList]

-- uses: reduced_child
theorem coneStep {n : ℕ} {v : ColorVertex n} {j : Fin n}
    (h : (reducedVertex v).fstIdx ≠ some j) :
    childEdges v j ⊆ coneEdges v ∧ ∀ k, edgeAt k v ∉ coneEdges (colorStep j * v) := by
  have hs : (reducedVertex v).toList <:+ (reducedVertex (colorStep j * v)).toList := by
    rw [reduced_child h]
    exact List.suffix_cons _ _
  constructor
  · intro e he w hw
    rcases Set.mem_insert_iff.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact List.suffix_rfl
      · exact hs
    · exact hs.trans (he w hw)
  · intro k he
    have hl := (he v (Sym2.mem_mk_left v (colorStep k * v))).length_le
    rw [reduced_child h, List.length_cons] at hl
    omega

-- uses: reduced_child coneStep
theorem disjointChildren {n : ℕ} {v : ColorVertex n} {j k : Fin n}
    (hj : (reducedVertex v).fstIdx ≠ some j) (hk : (reducedVertex v).fstIdx ≠ some k)
    (hne : j ≠ k) : Disjoint (childEdges v j) (childEdges v k) := by
  apply Set.disjoint_left.mpr
  intro e he hf
  rcases Set.mem_insert_iff.mp he with rfl | he
  · rcases Set.mem_insert_iff.mp hf with h | h
    · exact hne (congrArg (fun z => z.val.1) h)
    · exact (coneStep hk).2 _ h
  rcases Set.mem_insert_iff.mp hf with rfl | hf
  · exact (coneStep hj).2 _ he
  obtain ⟨w, hw⟩ := e.property
  have hw' : w ∈ e.val.2 := by rw [hw]; exact Sym2.mem_mk_left ..
  have hx := he w hw'
  have hy := hf w hw'
  rw [reduced_child hj] at hx
  rw [reduced_child hk] at hy
  have heq := (List.suffix_of_suffix_length_le hx hy (by simp)).eq_of_length (by simp)
  exact hne (congrArg Sigma.fst (List.cons.inj heq).1)

-- uses: outwardStep coneStep
theorem visits_local {I : Inst} {ω η : Labeling I} (g : Fin I.m) (d : ℕ)
    {v : ColorVertex I.n} {A : Finset (Fin I.n)} {F : Finset (ColorEdge I.n)} (h : Outward v A F)
    {S : Set (ColorEdge I.n)} (hc : coneEdges v ⊆ S) (hf : (F : Set _) ⊆ S)
    (he : Set.EqOn ω η S) : visits g d v A F ω = visits g d v A F η := by
  have hi (E : Finset (ColorEdge I.n)) (hE : (E : Set _) ⊆ S) :
      (prefixKept g E).indicator (fun _ => (1:ℕ)) ω =
        (prefixKept g E).indicator (fun _ => (1:ℕ)) η := by
    classical
    have hmem : ω ∈ prefixKept g E ↔ η ∈ prefixKept g E := by
      simp only [prefixKept, Set.mem_pi, Set.mem_ofPred_eq]
      exact forall_congr' fun e => forall_congr' fun hz => by rw [he (hE hz)]
    simp only [Set.indicator, hmem]
  induction d generalizing v A F with
  | zero => exact hi _ hf
  | succ d ih =>
    simp only [visits, hi F hf]
    apply congrArg (fun x => (prefixKept g F).indicator (fun _ => (1:ℕ)) η + x)
    apply Finset.sum_congr rfl
    intro j hj
    have hs := (coneStep (h.1 j hj)).1
    apply ih (outwardStep h hj).2
    · exact fun _ he => hc (hs (Set.mem_insert_of_mem _ he))
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hc (hs (Set.mem_insert _ _))
      · exact hf he

theorem visits_insert {I : Inst} (g : Fin I.m) (d : ℕ)
    (v : ColorVertex I.n) (A : Finset (Fin I.n)) (F : Finset (ColorEdge I.n))
    (e : ColorEdge I.n) (ω : Labeling I) :
    visits g d v A (insert e F) ω = if g ∈ ω e then visits g d v A F ω else 0 := by
  have hi (F : Finset (ColorEdge I.n)) :
      (prefixKept g (insert e F)).indicator (fun _ => (1:ℕ)) ω =
        if g ∈ ω e then (prefixKept g F).indicator (fun _ => (1:ℕ)) ω else 0 := by
    classical
    by_cases h : g ∈ ω e <;> simp [Set.indicator, prefixKept, h, Set.mem_pi]
  induction d generalizing v A F with
  | zero => exact hi _
  | succ d ih =>
    simp only [visits, hi]
    rw [show (∑ j ∈ A, visits g d (colorStep j * v) (Finset.univ.erase j)
          (insert (edgeAt j v) (insert e F)) ω) =
        (∑ j ∈ A, if g ∈ ω e then visits g d (colorStep j * v) (Finset.univ.erase j)
          (insert (edgeAt j v) F) ω else 0) by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.insert_comm, ih]]
    split <;> simp_all

-- uses: requestRowTotal requestProb_nonneg
theorem separateLabels {I : Inst} (D : RequestLaw I) {S T : Set (ColorEdge I.n)}
    (hst : Disjoint S T) {X Y : Labeling I → ℝ≥0∞} (hx : Measurable X) (hy : Measurable Y)
    (hs : ∀ a b, Set.EqOn a b S → X a = X b) (ht : ∀ a b, Set.EqOn a b T → Y a = Y b) :
    (∫⁻ ω, X ω * Y ω ∂edgeMeasure D) =
      (∫⁻ ω, X ω ∂edgeMeasure D) * ∫⁻ ω, Y ω ∂edgeMeasure D := by
  classical
  have restrict (U : Set (ColorEdge I.n)) (Z : Labeling I → ℝ≥0∞) (hz : Measurable Z)
      (hu : ∀ a b, Set.EqOn a b U → Z a = Z b) :
      ∃ f : (U → Finset (Fin I.m)) → ℝ≥0∞, Measurable f ∧
        Z = f ∘ (fun ω : Labeling I => fun e : U => ω e.val) := by
    let extend := fun (b : U → Finset (Fin I.m)) (e : ColorEdge I.n) =>
      if h : e ∈ U then b ⟨e,h⟩ else ∅
    have he : Measurable extend := by
      apply Measurable.of_eval
      intro e
      by_cases h : e ∈ U
      · simp only [extend, h, ↓reduceDIte]; exact measurable_pi_apply _
      · simp only [extend, h, ↓reduceDIte]; exact measurable_const
    refine ⟨Z ∘ extend, hz.comp he, ?_⟩
    funext ω
    apply hu
    intro e he
    simp [extend, he]
  obtain ⟨f, hf, ef⟩ := restrict S X hx hs
  obtain ⟨q, hq, eq⟩ := restrict T Y hy ht
  have hInd : iIndepFun (fun e (ω : Labeling I) => ω e) (edgeMeasure D) :=
    iIndepFun_infinitePi (P := fun e : ColorEdge I.n => (requestPMF D e.val.1).toMeasure)
      (X := fun _ => id) (fun _ => measurable_id)
  have h := hInd.indepFun_set S T hst (fun _ => measurable_pi_apply _)
  have hxy : IndepFun X Y (edgeMeasure D) := by rw [ef, eq]; exact h.comp hf hq
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hx hy hxy

def walkMoment {I : Inst} (D : RequestLaw I) (g : Fin I.m) (v : ColorVertex I.n)
    (A : Finset (Fin I.n)) (d r : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (visits g d v A ∅ ω : ℝ≥0∞) ^ r ∂edgeMeasure D

def childCount {I : Inst} (g : Fin I.m) (v : ColorVertex I.n) (A : Finset (Fin I.n))
    (d : ℕ) : Option (Fin I.n) → Labeling I → ℕ
  | none, _ => 1
  | some j, ω => if j ∈ A then
      visits g d (colorStep j * v) (Finset.univ.erase j) {edgeAt j v} ω else 0

theorem childCount_sum {I : Inst} (g : Fin I.m) (v : ColorVertex I.n)
    (A : Finset (Fin I.n)) (d : ℕ) (ω : Labeling I) :
    ∑ j, childCount g v A d j ω = visits g (d+1) v A ∅ ω := by
  rw [Fintype.sum_option, visits]
  simp only [childCount, ← Finset.sum_filter]
  simp [prefixKept]

-- uses: measurable_visits
theorem childCount_measurable {I : Inst} (g : Fin I.m) (v : ColorVertex I.n)
    (A : Finset (Fin I.n)) (d : ℕ) (j : Option (Fin I.n)) :
    Measurable (fun ω : Labeling I => (childCount g v A d j ω : ℝ≥0∞)) := by
  cases j with
  | none => simp [childCount]
  | some j =>
    by_cases hj : j ∈ A
    · simp only [childCount, hj, ↓reduceIte]
      exact measurable_visits _ _ _ _ _
    · simp [childCount, hj]

-- uses: separateLabels childCount_measurable visits_local disjointChildren outwardStep
theorem childCount_mixed {I : Inst} (D : RequestLaw I) (g : Fin I.m)
    {v : ColorVertex I.n} {A : Finset (Fin I.n)} (hv : Outward v A ∅) (d r : ℕ)
    (j k : Option (Fin I.n)) (hne : j ≠ k) :
    (∫⁻ ω, (childCount g v A d j ω : ℝ≥0∞)^r * childCount g v A d k ω ∂edgeMeasure D) =
      (∫⁻ ω, (childCount g v A d j ω : ℝ≥0∞)^r ∂edgeMeasure D) *
      ∫⁻ ω, (childCount g v A d k ω : ℝ≥0∞) ∂edgeMeasure D := by
  let S : Option (Fin I.n) → Set (ColorEdge I.n)
    | none => ∅
    | some a => if a ∈ A then childEdges v a else ∅
  have hd : Disjoint (S j) (S k) := by
    cases j with
    | none => simp [S]
    | some j =>
      cases k with
      | none => simp [S]
      | some k =>
        by_cases hj : j ∈ A
        · by_cases hk : k ∈ A
          · simp only [S, hj, hk, ↓reduceIte]
            exact disjointChildren (hv.1 j hj) (hv.1 k hk) (fun h => hne (congrArg some h))
          · simp [S, hk]
        · simp [S, hj]
  have loc (a) (ω η : Labeling I) (he : Set.EqOn ω η (S a)) :
      childCount g v A d a ω = childCount g v A d a η := by
    cases a with
    | none => rfl
    | some a =>
      by_cases ha : a ∈ A
      · simp only [S, childCount, ha, ↓reduceIte] at he ⊢
        have hstep := (outwardStep hv ha).2
        apply visits_local g d hstep _ _ he
        · exact Set.subset_insert _ _
        · simp [childEdges]
      · simp [childCount, ha]
  apply separateLabels D hd ((childCount_measurable _ _ _ _ _).pow_const _)
    (childCount_measurable _ _ _ _ _)
  · intro ω η he
    rw [loc _ ω η he]
  · intro ω η he
    rw [loc _ ω η he]

-- uses: separateLabels visits_local visits_insert coneStep outwardStep measurable_visits measurable_prefixKept prefixKept_insert
theorem childCount_power {I : Inst} (D : RequestLaw I) (g : Fin I.m)
    {v : ColorVertex I.n} {A : Finset (Fin I.n)} (hv : Outward v A ∅) (d r : ℕ)
    {j : Fin I.n} (hj : j ∈ A) :
    (∫⁻ ω, (childCount g v A d (some j) ω : ℝ≥0∞)^(r+1) ∂edgeMeasure D) =
      ENNReal.ofReal (D.prob j (g ∈ ·) : ℝ) *
        walkMoment D g (colorStep j * v) (Finset.univ.erase j) d (r+1) := by
  let e := edgeAt j v
  let w := colorStep j * v
  let A' := Finset.univ.erase j
  let X := (prefixKept (I := I) g {e}).indicator (fun _ => (1:ℝ≥0∞))
  let Y := fun ω : Labeling I => (visits g d w A' ∅ ω : ℝ≥0∞) ^ (r+1)
  have hstep := (outwardStep hv hj).2
  have hw : Outward w A' ∅ := ⟨hstep.1, by simp⟩
  have hx (ω : Labeling I) : X ω = if g ∈ ω e then 1 else 0 := by
    classical
    simp [X, prefixKept, Set.indicator]
  have hxy (ω : Labeling I) :
      (childCount g v A d (some j) ω : ℝ≥0∞)^(r+1) = X ω * Y ω := by
    rw [hx]
    simp only [childCount, hj, ↓reduceIte]
    change (visits g d w A' (insert e ∅) ω : ℝ≥0∞)^(r+1) = _
    rw [visits_insert]
    by_cases hg : g ∈ ω e <;> simp [hg, Y]
  have hd : Disjoint ({e} : Set (ColorEdge I.n)) (coneEdges w) :=
    Set.disjoint_singleton_left.mpr ((coneStep (hv.1 j hj)).2 j)
  have hX : Measurable X := measurable_const.indicator (measurable_prefixKept _ _)
  have hY : Measurable Y := (measurable_visits _ _ _ _ _).pow_const _
  have hs := separateLabels D hd hX hY
    (by intro ω η he; rw [hx, hx, he (Set.mem_singleton _)])
    (by intro ω η he; unfold Y; rw [visits_local g d hw (Set.Subset.rfl) (by simp) he])
  simp_rw [hxy]
  rw [hs]
  unfold X
  rw [lintegral_indicator_const (measurable_prefixKept _ _), one_mul]
  change edgeMeasure D (prefixKept g (insert e ∅)) * _ = _
  rw [prefixKept_insert D g (Finset.notMem_empty e)]
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  have hempty : prefixKept (I := I) g ∅ = Set.univ := by ext; simp [prefixKept]
  rw [hempty, measure_univ, mul_one]
  rfl

end
end SantaClaus
