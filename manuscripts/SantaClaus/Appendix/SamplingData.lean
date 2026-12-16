import Algorithms.SC.UniformDraw
import SantaClaus.Appendix.Orientation

/-! Proposition 2. Expected-time sampling and individual guarantees. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

/-- Independent copies of one joint law for all goods on each side of the cut. -/
def edgeMass {m : ℕ} (μ : PMF (BranchSizes m)) (B S : Finset (Fin m)) : ℝ≥0∞ :=
  ∑' x, ∑' y, μ x * μ y * orientationMass x y B S

-- uses: orientationMass_exchange
theorem edgeMass_exchange {m : ℕ} (μ : PMF (BranchSizes m)) (B S : Finset (Fin m))
    (hs : S ⊆ B) : edgeMass μ B S = edgeMass μ B (B \ S) := by
  unfold edgeMass
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [orientationMass_exchange _ _ _ _ hs, mul_comm (μ y)]

/-- The conditional output is computed by cutting the labeled edge and uniformly
selecting a vertex for each good within the two joined components. -/
def SamplesCutLaw (M : RandomMachine) (I : Inst) (D : RequestLaw I) : Prop :=
  (∀ B : Requested I, requestEvent M I D (fun R _ => R = B) =
    ∏ i, (D.prob i (· = B i) : ℝ)) ∧
  ∀ i B, 0 < D.prob i (· = B) → ∃ μ : PMF (BranchSizes I.m), ∀ S ⊆ B,
    requestEvent M I D (fun R a => R i = B ∧ received I a i = S) =
      (D.prob i (· = B) : ℝ) * (edgeMass μ B S).toReal

-- uses: edgeMass_exchange
theorem SamplesCutLaw.reflects {M : RandomMachine} {I : Inst} {D : RequestLaw I}
    (h : SamplesCutLaw M I D) : ReflectsRequests M I D := by
  refine ⟨h.1, ?_⟩
  intro i B hB S hs
  obtain ⟨μ, hm⟩ := h.2 i B hB
  rw [hm S hs, hm (B \ S) Finset.sdiff_subset, edgeMass_exchange μ B S hs]

/-- A product of denominators suffices even for repeated bundles and zero probabilities. -/
def rowDenominator {m : ℕ} (l : List (Finset (Fin m) × ℚ)) : ℕ :=
  (l.map fun x => x.2.den).prod

def rowMultiplicity (d : ℕ) (q : ℚ) : ℕ := q.num.natAbs * (d / q.den)

/-- Pick by subtracting interval lengths until the uniform index lies in a row. -/
def pickBundle {m : ℕ} (d : ℕ) : List (Finset (Fin m) × ℚ) → ℕ → Option (Finset (Fin m))
  | [], _ => none
  | x :: l, j => if j < rowMultiplicity d x.2 then some x.1
    else pickBundle d l (j - rowMultiplicity d x.2)

theorem rowDenominator_spec {m : ℕ} (l : List (Finset (Fin m) × ℚ)) :
    0 < rowDenominator l ∧ (∀ x ∈ l, x.2.den ∣ rowDenominator l) ∧
    rowDenominator l ≤ 2 ^ (pack (l.map fun x => pack [bundleBits x.1, ratBits x.2])).length := by
  unfold rowDenominator
  refine ⟨?_, fun x hx => List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
  · induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons]
      exact Nat.mul_pos x.2.den_pos ih
  · have hw (x : Finset (Fin m) × ℚ) :
        x.2.den ≤ 2 ^ (frame (pack [bundleBits x.1, ratBits x.2])).length := by
      refine (Nat.lt_size_self x.2.den).le.trans (Nat.pow_le_pow_right (by decide) ?_)
      simp [frame, pack, ratBits, natBits, Nat.size_eq_bits_len]
      omega
    induction l with
    | nil => simp [pack]
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, pack, List.flatMap_cons, List.length_append, pow_add]
      exact Nat.mul_le_mul (hw x) ih

-- uses: rowDenominator_spec
theorem rowWidth {I : Inst} (D : RequestLaw I) (i : Fin I.n) :
    Nat.clog 2 (rowDenominator (D.rows i)) ≤ (requestLawBits I D).length := by
  have hl (w : Word) (l : List Word) (h : w ∈ l) : w.length ≤ (pack l).length := by
    induction l with
    | nil => simp at h
    | cons v vs ih =>
      change w.length ≤ (frame v ++ pack vs).length
      rw [List.length_append]
      rcases List.mem_cons.mp h with rfl | hv
      · simp [frame]; omega
      · exact (ih hv).trans (Nat.le_add_left _ _)
  let f := fun j => pack ((D.rows j).map fun x => pack [bundleBits x.1, ratBits x.2])
  calc
    _ ≤ (f i).length := Nat.clog_le_of_le_pow (rowDenominator_spec (D.rows i)).2.2
    _ ≤ (tab f).length := hl _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    _ ≤ (requestLawBits I D).length := hl _ [encode I, tab f] (by simp)

theorem rowMultiplicity_eq {d : ℕ} {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ d) :
    (rowMultiplicity d q : ℚ) = d * q := by
  have hne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hm : (q.den : ℚ) * ((d / q.den : ℕ) : ℚ) = d := by exact_mod_cast Nat.mul_div_cancel' hd
  unfold rowMultiplicity
  rw [Nat.cast_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  conv_rhs => rw [← q.num_div_den, ← hm]
  field_simp

-- uses: rowMultiplicity_eq
theorem pickBundle_count {m : ℕ} (d : ℕ) (l : List (Finset (Fin m) × ℚ))
    (h : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2.den ∣ d) (B : Finset (Fin m)) :
    (((l.map fun x => rowMultiplicity d x.2).sum : ℕ) : ℚ) = d * (l.map Prod.snd).sum ∧
    (∑ j ∈ Finset.range (l.map fun x => rowMultiplicity d x.2).sum,
      if pickBundle d l j = some B then (1 : ℚ) else 0) =
      d * (l.map fun x => if x.1 = B then x.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hw := rowMultiplicity_eq hx.1 hx.2
    obtain ⟨ht, hp⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, hw, ht, mul_add]
    refine ⟨trivial, ?_⟩
    rw [Finset.sum_range_add, ← hp]
    apply congrArg₂ (· + ·)
    · calc
        _ = ∑ _j ∈ Finset.range (rowMultiplicity d x.2), if x.1 = B then (1 : ℚ) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [pickBundle, Finset.mem_range.mp hj]
        _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hw]
          by_cases hb : x.1 = B <;> simp [hb]
    · apply Finset.sum_congr rfl
      intro j _
      simp [pickBundle]

-- uses: rowDenominator_spec pickBundle_count
theorem uniformBundleLaw {I : Inst} (D : RequestLaw I) (i : Fin I.n) (B : Finset (Fin I.m)) :
    let d := rowDenominator (D.rows i)
    (∑ j ∈ Finset.range d, if pickBundle d (D.rows i) j = some B then (1 : ℚ) else 0) / d =
      D.prob i (· = B) := by
  let d := rowDenominator (D.rows i)
  have spec := rowDenominator_spec (D.rows i)
  have hp : (d : ℚ) ≠ 0 := by exact_mod_cast spec.1.ne'
  obtain ⟨hw, hcount⟩ := pickBundle_count d (D.rows i)
    (fun x hx => ⟨D.pos i x hx, spec.2.1 x hx⟩) B
  rw [D.total, mul_one] at hw
  have hlen : ((D.rows i).map fun x => rowMultiplicity d x.2).sum = d := by exact_mod_cast hw
  rw [hlen] at hcount
  dsimp only
  rw [hcount, mul_div_cancel_left₀ _ hp]
  unfold RequestLaw.prob
  congr! 8


/-- Finite-block simulation of the exact uniform draw gives the rational bundle law and
a strict expectation bound in machine transitions, including rows with repeated bundles. -/
-- uses: uniformBundleLaw rowDenominator_spec mass_rejection meanTime_rejection mass_partition natBits_injective
theorem exactRowFromBlocks {I : Inst} (D : RequestLaw I) (i : Fin I.n)
    (M : RandomMachine) (w : Word) {T : ℕ} (hT : 0 < T) :
    let d := rowDenominator (D.rows i)
    (∀ j < d, ∀ k, outputBy M w (· = natBits j) (T*k) =
      ∑ l ∈ Finset.range k, trialHit d l) →
    (∀ k, ∀ r : Fin T, coinMass M w (T*k + r.val) (fun c => c.state ≠ none) ≤ rejectProb d ^ k) →
    MeanTime M w < 2 * (T : ℝ≥0∞) ∧
      ∀ B, Mass M w (fun v => ∃ j ∈ Finset.range d,
        v = natBits j ∧ pickBundle d (D.rows i) j = some B) = (D.prob i (· = B) : ℝ) := by
  intro d ho ht
  have hd : 0 < d := (rowDenominator_spec _).1
  refine ⟨meanTime_rejection hd hT M w ht, ?_⟩
  intro B
  let s := (Finset.range d).filter fun j => pickBundle d (D.rows i) j = some B
  have he : (fun v => ∃ j ∈ Finset.range d,
      v = natBits j ∧ pickBundle d (D.rows i) j = some B) =
      (fun v => ∃ j ∈ s, v = natBits j) := by
    funext v
    simp only [s, Finset.mem_filter]
    grind
  have hu : ∀ j ∈ s, Mass M w (· = natBits j) = (d : ℝ)⁻¹ := by
    intro j hj
    exact mass_rejection hd hT M w _ (ho j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  rw [he, mass_partition M w s (fun j v => v = natBits j)
    (fun _ _ _ _ _ u v => natBits_injective (u.symm.trans v))]
  rw [Finset.sum_congr rfl hu, Finset.sum_filter]
  have hr : (∑ j ∈ Finset.range d,
      if pickBundle d (D.rows i) j = some B then (1 : ℝ) else 0) / d =
      (D.prob i (· = B) : ℝ) := by
    have hm := uniformBundleLaw D i B
    dsimp only at hm
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) hm
    push_cast at hcast
    rw [← hcast]
    apply congrArg (· / (d : ℝ))
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  rw [← hr, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

/-- The random part of sampling a rational row. The machine receives d-1 in
binary and emits the index. The row lookup is the deterministic function pickBundle. -/
-- uses: exactRowFromBlocks rowDenominator_spec rowWidth drawOutput drawSurvives
theorem exactRowDraw {I : Inst} (D : RequestLaw I) (i : Fin I.n) :
    let d := rowDenominator (D.rows i)
    MeanTime uniformDraw (drawInput d) <
      4 * ((requestLawBits I D).length + 1 : ℝ≥0∞) ∧
    ∀ B, Mass uniformDraw (drawInput d) (fun v => ∃ j ∈ Finset.range d,
      v = natBits j ∧ pickBundle d (D.rows i) j = some B) = (D.prob i (· = B) : ℝ) := by
  intro d
  have hd : 0 < d := (rowDenominator_spec _).1
  have ht : 0 < drawClock d := by unfold drawClock; omega
  have h := exactRowFromBlocks D i uniformDraw (drawInput d) ht (drawOutput hd) (drawSurvives hd)
  have hw : Nat.clog 2 d ≤ (requestLawBits I D).length := rowWidth D i
  have hc : 2 * drawClock d ≤ 4 * ((requestLawBits I D).length + 1) := by
    unfold drawClock
    omega
  exact ⟨h.1.trans_le (by exact_mod_cast hc), h.2⟩

open MeasureTheory ProbabilityTheory

def treeOutcome {I : Inst} (i : Fin I.n) (B S : Finset (Fin I.m)) (ω : Labeling I) : ℝ≥0∞ :=
  if rootRequests I ω i = B then orientationMass (sideSize ω i 1)
    (sideSize ω i (colorStep i)) B S else 0

-- uses: sideSize_reflect edgeMirror_spec rootRequest_fixed orientationMass_exchange labelMirror_measurePreserving
theorem treeOutcome_reflect {I : Inst} (D : RequestLaw I) (i : Fin I.n) (B S : Finset (Fin I.m))
    (hs : S ⊆ B) :
    (∫⁻ ω, treeOutcome i B S ω ∂edgeMeasure D) =
      ∫⁻ ω, treeOutcome i B (B \ S) ω ∂edgeMeasure D := by
  have hm := labelMirror_measurePreserving D i
  rw [MeasurePreserving.lintegral_map_equiv (treeOutcome (I := I) i B S)
    (reflectedLabels I i) hm]
  apply lintegral_congr
  intro ω
  have hl := sideSize_reflect ω i 1
  have hr := sideSize_reflect ω i (colorStep i)
  rw [(edgeMirror_spec i).2.1] at hl
  rw [(edgeMirror_spec i).2.2.1] at hr
  unfold treeOutcome
  rw [rootRequest_fixed, hl, hr, orientationMass_exchange _ _ B S hs]

/-- Agreement with the independently labeled tree and a uniform orientation for each
good is sufficient. This does not assume any symmetry of the output itself. -/
def SamplesTree (M : RandomMachine) (I : Inst) (D : RequestLaw I) : Prop :=
  (∀ B : Requested I, requestEvent M I D (fun R _ => R = B) =
    (edgeMeasure D {ω | rootRequests I ω = B}).toReal) ∧
  ∀ i B, 0 < D.prob i (· = B) → ∀ S ⊆ B,
    requestEvent M I D (fun R a => R i = B ∧ received I a i = S) =
    (∫⁻ ω, treeOutcome i B S ω ∂edgeMeasure D).toReal

-- uses: independentRootRequests treeOutcome_reflect requestProb_nonneg
theorem SamplesTree.reflects {M : RandomMachine} {I : Inst} {D : RequestLaw I}
    (h : SamplesTree M I D) : ReflectsRequests M I D := by
  constructor
  · intro B
    rw [h.1 B, independentRootRequests, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact ENNReal.toReal_ofReal (by exact_mod_cast requestProb_nonneg D i (· = B i))
  · intro i B hB S hs
    rw [h.2 i B hB S hs, h.2 i B hB (B \ S) Finset.sdiff_subset, treeOutcome_reflect D i B S hs]

def stops {I : Inst} (ω : Labeling I) (d : ℕ) : Prop :=
  ∀ g : Fin I.m, visits g (d+2) 1 Finset.univ ∅ ω = visits g (d+1) 1 Finset.univ ∅ ω

open Classical in
def stopDepth {I : Inst} (ω : Labeling I) : ℕ :=
  if h : ∃ d, stops ω d then Nat.find h else 0

open Classical in
def stoppedEvent {I : Inst} (ω : Labeling I) (P : Requested I → Alloc I → Prop) : ℝ≥0∞ :=
  ((Finset.univ.filter fun t : TicketVector ω (stopDepth ω) =>
      P (rootRequests I ω) (ticketAllocation t)).card : ℝ≥0∞) /
    Fintype.card (TicketVector ω (stopDepth ω))

/-- Joint request and output law of the common finite lottery. -/
def SamplesStopped (M : RandomMachine) (I : Inst) (D : RequestLaw I) : Prop :=
  ∀ P, requestEvent M I D P = (∫⁻ ω, stoppedEvent ω P ∂edgeMeasure D).toReal

-- uses: simultaneousStop
theorem stopped_ae {I : Inst} (D : RequestLaw I) (hD : D.fits) :
    ∀ᵐ ω ∂edgeMeasure D, stops ω (stopDepth ω) := by
  classical
  filter_upwards [simultaneousStop D hD] with ω h
  have he : ∃ d, stops ω d := h
  rw [stopDepth, dite_eq_left he]
  exact Nat.find_spec he

theorem stoppedRequest {I : Inst} (D : RequestLaw I) (B : Requested I) :
    (∫⁻ ω, stoppedEvent ω (fun R _ => R = B) ∂edgeMeasure D) =
      edgeMeasure D {ω | rootRequests I ω = B} := by
  classical
  let A := {ω | rootRequests I ω = B}
  have hm : Measurable (rootRequests I) :=
    Measurable.of_eval fun j => measurable_pi_apply (edgeAt j 1)
  have ha : MeasurableSet A := hm (measurableSet_singleton B)
  have h (ω : Labeling I) : stoppedEvent ω (fun R _ => R = B) =
      A.indicator (fun _ => (1:ℝ≥0∞)) ω := by
    have hX : Nonempty (TicketVector ω (stopDepth ω)) :=
      ⟨fun _ => ⟨0, by simp [ticketList]⟩⟩
    by_cases he : rootRequests I ω = B
    · have hz : (Fintype.card (TicketVector ω (stopDepth ω)) : ℝ≥0∞) ≠ 0 :=
        by exact_mod_cast (Fintype.card_pos (α := TicketVector ω (stopDepth ω))).ne'
      simpa [stoppedEvent, A, he, Set.indicator] using ENNReal.div_self hz (ENNReal.natCast_ne_top _)
    · simp [stoppedEvent, A, he, Set.indicator]
  simp_rw [h]
  rw [lintegral_indicator_const ha, one_mul]

-- uses: ticketMass_eq
theorem stoppedBundle {I : Inst} {ω : Labeling I} (h : stops ω (stopDepth ω))
    (i : Fin I.n) (B S : Finset (Fin I.m)) :
    stoppedEvent ω (fun R a => R i = B ∧ received I a i = S) =
      treeOutcome i B S ω := by
  classical
  by_cases he : rootRequests I ω i = B
  · subst B
    rw [treeOutcome, ite_eq_left rfl, ← ticketMass_eq h]
    simp [ticketMass, stoppedEvent]
  · simp [treeOutcome, stoppedEvent, he]

-- uses: stoppedRequest stopped_ae stoppedBundle
theorem SamplesStopped.tree {M : RandomMachine} {I : Inst} {D : RequestLaw I}
    (hD : D.fits) (h : SamplesStopped M I D) : SamplesTree M I D := by
  constructor
  · intro B
    rw [h, stoppedRequest]
  · intro i B _ S _
    rw [h]
    apply congrArg ENNReal.toReal
    apply lintegral_congr_ae
    filter_upwards [stopped_ae D hD] with ω hω
    exact stoppedBundle hω i B S

end
end SantaClaus
