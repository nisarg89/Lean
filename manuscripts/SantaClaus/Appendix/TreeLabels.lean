import SantaClaus.Appendix.SymmetryLaw
import SantaClaus.Appendix.TreeMoments

/-! Independent edge labels, color-preserving reflection and the population recurrence. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

/-- A reduced word in the free product of one two-element group per color. -/
abbrev ColorVertex (n : ℕ) := Monoid.CoprodI (fun _ : Fin n => Multiplicative (ZMod 2))

def colorStep {n : ℕ} (i : Fin n) : ColorVertex n :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1)

def edgeMirror {n : ℕ} (i : Fin n) : Equiv.Perm (ColorVertex n) :=
  Equiv.mulRight (colorStep i)

/-- Left multiplication traverses a colored edge. Right multiplication reflects the
whole tree, preserving every color and exchanging the ends of the distinguished edge. -/
theorem edgeMirror_spec {n : ℕ} (i : Fin n) :
    colorStep i ≠ 1 ∧ edgeMirror i 1 = colorStep i ∧ edgeMirror i (colorStep i) = 1 ∧
    Function.Involutive (edgeMirror i) ∧
    ∀ (j : Fin n) (v : ColorVertex n), edgeMirror i (colorStep j * v) =
      colorStep j * edgeMirror i v := by
  let a := Multiplicative.ofAdd (1 : ZMod 2)
  let f := Monoid.CoprodI.of (M := fun _ : Fin n => Multiplicative (ZMod 2)) (i := i)
  have hn : a ≠ 1 := by decide
  have h : a * a = 1 := by decide
  have hf : colorStep i * colorStep i = 1 := by
    change f a * f a = 1
    rw [← map_mul, h, map_one]
  refine ⟨?_, one_mul (colorStep i), hf, ?_, fun j v => mul_assoc (colorStep j) v (colorStep i)⟩
  · intro he
    apply hn
    apply Monoid.CoprodI.of_injective (M := fun _ : Fin n => Multiplicative (ZMod 2)) i
    exact he.trans (map_one f).symm
  · intro v
    change v * colorStep i * colorStep i = v
    rw [mul_assoc, hf, mul_one]

/-- Each coordinate counts the other vertices in a component on one side of a cut
edge. Its endpoint contributes one more vertex. The goods may be arbitrarily correlated. -/
abbrev BranchSizes (m : ℕ) := Fin m → ℕ

/-- Truncated expected population including the root. A is the set of allowed
colors at the starting vertex. After any first step j we exclude its back edge. -/
def branchExpected {n : ℕ} (p : Fin n → ℝ) : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 1
  | d+1, A => 1 + ∑ j ∈ A, p j * branchExpected p d (Finset.univ.erase j)

-- uses: twoGenerationContraction
theorem branchExpected_bound {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1) (d : ℕ) (A : Finset (Fin n)) :
    branchExpected p d A ≤ 2 * (n : ℝ) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hA (s : Finset (Fin n)) : ∑ i ∈ s, p i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => hp j)).trans ht
  induction d using Nat.strong_induction_on generalizing A with
  | h d ih =>
    match d with
    | 0 => rw [branchExpected]; linarith
    | 1 =>
      simp only [branchExpected, mul_one]
      linarith [hA A]
    | d+2 =>
      let s := fun j : Fin n => Finset.univ.erase j
      let N := 2 * (n:ℝ)
      have hN : 0 ≤ N := by unfold N; positivity
      have hchild (j : Fin n) : branchExpected p (d+1) (s j) ≤
          1 + (∑ i ∈ s j, p i) * N := by
        rw [branchExpected, Finset.sum_mul]
        exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih d (by omega) _) (hp i))
      calc
        _ = 1 + ∑ j ∈ A, p j * branchExpected p (d+1) (s j) := by rw [branchExpected]
        _ ≤ 1 + ∑ j ∈ A, p j * (1 + (∑ i ∈ s j, p i) * N) :=
          add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hchild j) (hp j))
        _ = 1 + ((∑ j ∈ A, p j) + (∑ j ∈ A, p j * (∑ i ∈ s j, p i)) * N) := by
          simp_rw [mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ 1 + (1 + (1 - 1/(n:ℝ)) * N) := add_le_add le_rfl
          (add_le_add (hA A) (mul_le_mul_of_nonneg_right (twoGenerationContraction hn p hp ht A) hN))
        _ = 2 * (n:ℝ) := by unfold N; field_simp; ring

theorem requestProb_nonneg {I : Inst} (D : RequestLaw I) (i : Fin I.n)
    (P : Finset (Fin I.m) → Prop) : 0 ≤ D.prob i P := by
  unfold RequestLaw.prob
  apply List.sum_nonneg
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split
  · exact D.pos i y hy
  · exact le_rfl

-- uses: branchExpected_bound requestProb_nonneg
theorem expectedLabelQueries {I : Inst} (D : RequestLaw I) (hD : D.fits) (d : ℕ) :
    ∑ g : Fin I.m, (I.n : ℝ) *
      branchExpected (fun i => (D.prob i (g ∈ ·) : ℝ)) d Finset.univ ≤
        2 * (I.m : ℝ) * I.n ^ 2 := by
  have hbound (g : Fin I.m) :
      branchExpected (fun i => (D.prob i (g ∈ ·) : ℝ)) d Finset.univ ≤ 2 * I.n :=
    branchExpected_bound I.hn _ (fun i => by exact_mod_cast requestProb_nonneg D i (g ∈ ·))
      (by exact_mod_cast hD g) _ _
  calc
    _ ≤ ∑ _ : Fin I.m, (I.n : ℝ) * (2 * I.n) :=
      Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hbound g) (by positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

open MeasureTheory ProbabilityTheory

/-- Use one coordinate for an undirected edge, so that traversing the same edge in
either direction, for any good, always reads the same label. -/
abbrev ColorEdge (n : ℕ) := {e : Fin n × Sym2 (ColorVertex n) //
  ∃ v, e.2 = s(v, colorStep e.1 * v)}

def edgeAt {n : ℕ} (j : Fin n) (v : ColorVertex n) : ColorEdge n :=
  ⟨(j, s(v, colorStep j * v)), v, rfl⟩

-- uses: edgeMirror_spec
theorem edgeAt_back {n : ℕ} (j : Fin n) (v : ColorVertex n) :
    edgeAt j (colorStep j * v) = edgeAt j v := by
  have h : colorStep j * colorStep j = 1 := (edgeMirror_spec j).2.2.1
  apply Subtype.ext
  change (j, s(colorStep j * v, colorStep j * (colorStep j * v))) =
    (j, s(v, colorStep j * v))
  rw [← mul_assoc, h, one_mul, Sym2.eq_swap]

def edgePermutation {n : ℕ} (i : Fin n) : Equiv.Perm (ColorEdge n) := by
  let f : ColorEdge n → ColorEdge n := fun e =>
    ⟨(e.val.1, Sym2.map (edgeMirror i) e.val.2), by
      obtain ⟨v, hv⟩ := e.property
      refine ⟨edgeMirror i v, ?_⟩
      change Sym2.map (edgeMirror i) e.val.2 = s(edgeMirror i v, colorStep e.val.1 * edgeMirror i v)
      rw [hv, Sym2.map_mk, (edgeMirror_spec i).2.2.2.2]⟩
  have hinv : Function.Involutive f := by
    intro e
    obtain ⟨v, hv⟩ := e.property
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change Sym2.map (edgeMirror i) (Sym2.map (edgeMirror i) e.val.2) = e.val.2
      rw [hv, Sym2.map_mk, Sym2.map_mk, (edgeMirror_spec i).2.2.2.1 v,
        (edgeMirror_spec i).2.2.2.1 _]
  exact ⟨f, f, hinv, hinv⟩

-- uses: edgeMirror_spec
theorem edgePermutation_map {n : ℕ} (i j : Fin n) (v : ColorVertex n) :
    edgePermutation i (edgeAt j v) = edgeAt j (edgeMirror i v) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change Sym2.map (edgeMirror i) s(v, colorStep j * v) = _
  rw [Sym2.map_mk, (edgeMirror_spec i).2.2.2.2]
  rfl

-- uses: edgeMirror_spec
theorem edgePermutation_fixed {n : ℕ} (i : Fin n) :
    edgePermutation i (edgeAt i 1) = edgeAt i 1 := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change Sym2.map (edgeMirror i) s(1, colorStep i * 1) = s(1, colorStep i * 1)
  rw [mul_one, Sym2.map_mk, (edgeMirror_spec i).2.1, (edgeMirror_spec i).2.2.1, Sym2.eq_swap]

abbrev Labeling (I : Inst) := ColorEdge I.n → Finset (Fin I.m)

def requestPMF {I : Inst} (D : RequestLaw I) (i : Fin I.n) : PMF (Finset (Fin I.m)) :=
  PMF.ofFintype (fun B => ENNReal.ofReal (D.prob i (· = B) : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (by intro B _; exact_mod_cast requestProb_nonneg D i (· = B)),
      requestRowTotal, ENNReal.ofReal_one])

def edgeMeasure {I : Inst} (D : RequestLaw I) : Measure (Labeling I) :=
  Measure.infinitePi fun e : ColorEdge I.n => (requestPMF D e.val.1).toMeasure

def reflectedLabels (I : Inst) (i : Fin I.n) : Labeling I ≃ᵐ Labeling I :=
  MeasurableEquiv.piCongrLeft (fun _ => Finset (Fin I.m)) (edgePermutation i)

def rootRequests (I : Inst) (ω : Labeling I) : Requested I :=
  fun j => ω (edgeAt j 1)

-- uses: requestRowTotal requestProb_nonneg
theorem independentRootRequests {I : Inst} (D : RequestLaw I) (B : Requested I) :
    edgeMeasure D {ω | rootRequests I ω = B} =
      ∏ i, ENNReal.ofReal (D.prob i (· = B i) : ℝ) := by
  let μ := fun e : ColorEdge I.n => (requestPMF D e.val.1).toMeasure
  have hInd : iIndepFun (fun e (ω : Labeling I) => ω e) (edgeMeasure D) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have hinj : Function.Injective (fun i : Fin I.n => edgeAt i 1) :=
    fun _ _ e => congrArg (fun a => a.val.1) e
  have hroot := hInd.precomp hinj
  have he : (edgeMeasure D).map (rootRequests I) =
      Measure.infinitePi (fun i => (requestPMF D i).toMeasure) := by
    have h := hroot.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply _)
    simp only [edgeMeasure, Measure.infinitePi_map_eval] at h
    exact h
  have hm : Measurable (rootRequests I) := Measurable.of_eval (fun j => measurable_pi_apply (edgeAt j 1))
  have hh := Measure.map_apply (μ := edgeMeasure D) hm (measurableSet_singleton B)
  rw [he, Measure.infinitePi_singleton_of_fintype] at hh
  refine hh.symm.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

-- uses: requestRowTotal
theorem labelMirror_measurePreserving {I : Inst} (D : RequestLaw I) (i : Fin I.n) :
    MeasurePreserving (reflectedLabels I i) (edgeMeasure D) (edgeMeasure D) := by
  refine ⟨(reflectedLabels I i).measurable, ?_⟩
  exact Measure.infinitePi_map_piCongrLeft
    (fun e : ColorEdge I.n => (requestPMF D e.val.1).toMeasure) (edgePermutation i)

-- uses: edgePermutation_fixed
theorem rootRequest_fixed {I : Inst} (ω : Labeling I) (i : Fin I.n) :
    rootRequests I (reflectedLabels I i ω) i = rootRequests I ω i := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Finset (Fin I.m))
    (edgePermutation i) ω (edgeAt i 1)
  rw [edgePermutation_fixed] at h
  exact h

-- uses: rootRequest_fixed labelMirror_measurePreserving
theorem conditionalLabelReflection {I : Inst} (D : RequestLaw I) (i : Fin I.n)
    (B : Finset (Fin I.m)) (A : Set (Labeling I)) (hA : MeasurableSet A) :
    edgeMeasure D {ω | rootRequests I ω i = B ∧ reflectedLabels I i ω ∈ A} =
      edgeMeasure D {ω | rootRequests I ω i = B ∧ ω ∈ A} := by
  let C : Set (Labeling I) := {ω | rootRequests I ω i = B ∧ ω ∈ A}
  have hC : MeasurableSet C := by
    have h : MeasurableSet {ω : Labeling I | rootRequests I ω i = B} :=
      measurableSet_eq_fun (measurable_pi_apply (edgeAt i 1)) measurable_const
    exact h.inter hA
  have hm := (labelMirror_measurePreserving D i).measure_preimage hC.nullMeasurableSet
  simpa only [C, Set.preimage_ofPred_eq, rootRequest_fixed] using hm

/-- Retain only edges containing the good and remove the distinguished edge. -/
def afterCut {I : Inst} (ω : Labeling I) (i : Fin I.n) (g : Fin I.m)
    (v w : ColorVertex I.n) : Prop :=
  ∃ j, w = colorStep j * v ∧ edgeAt j v ≠ edgeAt i 1 ∧ g ∈ ω (edgeAt j v)

/-- Count all other vertices in the same component after the cut. Infinite components
use the default value of Nat.card, and the runtime proof must exclude them almost surely. -/
def sideSize {I : Inst} (ω : Labeling I) (i : Fin I.n) (o : ColorVertex I.n) : BranchSizes I.m :=
  fun g => Nat.card {v : ColorVertex I.n // Relation.ReflTransGen (afterCut ω i g) o v ∧ v ≠ o}

-- uses: edgePermutation_fixed edgePermutation_map edgeMirror_spec
theorem afterCut_reflect {I : Inst} (ω : Labeling I) (i : Fin I.n) (g : Fin I.m)
    (v w : ColorVertex I.n) :
    afterCut ω i g v w ↔ afterCut (reflectedLabels I i ω) i g (edgeMirror i v) (edgeMirror i w) := by
  have he (j : Fin I.n) : edgeAt j (edgeMirror i v) ≠ edgeAt i 1 ↔ edgeAt j v ≠ edgeAt i 1 := by
    conv_lhs => rw [← edgePermutation_map, ← edgePermutation_fixed i]
    exact not_congr (edgePermutation i).injective.eq_iff
  have hw (j : Fin I.n) : reflectedLabels I i ω (edgeAt j (edgeMirror i v)) = ω (edgeAt j v) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Finset (Fin I.m))
      (edgePermutation i) ω (edgeAt j v)
    rw [edgePermutation_map] at h
    exact h
  simp only [afterCut, ← (edgeMirror_spec i).2.2.2.2, (edgeMirror i).injective.eq_iff, he, hw]

-- uses: afterCut_reflect
theorem sideSize_reflect {I : Inst} (ω : Labeling I) (i : Fin I.n) (o : ColorVertex I.n) :
    sideSize (reflectedLabels I i ω) i (edgeMirror i o) = sideSize ω i o := by
  funext g
  let e := edgeMirror i
  have hf : afterCut ω i g ≤ Function.onFun (afterCut (reflectedLabels I i ω) i g) e :=
    fun v w => (afterCut_reflect ω i g v w).mp
  have hb : afterCut (reflectedLabels I i ω) i g ≤ Function.onFun (afterCut ω i g) e.symm := by
    intro v w hv
    apply (afterCut_reflect ω i g (e.symm v) (e.symm w)).mpr
    change afterCut _ _ _ (e (e.symm v)) (e (e.symm w))
    simpa using hv
  unfold sideSize
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro v
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨Relation.ReflTransGen.lift e hf o v h, e.injective.ne hv⟩
  · rintro ⟨h, hv⟩
    have h' : Relation.ReflTransGen (afterCut ω i g) (e.symm (e o)) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm hb (e o) (e v) h
    exact ⟨by simpa using h', fun he => hv (congrArg e he)⟩

end
end SantaClaus
