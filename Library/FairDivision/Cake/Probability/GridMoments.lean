import Mathlib.Order.Interval.Finset.Fin
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Rank symmetry for random grid moments

A chamber specifies the increasing order of all labels. Relabeling iid
coordinates gives the chambers equal mass; permuting positions then gives
all subsets of marked ranks of the same size equal mass.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.GridMoments

open MeasureTheory Set
open scoped ENNReal Function BigOperators

variable {ι α : Type*} [Fintype ι] [LinearOrder α] [MeasurableSpace α] [TopologicalSpace α]
  [SecondCountableTopology α] [OrderClosedTopology α] [BorelSpace α]

/-- The iid law on a finite label set. -/
abbrev iid (μ : Measure α) (ι : Type*) [Fintype ι] : Measure (ι → α) :=
  Measure.pi fun _ => μ

variable {N : ℕ}

/-- Strict order with labels listed by increasing rank. -/
def chamber (e : Fin N ≃ ι) : Set (ι → α) := {x | StrictMono (x ∘ e)}

omit [Fintype ι] in
theorem measurableSet_chamber (e : Fin N ≃ ι) : MeasurableSet (chamber (α := α) e) := by
  classical
  have heq : chamber (α := α) e = ⋂ (i : Fin N) (j : Fin N) (_ : i < j),
      {x : ι → α | x (e i) < x (e j)} := by ext; simp [chamber, StrictMono]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

omit [Fintype ι] [MeasurableSpace α] [TopologicalSpace α] [SecondCountableTopology α]
  [OrderClosedTopology α] [BorelSpace α] in
private theorem chamber_unique {e f : Fin N ≃ ι} {x : ι → α}
    (he : x ∈ chamber e) (hf : x ∈ chamber f) : e = f := by
  let p := f.trans e.symm
  have he' : StrictMono (x ∘ e) := he
  have hf' : Monotone ((x ∘ e) ∘ p) := by
    simpa [p, Function.comp_def] using hf.monotone
  have h := Tuple.unique_monotone (σ := Equiv.refl _) (τ := p) he'.monotone hf'
  apply Equiv.ext
  intro i
  have hi := he'.injective (congrFun h i)
  simpa [p] using congrArg e hi

omit [Fintype ι] [MeasurableSpace α] [TopologicalSpace α] [SecondCountableTopology α]
  [OrderClosedTopology α] [BorelSpace α] in
private theorem exists_chamber (e : Fin N ≃ ι) {x : ι → α} (hx : Function.Injective x) :
    ∃ f : Fin N ≃ ι, x ∈ chamber f := by
  let p := Tuple.sort (x ∘ e)
  refine ⟨p.trans e, ?_⟩
  have h : StrictMono ((x ∘ e) ∘ p) :=
    (Tuple.monotone_sort (x ∘ e)).strictMono_of_injective
      (hx.comp (e.injective.comp p.injective))
  exact h

private theorem chamber_measure_eq (μ : Measure α) [IsProbabilityMeasure μ]
    (e f : Fin N ≃ ι) : iid μ ι (chamber e) = iid μ ι (chamber f) := by
  let p := f.symm.trans e
  let T := MeasurableEquiv.piCongrLeft (fun _ : ι => α) p
  have hT : MeasurePreserving T (iid μ ι) (iid μ ι) :=
    measurePreserving_piCongrLeft (fun _ : ι => μ) p
  have hpre : T ⁻¹' chamber e = chamber f := by
    ext x
    change StrictMono (fun i => T x (e i)) ↔ StrictMono (fun i => x (f i))
    have hfun (i : Fin N) : T x (e i) = x (f i) := by
      simpa [T, p] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => α) p x (f i)
    simp only [hfun]
  rw [← hpre, ← Measure.map_apply hT.measurable (measurableSet_chamber e), hT.map_eq]

/-- The ranks occupied by the specified marked labels in a chamber. -/
def markedRanks (marked : Finset ι) (e : Fin N ≃ ι) : Finset (Fin N) :=
  marked.map e.symm.toEmbedding

omit [Fintype ι] in
@[simp] theorem mem_markedRanks {marked : Finset ι} {e : Fin N ≃ ι} {i : Fin N} :
    i ∈ markedRanks marked e ↔ e i ∈ marked := by
  classical
  simp [markedRanks, Finset.mem_map_equiv]

/-- Rank event, defined using strict chambers (tied tuples are excluded). -/
def rankEvent (marked : Finset ι) (s : Finset (Fin N)) : Set (ι → α) :=
  ⋃ e : {e : Fin N ≃ ι // markedRanks marked e = s}, chamber e.val

omit [Fintype ι] in
private theorem measurableSet_rankEvent (marked : Finset ι) (s : Finset (Fin N)) :
    MeasurableSet (rankEvent (α := α) marked s) := by
  classical
  exact MeasurableSet.iUnion fun e => measurableSet_chamber e.val

omit [Fintype ι] in
private theorem rankFiber_card_eq (marked : Finset ι) {s t : Finset (Fin N)}
    (hst : s.card = t.card) :
    Nat.card {e : Fin N ≃ ι // markedRanks marked e = s} =
      Nat.card {e : Fin N ≃ ι // markedRanks marked e = t} := by
  classical
  let a : s ≃ t := Fintype.equivOfCardEq (by simpa using hst)
  let b : {i : Fin N // i ∉ s} ≃ {i : Fin N // i ∉ t} :=
    Fintype.equivOfCardEq (by simp [hst])
  let p : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (fun i => i ∈ s)).symm.trans
      ((a.sumCongr b).trans (Equiv.sumCompl (fun i => i ∈ t)))
  have hp (i : Fin N) : p i ∈ t ↔ i ∈ s := by
    by_cases hi : i ∈ s
    · simp [p, Equiv.sumCompl_symm_apply_of_pos hi, hi]
    · have hb := (b ⟨i, hi⟩).property
      simp [p, Equiv.sumCompl_symm_apply_of_neg hi, hi, hb]
  apply Nat.card_congr
  refine (Equiv.equivCongr p (Equiv.refl ι)).subtypeEquiv fun e => ?_
  simp only [Finset.ext_iff, mem_markedRanks]
  constructor
  · intro h i
    change e (p.symm i) ∈ marked ↔ i ∈ t
    rw [h, ← hp, Equiv.apply_symm_apply]
  · intro h i
    specialize h (p i)
    change e (p.symm (p i)) ∈ marked ↔ p i ∈ t at h
    simpa only [Equiv.symm_apply_apply, hp] using h

/-- Every specified subset of ranks occupied by the marked labels has equal
probability. The argument works for any finite number of probes. -/
theorem rankEvent_measure (μ : Measure α) [IsProbabilityMeasure μ]
    (base : Fin N ≃ ι) (marked : Finset ι) {s : Finset (Fin N)} (hs : s.card = marked.card)
    (hties : ∀ᵐ x ∂iid μ ι, Function.Injective x) :
    iid μ ι (rankEvent marked s) = ((N.choose marked.card : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let A := iid μ ι
  let C : Finset (Finset (Fin N)) := Finset.univ.powersetCard marked.card
  let _ := Fintype.ofFinite (Fin N ≃ ι)
  have hfiber (t : Finset (Fin N)) : A (rankEvent marked t) =
      (Nat.card {e : Fin N ≃ ι // markedRanks marked e = t} : ℝ≥0∞) * A (chamber base) := by
    unfold rankEvent
    rw [measure_iUnion, tsum_fintype]
    · change (∑ e : {e : Fin N ≃ ι // markedRanks marked e = t},
        iid μ ι (chamber e.val)) = _
      simp_rw [chamber_measure_eq μ _ base]
      simp [A, Nat.card_eq_fintype_card, nsmul_eq_mul]
    · intro e f hef
      rw [Function.onFun, Set.disjoint_left]
      exact fun _ he hf => hef (Subtype.ext (chamber_unique he hf))
    · exact fun e => measurableSet_chamber e.val
  have hd : Pairwise (Disjoint on fun t : C => rankEvent (α := α) marked t.val) := by
    intro u v huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hy
    have h := chamber_unique he hf
    exact huv (Subtype.ext (e.property.symm.trans (h ▸ f.property)))
  have hcov : (⋃ t : C, rankEvent (α := α) marked t.val) =ᵐ[A] univ := by
    filter_upwards [hties] with x hx
    obtain ⟨e, he⟩ := exists_chamber base hx
    apply propext
    change x ∈ (⋃ t : C, rankEvent (α := α) marked t.val) ↔ True
    apply iff_true_intro
    apply Set.mem_iUnion.mpr
    refine ⟨⟨markedRanks marked e, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_map _⟩⟩, ?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨e, rfl⟩, he⟩
  have hsum := measure_iUnion (μ := A) hd (fun t => measurableSet_rankEvent marked t.val)
  rw [measure_congr hcov, measure_univ, tsum_fintype] at hsum
  have heq (t : C) : A (rankEvent marked t.val) = A (rankEvent marked s) := by
    rw [hfiber, hfiber,
      rankFiber_card_eq marked ((Finset.mem_powersetCard.mp t.property).2.trans hs.symm)]
  simp_rw [heq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe, C,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsum
  have hle : marked.card ≤ N := by simpa [hs] using Finset.card_le_univ s
  have hne : (N.choose marked.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  have htop : (N.choose marked.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_right_inj hne htop).mp
  rw [← hsum, ENNReal.mul_inv_cancel hne htop]

/-- An atomless marginal gives a tie-free augmented sample. -/
theorem ae_injective_iid (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂iid μ ι, Function.Injective x := by
  classical
  have hdiag : MeasurableSet {z : α × α | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hzero : μ.prod μ {z : α × α | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply hdiag]
    have hfiber (x : α) : Prod.mk x ⁻¹' {z : α × α | z.1 = z.2} = {x} := by
      ext y; simp [eq_comm]
    simp only [hfiber, measure_singleton, lintegral_zero]
  have hind := ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => μ)
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hpairs : ∀ i j : ι, ∀ᵐ x ∂iid μ ι, i ≠ j → x i ≠ x j := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
    have hi := measurable_pi_apply (X := fun _ : ι => α) i
    have hj := measurable_pi_apply (X := fun _ : ι => α) j
    have hmap := (hind.indepFun hij).map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable
    change (iid μ ι).map (fun x => (x i, x j)) =
      ((iid μ ι).map (fun x => x i)).prod ((iid μ ι).map (fun x => x j)) at hmap
    rw [(measurePreserving_eval (fun _ : ι => μ) i).map_eq,
      (measurePreserving_eval (fun _ : ι => μ) j).map_eq] at hmap
    rw [← hmap, Measure.map_apply (hi.prodMk hj) hdiag] at hzero
    exact (measure_eq_zero_iff_ae_notMem.mp hzero).mono (fun _ hx _ => hx)
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hpairs i))]
    with x hx
  intro i j h
  by_contra hij
  exact hx i j hij h

/-- The gap numbered `j` consists of the points with `j` cuts strictly below them.
It includes right endpoints instead of left endpoints, which is immaterial for
atomless measures. The two outer gaps require no chosen endpoints. -/
def gap {n : ℕ} (x : Fin n → α) (j : Fin (n + 1)) : Set α :=
  {y | (Finset.univ.filter fun i => x i < y).card = j.val}

private def probeLabels (n : ℕ) : Finset (Fin n ⊕ Fin 3) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

private def probeBlock {n : ℕ} (j : Fin (n + 1)) : Finset (Fin (n + 3)) :=
  Finset.Icc ⟨j.val, by omega⟩ ⟨j.val + 2, by omega⟩

@[simp] private theorem mem_probeLabels {n : ℕ} {i : Fin n ⊕ Fin 3} :
    i ∈ probeLabels n ↔ ∃ p, i = Sum.inr p := by
  simp [probeLabels, eq_comm]

@[simp] private theorem mem_probeBlock {n : ℕ} {j : Fin (n + 1)} {r : Fin (n + 3)} :
    r ∈ probeBlock j ↔ j.val ≤ r.val ∧ r.val ≤ j.val + 2 := by
  simp [probeBlock, Fin.le_def]

private theorem card_probeBlock {n : ℕ} (j : Fin (n + 1)) : (probeBlock j).card = 3 := by
  simp only [probeBlock, Fin.card_Icc]
  omega

omit [MeasurableSpace α] [TopologicalSpace α] [SecondCountableTopology α]
  [OrderClosedTopology α] [BorelSpace α] in
private theorem count_left_eq {n : ℕ} (z : (Fin n ⊕ Fin 3) → α)
    (e : Fin (n + 3) ≃ Fin n ⊕ Fin 3) (he : StrictMono (z ∘ e)) (r : Fin (n + 3)) :
    (Finset.univ.filter fun i => z (.inl i) < z (e r)).card =
      ((Finset.Iio r).filter fun s => s ∉ markedRanks (probeLabels n) e).card := by
  let emb : Fin n ↪ Fin (n + 3) := (⟨Sum.inl, Sum.inl_injective⟩ : Fin n ↪ Fin n ⊕ Fin 3).trans
    e.symm.toEmbedding
  rw [← Finset.card_map emb]
  congr 1
  ext s
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_Iio, mem_markedRanks, mem_probeLabels]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change z (.inl i) < z (e r) at hi
    have hs : e (emb i) = Sum.inl i := e.apply_symm_apply _
    exact ⟨he.lt_iff_lt.mp (by simpa [Function.comp_def, hs] using hi), by simp [hs]⟩
  · intro ⟨hs, hm⟩
    cases h : e s with
    | inl i =>
      refine ⟨i, ?_, e.injective ((e.apply_symm_apply _).trans h.symm)⟩
      simpa [Function.comp_def, h] using he hs
    | inr p => exact (hm ⟨p, h⟩).elim

omit [MeasurableSpace α] [TopologicalSpace α] [SecondCountableTopology α]
  [OrderClosedTopology α] [BorelSpace α] in
private theorem probe_block_iff {n : ℕ} (z : (Fin n ⊕ Fin 3) → α)
    (e : Fin (n + 3) ≃ Fin n ⊕ Fin 3) (he : StrictMono (z ∘ e)) (j : Fin (n + 1)) :
    markedRanks (probeLabels n) e = probeBlock j ↔
      ∀ p : Fin 3, z (.inr p) ∈ gap (fun i => z (.inl i)) j := by
  classical
  let S := markedRanks (probeLabels n) e
  have hcard : S.card = 3 := by simp [S, markedRanks, probeLabels]
  have hr (p : Fin 3) : e.symm (.inr p) ∈ S := by simp [S]
  change S = probeBlock j ↔ _
  constructor
  · intro h p
    let r := e.symm (.inr p)
    have hrb : r ∈ probeBlock j := h ▸ hr p
    have hrv := mem_probeBlock.mp hrb
    unfold gap
    change (Finset.univ.filter fun i => z (.inl i) < z (.inr p)).card = j.val
    have hre : e r = Sum.inr p := e.apply_symm_apply _
    rw [← hre, count_left_eq z e he]
    change ((Finset.Iio r).filter fun s => s ∉ S).card = j.val
    rw [h]
    have hfilter : (Finset.Iio r).filter (fun s => s ∉ probeBlock j) =
        Finset.Iio (⟨j.val, by omega⟩ : Fin (n + 3)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Iio, mem_probeBlock, Fin.lt_def]
      omega
    rw [hfilter, Fin.card_Iio]
  · intro h
    apply Finset.eq_of_subset_of_card_le _ (by rw [card_probeBlock, hcard])
    intro r hrs
    obtain ⟨p, hp⟩ := mem_probeLabels.mp (mem_markedRanks.mp hrs)
    have hc := count_left_eq z e he r
    rw [hp] at hc
    have hj : ((Finset.Iio r).filter fun s => s ∉ S).card = j.val := hc.symm.trans (h p)
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Iio r) (· ∈ S)
    rw [Fin.card_Iio, hj] at hsplit
    have hsub : (Finset.Iio r).filter (· ∈ S) ⊆ S.erase r := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Iio] at hs
      exact Finset.mem_erase.mpr ⟨hs.1.ne, hs.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hrs, hcard] at hle
    exact mem_probeBlock.mpr (by omega)

private theorem measurable_count_lt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {f : Fin n → Ω → α} {g : Ω → α} (hf : ∀ i, Measurable (f i)) (hg : Measurable g) :
    Measurable (fun x => (Finset.univ.filter fun i => f i x < g x).card) := by
  have heq : (fun x => (Finset.univ.filter fun i => f i x < g x).card) =
      (fun x => ∑ i, if f i x < g x then (1 : ℕ) else 0) := by
    funext x
    exact (Finset.sum_boole (fun i => f i x < g x) Finset.univ).symm
  rw [heq]
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.ite (measurableSet_lt (hf i) hg) measurable_const

/-- Exact cubed mass of each gap in an iid atomless sample. In particular this
applies to any atomless probability measure on the unit interval. -/
theorem rank_grid_moments (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (j : Fin (n + 1)) :
    (∫⁻ x, (μ (gap x j)) ^ 3 ∂iid μ (Fin n)) =
      (((n + 3).choose 3 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let Z := Fin n ⊕ Fin 3
  let base : Fin (n + 3) ≃ Z := finSumFinEquiv.symm
  let E : Set (Z → α) := {z | ∀ p : Fin 3, z (.inr p) ∈ gap (fun i => z (.inl i)) j}
  have hE : MeasurableSet E := by
    rw [show E = (⋂ p : Fin 3, {z : Z → α | z (.inr p) ∈ gap (fun i => z (.inl i)) j}) by
      ext z; simp [E]]
    apply MeasurableSet.iInter
    intro p
    exact measurableSet_eq_fun (measurable_count_lt (fun i => measurable_pi_apply (Sum.inl i))
      (measurable_pi_apply (Sum.inr p))) measurable_const
  have ht := ae_injective_iid (ι := Z) μ
  have hae : E =ᵐ[iid μ Z] rankEvent (probeLabels n) (probeBlock j) := by
    filter_upwards [ht] with z hz
    obtain ⟨e, he⟩ := exists_chamber base hz
    apply propext
    change (∀ p : Fin 3, z (.inr p) ∈ gap (fun i => z (.inl i)) j) ↔
      z ∈ rankEvent (probeLabels n) (probeBlock j)
    rw [← probe_block_iff z e he]
    constructor
    · intro h; exact Set.mem_iUnion.mpr ⟨⟨e, h⟩, he⟩
    · intro h
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp h
      exact chamber_unique he hf ▸ f.property
  have hprob : iid μ Z E = (((n + 3).choose 3 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [measure_congr hae, rankEvent_measure μ base _ (by simp [card_probeBlock, probeLabels]) ht]
    simp [probeLabels]
  let T := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Z => α)).symm
  have hT : MeasurePreserving T ((iid μ (Fin n)).prod (iid μ (Fin 3))) (iid μ Z) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : Z => μ)
  have hsection (x : Fin n → α) :
      Prod.mk x ⁻¹' (T ⁻¹' E) = univ.pi (fun _ : Fin 3 => gap x j) := by
    ext y
    change (∀ p : Fin 3, y p ∈ gap x j) ↔ y ∈ univ.pi (fun _ : Fin 3 => gap x j)
    simp [Set.mem_pi]
  rw [← hprob, ← hT.map_eq, Measure.map_apply hT.measurable hE,
    Measure.prod_apply (hT.measurable hE)]
  simp_rw [hsection, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [MeasurableSpace α] [TopologicalSpace α] [SecondCountableTopology α]
  [OrderClosedTopology α] [BorelSpace α] in
/-- The rank-defined gap has the usual sorted-cut description, including both
outer gaps. Any permutation that sorts the original cuts may be used. -/
theorem mem_gap_iff_sorted {n : ℕ} {x : Fin n → α} {e : Equiv.Perm (Fin n)}
    (he : Monotone (x ∘ e)) (j : Fin (n + 1)) (y : α) :
    y ∈ gap x j ↔ ∀ i : Fin n, x (e i) < y ↔ i.val < j.val := by
  let S := Finset.univ.filter fun i => x i < y
  let T := Finset.univ.filter fun i => x (e i) < y
  have hc : T.card = S.card := Finset.card_bijective e e.bijective (by simp [S, T])
  have hh (i : Fin n) : i.val < S.card ↔ x (e i) < y := by
    rw [← hc]
    exact Tuple.lt_card_lt_iff_apply_lt_of_monotone he
  change S.card = j.val ↔ _
  constructor
  · intro h i; rw [← h]; exact (hh i).symm
  · intro h
    have hb : S.card ≤ n := by simpa using Finset.card_le_univ S
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let i : Fin n := ⟨S.card, by omega⟩
      exact (Nat.lt_irrefl _) ((hh i).2 ((h i).2 hlt))
    · let i : Fin n := ⟨j.val, by omega⟩
      exact (Nat.lt_irrefl _) ((h i).1 ((hh i).1 hgt))

/-- Gap mass is measurable in the original sample. -/
theorem measurable_gap_mass (μ : Measure α) [IsFiniteMeasure μ] {n : ℕ} (j : Fin (n + 1)) :
    Measurable (fun x : Fin n → α => μ (gap x j)) := by
  let E : Set ((Fin n → α) × α) := {z | z.2 ∈ gap z.1 j}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (measurable_count_lt (fun i => (measurable_pi_apply i).comp measurable_fst) measurable_snd)
    measurable_const
  exact measurable_measure_prodMk_left hE

end FairDivision.Cake.GridMoments
