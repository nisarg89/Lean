import FairDivision.Cake.Geometry.UniformInterval
import RandomizedProportionalCake.Lower.Geometry
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp

/-!
# Hard-family measures

Goods valuations use scaled restrictions of unit interval volume. Burnt valuations
reflect only after restricting to the guard, where clipping is inactive.
The block-support theorem records the masses of all guards, and the local
prefix/suffix formulas describe the evaluations inside them.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.HardMeasures

open FairDivision.Cake

open Geometry MeasureTheory Set FairDivision.Cake.UniformInterval
open scoped ENNReal BigOperators

variable {n : ℕ}

abbrev Table (n : ℕ) := Fin n → Equiv.Perm (Fin n)

def goodsMass (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def burntMass (n : ℕ) : ℝ := 1 / ((n : ℝ) - 1)
def leftMass (i : Fin n) : ℝ := (i.val + 1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
def rightMass (i : Fin n) : ℝ := goodsMass n - leftMass i

def publicBumpRight (n : ℕ) : Point := Set.projIcc 0 1 zero_le_one (epsilon n / 2)

def goodsColumn (T : Table n) (p : Agent n) (i : Fin n) : Measure Point :=
  let k := T i p
  uniformMass (bumpLeft i k) (slotPoint i k) (leftMass i) +
    uniformMass (slotPoint i k) (bumpRight i k) (rightMass i)

def goodsMeasure (T : Table n) (p : Agent n) : Measure Point :=
  uniformMass 0 (publicBumpRight n) (goodsMass n) + ∑ i : Fin n, goodsColumn T p i

def reflectedColumn (T : Table n) (p : Agent n) (i : Fin n) : Measure Point :=
  if i.val + 1 < n then ((goodsMeasure T p).restrict (guard i.succ)).map (reflect i.succ)
  else 0

def burntMeasure (T : Table n) (p : Agent n) : Measure Point :=
  ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) - 1)) • ∑ i : Fin n, reflectedColumn T p i

def measureFor (kind : Kind) (T : Table n) (p : Agent n) : Measure Point :=
  match kind with
  | .cake => goodsMeasure T p
  | .burntCake => burntMeasure T p

private theorem proj_val {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (Set.projIcc 0 1 zero_le_one x).val = x := by
  rw [Set.projIcc_of_mem zero_le_one hx]

theorem measurable_reflect (j : Block n) : Measurable (reflect j) := by
  apply Continuous.measurable
  change Continuous (fun x : Point => Set.projIcc 0 1 zero_le_one
    ((guardLeft j).val + (guardRight j).val - x.val))
  exact continuous_projIcc.comp (continuous_const.sub continuous_subtype_val)

private theorem reflect_arg_mem (j : Block n) {x : Point} (hx : x ∈ guard j) :
    (guardLeft j).val + (guardRight j).val - x.val ∈
      Icc (guardLeft j).val (guardRight j).val := by
  have hl : (guardLeft j).val ≤ x.val := hx.1
  have hr : x.val ≤ (guardRight j).val := hx.2
  exact ⟨by linarith, by linarith⟩

theorem reflect_val (j : Block n) {x : Point} (hx : x ∈ guard j) :
    (reflect j x).val = (guardLeft j).val + (guardRight j).val - x.val := by
  obtain ⟨hl, hr⟩ := reflect_arg_mem j hx
  exact proj_val ⟨(guardLeft j).property.1.trans hl, hr.trans (guardRight j).property.2⟩

theorem reflect_mem_involutive (j : Block n) {x : Point} (hx : x ∈ guard j) :
    reflect j x ∈ guard j ∧ reflect j (reflect j x) = x := by
  have hm : reflect j x ∈ guard j := by
    change (reflect j x).val ∈ Icc (guardLeft j).val (guardRight j).val
    rw [reflect_val j hx]
    exact reflect_arg_mem j hx
  refine ⟨hm, Subtype.ext ?_⟩
  rw [reflect_val j hm, reflect_val j hx]
  ring

theorem nullSingleton_map_restrict_reflect (μ : Measure Point) [NullSingletonClass μ]
    (j : Block n) : NullSingletonClass ((μ.restrict (guard j)).map (reflect j)) := by
  constructor
  intro x
  rw [Measure.map_apply (measurable_reflect j) (measurableSet_singleton x),
    Measure.restrict_apply ((measurableSet_singleton x).preimage (measurable_reflect j))]
  apply Set.Subsingleton.measure_zero
  intro a ha b hb
  have ha' : reflect j a = x := ha.1
  have hb' : reflect j b = x := hb.1
  calc
    a = reflect j (reflect j a) := (reflect_mem_involutive j ha.2).2.symm
    _ = reflect j (reflect j b) := congrArg (reflect j) (ha'.trans hb'.symm)
    _ = b := (reflect_mem_involutive j hb.2).2

private instance goodsColumn_finite (T : Table n) (p : Agent n) (i : Fin n) :
    IsFiniteMeasure (goodsColumn T p i) := by unfold goodsColumn; infer_instance

private theorem goodsColumn_singleton (T : Table n) (p : Agent n) (i : Fin n) (x : Point) :
    goodsColumn T p i {x} = 0 := by simp [goodsColumn, Measure.add_apply]

private instance goodsMeasure_finite (T : Table n) (p : Agent n) :
    IsFiniteMeasure (goodsMeasure T p) := by unfold goodsMeasure; infer_instance

private instance goodsMeasure_nullSingleton (T : Table n) (p : Agent n) :
    NullSingletonClass (goodsMeasure T p) := by
  constructor
  intro x
  simp [goodsMeasure, Measure.add_apply, Measure.finsetSum_apply, goodsColumn_singleton]

private instance reflectedColumn_finite (T : Table n) (p : Agent n) (i : Fin n) :
    IsFiniteMeasure (reflectedColumn T p i) := by
  unfold reflectedColumn
  split <;> infer_instance

private theorem reflectedColumn_singleton (T : Table n) (p : Agent n) (i : Fin n) (x : Point) :
    reflectedColumn T p i {x} = 0 := by
  unfold reflectedColumn
  split
  · let := nullSingleton_map_restrict_reflect (goodsMeasure T p) i.succ
    exact measure_singleton x
  · simp

theorem measureFor_regular (kind : Kind) (T : Table n) (p : Agent n) :
    IsFiniteMeasure (measureFor kind T p) ∧ NullSingletonClass (measureFor kind T p) := by
  cases kind with
  | cake => exact ⟨inferInstanceAs (IsFiniteMeasure (goodsMeasure T p)),
      inferInstanceAs (NullSingletonClass (goodsMeasure T p))⟩
  | burntCake =>
    refine ⟨(∑ i : Fin n, reflectedColumn T p i).smul_finite ENNReal.ofReal_ne_top, ⟨?_⟩⟩
    intro x
    simp [measureFor, burntMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      reflectedColumn_singleton]

def profile (_hn : 2 ≤ n) (kind : Kind) (T : Table n) : Profile n := fun p =>
  ⟨measureFor kind T p, (measureFor_regular kind T p).1, (measureFor_regular kind T p).2⟩

private theorem rawGuardLeft_mem (hn : 2 ≤ n) (j : Block n) :
    rawGuardLeft j ∈ Icc (0 : ℝ) 1 :=
  ⟨rawGuardLeft_nonneg hn j,
    ((rawGuardLeft_lt_rawGuardRight hn j).trans (rawGuardRight_lt_one hn j)).le⟩

private theorem rawGuardRight_mem (hn : 2 ≤ n) (j : Block n) :
    rawGuardRight j ∈ Icc (0 : ℝ) 1 :=
  ⟨(rawGuardLeft_nonneg hn j).trans (rawGuardLeft_lt_rawGuardRight hn j).le,
    (rawGuardRight_lt_one hn j).le⟩

private theorem guardLeft_val (hn : 2 ≤ n) (j : Block n) :
    (guardLeft j).val = rawGuardLeft j := by
  by_cases h : j.val = 0
  · simp [guardLeft, rawGuardLeft, h]
  · rw [guardLeft, ite_eq_right h]
    exact proj_val (rawGuardLeft_mem hn j)

private theorem guardRight_val (hn : 2 ≤ n) (j : Block n) :
    (guardRight j).val = rawGuardRight j := proj_val (rawGuardRight_mem hn j)

private theorem bump_chain (hn : 2 ≤ n) (i k : Fin n) :
    guardLeft i.succ < bumpLeft i k ∧ bumpLeft i k < slotPoint i k ∧
    slotPoint i k < bumpRight i k ∧ bumpRight i k < guardRight i.succ := by
  obtain ⟨hl, hls, hsr, hr⟩ := rawBump_inside hn i k
  have hm {x : ℝ} (h₁ : rawGuardLeft i.succ ≤ x) (h₂ : x ≤ rawGuardRight i.succ) :
      x ∈ Icc (0 : ℝ) 1 :=
    ⟨(rawGuardLeft_nonneg hn _).trans h₁, h₂.trans (rawGuardRight_lt_one hn _).le⟩
  have hbl : (bumpLeft i k).val = rawBumpLeft i k :=
    proj_val (hm hl.le (hls.trans (hsr.trans hr)).le)
  have hs : (slotPoint i k).val = slotCenter i k :=
    proj_val (hm (hl.trans hls).le (hsr.trans hr).le)
  have hbr : (bumpRight i k).val = rawBumpRight i k :=
    proj_val (hm (hl.trans (hls.trans hsr)).le hr.le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (guardLeft i.succ).val < (bumpLeft i k).val
    rwa [guardLeft_val hn, hbl]
  · change (bumpLeft i k).val < (slotPoint i k).val
    rwa [hbl, hs]
  · change (slotPoint i k).val < (bumpRight i k).val
    rwa [hs, hbr]
  · change (bumpRight i k).val < (guardRight i.succ).val
    rwa [hbr, guardRight_val hn]

private theorem publicBump_spec (hn : 2 ≤ n) :
    (0 : Point) < publicBumpRight n ∧ Icc 0 (publicBumpRight n) ⊆ guard (0 : Block n) := by
  have he₁ : epsilon n < 1 := by
    simpa [rawGuardRight] using rawGuardRight_lt_one hn (0 : Block n)
  have he₀ := epsilon_pos hn
  have hv : (publicBumpRight n).val = epsilon n / 2 := proj_val ⟨by linarith, by linarith⟩
  constructor
  · change (0 : ℝ) < (publicBumpRight n).val
    rw [hv]
    linarith
  · apply Icc_subset_Icc
    · simp [guardLeft]
    · change (publicBumpRight n).val ≤ (guardRight (0 : Block n)).val
      rw [hv, guardRight_val hn]
      simp only [rawGuardRight, Fin.val_zero, ite_true]
      linarith

private theorem leftMass_nonneg (i : Fin n) : 0 ≤ leftMass i := by
  unfold leftMass
  positivity

private theorem rightMass_nonneg (hn : 2 ≤ n) (i : Fin n) : 0 ≤ rightMass i := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  rw [rightMass, sub_nonneg, leftMass, goodsMass]
  have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ (mul_pos hp hd) hd]
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right hi hd.le)

private theorem goodsColumn_apply_of_subset (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (i : Fin n) {s : Set Point} (hs : MeasurableSet s) (hsub : guard i.succ ⊆ s) :
    goodsColumn T p i s = ENNReal.ofReal (goodsMass n) := by
  obtain ⟨hl, hls, hsr, hr⟩ := bump_chain hn i (T i p)
  rw [goodsColumn, Measure.add_apply,
    uniformMass_apply_of_subset hls (leftMass_nonneg i) hs
      ((Icc_subset_Icc hl.le (hsr.trans hr).le).trans hsub),
    uniformMass_apply_of_subset hsr (rightMass_nonneg hn i) hs
      ((Icc_subset_Icc (hl.trans hls).le hr.le).trans hsub),
    ← ENNReal.ofReal_add (leftMass_nonneg i) (rightMass_nonneg hn i)]
  congr 1
  unfold rightMass
  ring

theorem goodsColumn_univ (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n) :
    goodsColumn T p i univ = ENNReal.ofReal (goodsMass n) :=
  goodsColumn_apply_of_subset hn T p i MeasurableSet.univ (subset_univ _)

theorem goodsMeasure_univ (hn : 2 ≤ n) (T : Table n) (p : Agent n) :
    goodsMeasure T p univ = 1 := by
  have hm : 0 ≤ goodsMass n := by unfold goodsMass; positivity
  rw [goodsMeasure, Measure.add_apply, Measure.finsetSum_apply,
    uniformMass_apply_of_subset (publicBump_spec hn).1 hm MeasurableSet.univ (subset_univ _)]
  simp only [goodsColumn_univ hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add hm (mul_nonneg (Nat.cast_nonneg n) hm)]
  have hd : (n : ℝ) + 1 ≠ 0 := by positivity
  have h : goodsMass n + (n : ℝ) * goodsMass n = 1 := by
    unfold goodsMass
    field_simp
    ring
  rw [h, ENNReal.ofReal_one]

private theorem rawGuardLeft_mono (hn : 2 ≤ n) : Monotone (@rawGuardLeft n) := by
  intro j k hjk
  by_cases hj : j.val = 0
  · simpa [rawGuardLeft, hj] using rawGuardLeft_nonneg hn k
  have hk : k.val ≠ 0 := by
    have h : j.val ≤ k.val := hjk
    omega
  simp only [rawGuardLeft, ite_eq_right hj, ite_eq_right hk, add_le_add_iff_right]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show j.val ≤ k.val from hjk)) (by positivity)

private theorem guard_separate (hn : 2 ≤ n) {j k : Block n} (hjk : j < k) :
    guardRight j < guardLeft k := by
  have hj : j.val < n := Nat.lt_of_lt_of_le hjk (Nat.le_of_lt_succ k.isLt)
  let i : Fin n := ⟨j.val, hj⟩
  have hi : i.succ ≤ k := Nat.succ_le_of_lt hjk
  have hcast : i.castSucc = j := Fin.ext rfl
  change (guardRight j).val < (guardLeft k).val
  rw [guardRight_val hn, guardLeft_val hn, ← hcast]
  exact (rawGuard_adjacent hn i).trans_le (rawGuardLeft_mono hn hi)

private theorem guard_disjoint (hn : 2 ≤ n) {j k : Block n} (hjk : j ≠ k) :
    Disjoint (guard j) (guard k) := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact Set.disjoint_left.mpr (fun _ hx hy =>
      (not_le_of_gt (guard_separate hn h)) (hy.1.trans hx.2))
  · exact Set.disjoint_left.mpr (fun _ hx hy =>
      (not_le_of_gt (guard_separate hn h)) (hx.1.trans hy.2))

private theorem uniformMass_apply_of_disjoint {a b : Point} {m : ℝ}
    {s : Set Point} (hs : MeasurableSet s) (hdisj : Disjoint (Icc a b) s) :
    uniformMass a b m s = 0 := by
  rw [uniformMass, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    hdisj.symm.inter_eq, measure_empty, mul_zero]

private theorem goodsColumn_apply_of_disjoint (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (i : Fin n) {s : Set Point} (hs : MeasurableSet s) (hdisj : Disjoint (guard i.succ) s) :
    goodsColumn T p i s = 0 := by
  obtain ⟨hl, hls, hsr, hr⟩ := bump_chain hn i (T i p)
  rw [goodsColumn, Measure.add_apply,
    uniformMass_apply_of_disjoint hs (hdisj.mono_left (Icc_subset_Icc hl.le (hsr.trans hr).le)),
    uniformMass_apply_of_disjoint hs (hdisj.mono_left (Icc_subset_Icc (hl.trans hls).le hr.le)),
    add_zero]

private theorem measurableSet_guard (j : Block n) : MeasurableSet (guard j) := measurableSet_Icc

theorem goodsMeasure_guard_succ (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n) :
    goodsMeasure T p (guard i.succ) = ENNReal.ofReal (goodsMass n) := by
  have h₀ : (0 : Block n) ≠ i.succ := fun h => by
    have hh := congrArg Fin.val h
    simp at hh
  rw [goodsMeasure, Measure.add_apply, Measure.finsetSum_apply,
    uniformMass_apply_of_disjoint (measurableSet_guard _) ((guard_disjoint hn h₀).mono_left
      (publicBump_spec hn).2), zero_add, Finset.sum_eq_single i]
  · exact goodsColumn_apply_of_subset hn T p i (measurableSet_guard _) Subset.rfl
  · intro j _ hji
    exact goodsColumn_apply_of_disjoint hn T p j (measurableSet_guard _)
      (guard_disjoint hn (fun h => hji (Fin.succ_injective _ h)))
  · simp

theorem reflectedColumn_univ (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n) :
    reflectedColumn T p i univ = if i.val + 1 < n then ENNReal.ofReal (goodsMass n) else 0 := by
  unfold reflectedColumn
  split
  · rw [Measure.map_apply (measurable_reflect _) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, goodsMeasure_guard_succ hn]
  · simp

theorem burntMeasure_univ (hn : 2 ≤ n) (T : Table n) (p : Agent n) :
    burntMeasure T p univ = 1 := by
  have hsum : (∑ i : Fin n, if i.val + 1 < n then ENNReal.ofReal (goodsMass n) else 0) =
      ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (goodsMass n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h (i : Fin m) : i.castSucc.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
    rw [Fin.sum_univ_castSucc]
    simp only [h, ite_true, Fin.val_last, lt_self_iff_false, ite_false, add_zero,
      Nat.succ_sub_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [burntMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simp only [reflectedColumn_univ hn]
  rw [hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (n - 1))]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h₂ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← ENNReal.ofReal_mul (div_nonneg h₂.le h₁.le), Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_one]
  have h : ((n : ℝ) + 1) / ((n : ℝ) - 1) * (((n : ℝ) - 1) * goodsMass n) = 1 := by
    unfold goodsMass
    field_simp [h₁.ne', h₂.ne']
  rw [h, ENNReal.ofReal_one]

theorem totals (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n) :
    (profile hn kind T p).total = 1 := by
  change (measureFor kind T p univ).toReal = 1
  cases kind
  · rw [measureFor, goodsMeasure_univ hn, ENNReal.toReal_one]
  · rw [measureFor, burntMeasure_univ hn, ENNReal.toReal_one]

private theorem zero_ne_succ (i : Fin n) : (0 : Block n) ≠ i.succ := fun h => by
  have hh := congrArg Fin.val h
  simp at hh

private theorem goodsMeasure_apply_in_zero (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    {s : Set Point} (hs : MeasurableSet s) (h : s ⊆ guard (0 : Block n)) :
    goodsMeasure T p s = uniformMass 0 (publicBumpRight n) (goodsMass n) s := by
  rw [goodsMeasure, Measure.add_apply, Measure.finsetSum_apply]
  have hz (i : Fin n) : goodsColumn T p i s = 0 :=
    goodsColumn_apply_of_disjoint hn T p i hs
      ((guard_disjoint hn (zero_ne_succ i).symm).mono_right h)
  simp [hz]

theorem goodsMeasure_apply_in_column (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n)
    {s : Set Point} (hs : MeasurableSet s) (h : s ⊆ guard i.succ) :
    goodsMeasure T p s = goodsColumn T p i s := by
  rw [goodsMeasure, Measure.add_apply, Measure.finsetSum_apply,
    uniformMass_apply_of_disjoint hs (((guard_disjoint hn (zero_ne_succ i)).mono_left
      (publicBump_spec hn).2).mono_right h), zero_add, Finset.sum_eq_single i]
  · intro j _ hji
    exact goodsColumn_apply_of_disjoint hn T p j hs
      ((guard_disjoint hn ((Fin.succ_injective _).ne hji)).mono_right h)
  · simp

theorem goods_support_in_column (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n) :
    goodsMeasure T p (guard i.succ \ Icc (bumpLeft i (T i p)) (bumpRight i (T i p))) = 0 := by
  let k := T i p
  let s := guard i.succ \ Icc (bumpLeft i k) (bumpRight i k)
  have hs : MeasurableSet s := (measurableSet_guard _).diff measurableSet_Icc
  have hd : Disjoint (Icc (bumpLeft i k) (bumpRight i k)) s := disjoint_sdiff_right
  obtain ⟨_, hls, hsr, _⟩ := bump_chain hn i k
  change goodsMeasure T p s = 0
  rw [goodsMeasure_apply_in_column hn T p i hs sdiff_subset, goodsColumn, Measure.add_apply,
    uniformMass_apply_of_disjoint hs (hd.mono_left (Icc_subset_Icc le_rfl hsr.le)),
    uniformMass_apply_of_disjoint hs (hd.mono_left (Icc_subset_Icc hls.le le_rfl)), add_zero]

private theorem reflectedColumn_apply_of_disjoint (T : Table n) (p : Agent n) (i : Fin n)
    {s : Set Point} (hs : MeasurableSet s) (h : Disjoint (guard i.succ) s) :
    reflectedColumn T p i s = 0 := by
  unfold reflectedColumn
  split
  · rw [Measure.map_apply (measurable_reflect _) hs,
      Measure.restrict_apply (hs.preimage (measurable_reflect _))]
    have he : reflect i.succ ⁻¹' s ∩ guard i.succ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact Set.disjoint_left.mp h (reflect_mem_involutive _ hy.2).1 hy.1
    rw [he, measure_empty]
  · simp

theorem burntMeasure_apply_in_column (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n)
    {s : Set Point} (hs : MeasurableSet s) (h : s ⊆ guard i.succ) :
    burntMeasure T p s = ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
      reflectedColumn T p i s := by
  rw [burntMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, Finset.sum_eq_single i]
  · intro j _ hji
    exact reflectedColumn_apply_of_disjoint T p j hs
      ((guard_disjoint hn ((Fin.succ_injective _).ne hji)).mono_right h)
  · simp

private theorem burntMeasure_apply_of_disjoint (T : Table n) (p : Agent n) {s : Set Point}
    (hs : MeasurableSet s) (h : ∀ i : Fin n, i.val + 1 < n → Disjoint (guard i.succ) s) :
    burntMeasure T p s = 0 := by
  have hz (i : Fin n) : reflectedColumn T p i s = 0 := by
    by_cases hi : i.val + 1 < n
    · exact reflectedColumn_apply_of_disjoint T p i hs (h i hi)
    · simp [reflectedColumn, hi]
  simp [burntMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, hz]

private theorem goodsMeasure_guard_zero (hn : 2 ≤ n) (T : Table n) (p : Agent n) :
    goodsMeasure T p (guard (0 : Block n)) = ENNReal.ofReal (goodsMass n) := by
  rw [goodsMeasure_apply_in_zero hn T p (measurableSet_guard _) Subset.rfl]
  exact uniformMass_apply_of_subset (publicBump_spec hn).1 (by unfold goodsMass; positivity)
    (measurableSet_guard _) (publicBump_spec hn).2

private theorem reflectedColumn_guard (T : Table n) (p : Agent n) (i : Fin n) :
    reflectedColumn T p i (guard i.succ) = reflectedColumn T p i univ := by
  unfold reflectedColumn
  split
  · rw [Measure.map_apply (measurable_reflect _) (measurableSet_guard _),
      Measure.map_apply (measurable_reflect _) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply ((measurableSet_guard _).preimage (measurable_reflect _)),
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have hs : guard i.succ ⊆ reflect i.succ ⁻¹' guard i.succ :=
      fun _ hx => (reflect_mem_involutive _ hx).1
    rw [inter_eq_right.mpr hs]
  · rfl

private theorem burntMeasure_guard_succ (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n) :
    (burntMeasure T p).real (guard i.succ) = if i.val + 1 < n then burntMass n else 0 := by
  rw [Measure.real, burntMeasure_apply_in_column hn T p i (measurableSet_guard _) Subset.rfl,
    reflectedColumn_guard, reflectedColumn_univ hn]
  split
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h₂ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm : 0 ≤ goodsMass n := by unfold goodsMass; positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg h₂.le h₁.le),
      ENNReal.toReal_ofReal hm]
    unfold goodsMass burntMass
    field_simp [h₁.ne', h₂.ne']
  · simp

theorem goodsMeasure_guard_compl (hn : 2 ≤ n) (T : Table n) (p : Agent n) :
    goodsMeasure T p ((⋃ j : Block n, guard j)ᶜ) = 0 := by
  let s := (⋃ j : Block n, guard j)ᶜ
  have hs : MeasurableSet s := (MeasurableSet.iUnion measurableSet_guard).compl
  have hd (j : Block n) : Disjoint (guard j) s :=
    Set.disjoint_left.mpr fun _ hx hy => hy (mem_iUnion.mpr ⟨j, hx⟩)
  have hz (i : Fin n) : goodsColumn T p i s = 0 := goodsColumn_apply_of_disjoint hn T p i hs (hd _)
  change goodsMeasure T p s = 0
  rw [goodsMeasure, Measure.add_apply, Measure.finsetSum_apply,
    uniformMass_apply_of_disjoint hs ((hd 0).mono_left (publicBump_spec hn).2)]
  simp [hz]

theorem burntMeasure_active_guard_compl (T : Table n) (p : Agent n) :
    burntMeasure T p ((⋃ (i : Fin n) (_ : i.val + 1 < n), guard i.succ)ᶜ) = 0 := by
  apply burntMeasure_apply_of_disjoint T p
  · exact (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_guard _).compl
  · intro i hi
    exact Set.disjoint_left.mpr fun _ hx hy => hy (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hx⟩⟩)

theorem measureFor_blockMass_support (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n) :
    (∀ j : Block n, (measureFor kind T p).real (guard j) =
      match kind with
      | .cake => goodsMass n
      | .burntCake => if 0 < j.val ∧ j.val < n then burntMass n else 0) ∧
    measureFor kind T p ((⋃ j : Block n, guard j)ᶜ) = 0 := by
  cases kind with
  | cake =>
    refine ⟨?_, goodsMeasure_guard_compl hn T p⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (goodsMeasure T p (guard (0 : Block n))).toReal = goodsMass n
      rw [goodsMeasure_guard_zero hn T p, ENNReal.toReal_ofReal (by unfold goodsMass; positivity)]
    · change (goodsMeasure T p (guard i.succ)).toReal = goodsMass n
      rw [goodsMeasure_guard_succ hn T p i, ENNReal.toReal_ofReal (by unfold goodsMass; positivity)]
  | burntCake =>
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · have h := burntMeasure_apply_of_disjoint T p (measurableSet_guard 0)
          (fun i _ => guard_disjoint hn (zero_ne_succ i).symm)
        change (burntMeasure T p (guard (0 : Block n))).toReal = _
        simp [h]
      · simpa [measureFor] using burntMeasure_guard_succ hn T p i
    · exact measure_mono_null (compl_subset_compl.mpr (by
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        obtain ⟨_, hx'⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨i.succ, hx'⟩)) (burntMeasure_active_guard_compl T p)

private theorem reflect_le_reflect_iff (j : Block n) {x y : Point}
    (hx : x ∈ guard j) (hy : y ∈ guard j) : reflect j x ≤ reflect j y ↔ y ≤ x := by
  change (reflect j x).val ≤ (reflect j y).val ↔ y.val ≤ x.val
  rw [reflect_val j hx, reflect_val j hy]
  constructor <;> intro h <;> linarith

private theorem reflect_preimage_Icc (j : Block n) {a b : Point}
    (ha : a ∈ guard j) (hb : b ∈ guard j) :
    reflect j ⁻¹' Icc a b ∩ guard j = Icc (reflect j b) (reflect j a) := by
  obtain ⟨hra, hia⟩ := reflect_mem_involutive j ha
  obtain ⟨hrb, hib⟩ := reflect_mem_involutive j hb
  ext y
  constructor
  · rintro ⟨hy, hg⟩
    have h₁ : a ≤ reflect j y := hy.1
    have h₂ : reflect j y ≤ b := hy.2
    exact ⟨(reflect_le_reflect_iff j hg hrb).mp (by simpa only [hib] using h₂),
      (reflect_le_reflect_iff j hra hg).mp (by simpa only [hia] using h₁)⟩
  · intro hy
    have hg : y ∈ guard j := ⟨hrb.1.trans hy.1, hy.2.trans hra.2⟩
    have h₁ := (reflect_le_reflect_iff j hra hg).mpr hy.2
    have h₂ := (reflect_le_reflect_iff j hg hrb).mpr hy.1
    exact ⟨⟨by simpa only [hia] using h₁, by simpa only [hib] using h₂⟩, hg⟩

private theorem reflect_guard_endpoints (j : Block n) (h : guardLeft j ≤ guardRight j) :
    reflect j (guardLeft j) = guardRight j ∧ reflect j (guardRight j) = guardLeft j := by
  constructor <;> apply Subtype.ext
  · rw [reflect_val j (show guardLeft j ∈ guard j from ⟨le_rfl, h⟩)]
    ring
  · rw [reflect_val j (show guardRight j ∈ guard j from ⟨h, le_rfl⟩)]
    ring

theorem reflected_block_eval (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (i : Fin n) (hi : i.val + 1 < n) {a b : Point} (ha : a ∈ guard i.succ)
    (hb : b ∈ guard i.succ) :
    ((n : ℝ) - 1) * (profile hn .burntCake T p).eval a b =
      ((n : ℝ) + 1) * (profile hn .cake T p).eval (reflect i.succ b) (reflect i.succ a) := by
  have hsub : Icc a b ⊆ guard i.succ := Icc_subset_Icc ha.1 hb.2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h₂ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change ((n : ℝ) - 1) * (burntMeasure T p (Icc a b)).toReal =
    ((n : ℝ) + 1) * (goodsMeasure T p (Icc (reflect i.succ b) (reflect i.succ a))).toReal
  rw [burntMeasure_apply_in_column hn T p i measurableSet_Icc hsub, reflectedColumn,
    ite_eq_left hi, Measure.map_apply (measurable_reflect _) measurableSet_Icc,
    Measure.restrict_apply (measurableSet_Icc.preimage (measurable_reflect _)),
    reflect_preimage_Icc i.succ ha hb, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg h₂.le h₁.le)]
  field_simp [h₁.ne']

theorem reflected_block_prefix (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (i : Fin n) (hi : i.val + 1 < n) (x : Point) (hx : x ∈ guard i.succ) :
    ((n : ℝ) - 1) * (profile hn .burntCake T p).eval (guardLeft i.succ) x =
      ((n : ℝ) + 1) * (profile hn .cake T p).eval (reflect i.succ x) (guardRight i.succ) := by
  have h := hx.1.trans hx.2
  simpa only [(reflect_guard_endpoints i.succ h).1] using
    reflected_block_eval hn T p i hi ⟨le_rfl, h⟩ hx

theorem reflected_block_suffix (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (i : Fin n) (hi : i.val + 1 < n) (x : Point) (hx : x ∈ guard i.succ) :
    ((n : ℝ) - 1) * (profile hn .burntCake T p).eval x (guardRight i.succ) =
      ((n : ℝ) + 1) * (profile hn .cake T p).eval (guardLeft i.succ) (reflect i.succ x) := by
  have h := hx.1.trans hx.2
  simpa only [(reflect_guard_endpoints i.succ h).2] using
    reflected_block_eval hn T p i hi hx ⟨h, le_rfl⟩

def prefixValue (μ : CakeMeasure) (x : Point) : ℝ := μ.eval 0 x

theorem eval_split (μ : CakeMeasure) {a x b : Point} (ha : a ≤ x) (hb : x ≤ b) :
    μ.eval a b = μ.eval a x + μ.eval x b := by
  have h := measureReal_union_add_inter (μ := μ.measure) (s := Icc a x) (t := Icc x b)
    measurableSet_Icc
  simp only [Icc_union_Icc_eq_Icc ha hb, Icc_inter_Icc_eq_singleton ha hb, Measure.real,
    measure_singleton, ENNReal.toReal_zero, add_zero] at h
  exact h

theorem prefix_sub (μ : CakeMeasure) {x y : Point} (hxy : x ≤ y) :
    μ.eval x y = prefixValue μ y - prefixValue μ x := by
  have hx : (0 : Point) ≤ x := x.property.1
  exact eq_sub_of_add_eq' (eval_split μ hx hxy).symm

/-- The normalized affine increase, clipped to zero and one. -/
def ramp (u : ℝ) : ℝ := max 0 (min 1 u)

theorem uniformMass_real_prefix {a b z : Point} (hab : a < b) (hz : z ≤ a)
    {m : ℝ} (hm : 0 ≤ m) (x : Point) : (uniformMass a b m).real (Icc z x) =
      m * ramp ((x.val - a.val) / (b.val - a.val)) := by
  have hlen : 0 < b.val - a.val := sub_pos.mpr hab
  rw [uniformMass, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (div_nonneg hm hlen.le),
    measureReal_restrict_apply measurableSet_Icc, Icc_inter_Icc, sup_eq_right.mpr hz,
    Measure.real, unitInterval.volume_Icc, ENNReal.toReal_ofReal']
  have hmin : (x ⊓ b).val = min x.val b.val := rfl
  have hramp : ramp ((x.val - a.val) / (b.val - a.val)) =
      max 0 (min x.val b.val - a.val) / (b.val - a.val) := by
    unfold ramp
    rw [← div_self hlen.ne', min_div_div_right hlen.le,
      min_comm (b.val - a.val) (x.val - a.val), min_sub_sub_right]
    conv_lhs => rw [← zero_div (b.val - a.val)]
    rw [max_div_div_right hlen.le]
  rw [hmin, hramp, max_comm (min x.val b.val - a.val) 0]
  ring

/-- The two clipped ramps, with their actual endpoint lengths and masses. -/
theorem goods_block_prefix (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n)
    (x : Point) (hx : x ∈ guard i.succ) :
    let a := (bumpLeft i (T i p)).val
    let c := (slotPoint i (T i p)).val
    let b := (bumpRight i (T i p)).val
    (profile hn .cake T p).eval (guardLeft i.succ) x =
      leftMass i * ramp ((x.val - a) / (c - a)) +
      rightMass i * ramp ((x.val - c) / (b - c)) := by
  let k := T i p
  let s := Icc (guardLeft i.succ) x
  obtain ⟨hl, hls, hsr, _⟩ := bump_chain hn i k
  have he := goodsMeasure_apply_in_column hn T p i (s := s) measurableSet_Icc
    (Icc_subset_Icc le_rfl hx.2)
  change (goodsMeasure T p s).toReal = _
  rw [he, ← Measure.real, goodsColumn, measureReal_add_apply,
    uniformMass_real_prefix hls hl.le (leftMass_nonneg i),
    uniformMass_real_prefix hsr (hl.trans hls).le (rightMass_nonneg hn i)]

theorem goods_block_suffix (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n)
    (x : Point) (hx : x ∈ guard i.succ) :
    (profile hn .cake T p).eval x (guardRight i.succ) = goodsMass n -
      (profile hn .cake T p).eval (guardLeft i.succ) x := by
  have hs := eval_split (profile hn .cake T p) hx.1 hx.2
  have hm := (measureFor_blockMass_support hn .cake T p).1 i.succ
  change (profile hn .cake T p).eval (guardLeft i.succ) (guardRight i.succ) = goodsMass n at hm
  linarith

theorem burnt_support_in_column (hn : 2 ≤ n) (T : Table n) (p : Agent n) (i : Fin n) :
    let j := i.succ
    let k := T i p
    burntMeasure T p (guard j \ Icc (reflect j (bumpRight i k)) (reflect j (bumpLeft i k))) = 0 := by
  let j := i.succ
  let k := T i p
  let s := guard j \ Icc (reflect j (bumpRight i k)) (reflect j (bumpLeft i k))
  have hs : MeasurableSet s := (measurableSet_guard _).diff measurableSet_Icc
  obtain ⟨hl, hls, hsr, hr⟩ := bump_chain hn i k
  have hL : bumpLeft i k ∈ guard j := ⟨hl.le, (hls.trans (hsr.trans hr)).le⟩
  have hR : bumpRight i k ∈ guard j := ⟨(hl.trans (hls.trans hsr)).le, hr.le⟩
  change burntMeasure T p s = 0
  rw [burntMeasure_apply_in_column hn T p i hs sdiff_subset, reflectedColumn]
  split
  · rw [Measure.map_apply (measurable_reflect j) hs,
      Measure.restrict_apply (hs.preimage (measurable_reflect j))]
    have he : reflect j ⁻¹' s ∩ guard j = guard j \ Icc (bumpLeft i k) (bumpRight i k) := by
      ext y
      have hmem (hy : y ∈ guard j) :
          reflect j y ∈ Icc (reflect j (bumpRight i k)) (reflect j (bumpLeft i k)) ↔
            y ∈ Icc (bumpLeft i k) (bumpRight i k) := by
        change (reflect j (bumpRight i k) ≤ reflect j y ∧
          reflect j y ≤ reflect j (bumpLeft i k)) ↔ _
        rw [reflect_le_reflect_iff j hR hy, reflect_le_reflect_iff j hy hL]
        exact and_comm
      constructor
      · rintro ⟨hy, hg⟩
        have hy' : reflect j y ∈ s := hy
        exact ⟨hg, fun h => hy'.2 ((hmem hg).2 h)⟩
      · intro hy
        refine ⟨?_, hy.1⟩
        change reflect j y ∈ s
        exact ⟨(reflect_mem_involutive j hy.1).1, fun h => hy.2 ((hmem hy.1).1 h)⟩
    rw [he, goods_support_in_column hn T p i, mul_zero]
  · simp

theorem goods_zero_block_prefix (hn : 2 ≤ n) (T : Table n) (p : Agent n)
    (x : Point) (hx : x ∈ guard (0 : Block n)) :
    prefixValue (profile hn .cake T p) x = goodsMass n * ramp (x.val / (epsilon n / 2)) := by
  have h₀ : guardLeft (0 : Block n) = (0 : Point) := by simp [guardLeft]
  have hsub : Icc (0 : Point) x ⊆ guard (0 : Block n) := by
    exact Icc_subset_Icc h₀.le hx.2
  have he := goodsMeasure_apply_in_zero hn T p measurableSet_Icc hsub
  have hb := (publicBump_spec hn).1
  have hv : (publicBumpRight n).val = epsilon n / 2 := by
    have he₁ : epsilon n < 1 := by
      simpa [rawGuardRight] using rawGuardRight_lt_one hn (0 : Block n)
    have he₀ := epsilon_pos hn
    exact proj_val ⟨by linarith, by linarith⟩
  change (goodsMeasure T p (Icc 0 x)).toReal = _
  rw [he, ← Measure.real,
    uniformMass_real_prefix hb le_rfl (by unfold goodsMass; positivity)]
  change goodsMass n * ramp ((x.val - 0) / ((publicBumpRight n).val - 0)) = _
  rw [hv, sub_zero, sub_zero]

end RandomizedProportionalCake.HardMeasures
