import FairDivision.Topology.AAK.ThreeBlockClassifier
import FairDivision.Topology.AAK.CyclicPrismObstruction
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Homotopy.Basic

set_option autoImplicit false

noncomputable section

namespace FairDivision.Topology.AAK.ThreeBlockObstruction

open FairDivision.Topology.AAK.CyclicPrismSelection (Source sourceAct)
open FairDivision.Topology.AAK.ThreeBlockClassifier (Ambient Sphere act energy spherePole classifier classifier_pole
  classifier_equivariant)
open FairDivision.Topology.AAK.ZeroFreeBipyramid (total cyclicPerm permuteVector)
open scoped BigOperators

variable {p N : ℕ} [Fact p.Prime]

/-- Above the dimension of the three reduced regular copies, the cyclic join
cannot equivariantly deform the south pole to the north pole. -/
theorem no_pole_homotopy (hN : 3 * (p - 1) < N)
    (H : C(unitInterval × Source p N, Sphere p))
    (hSouth : ∀ x, H (0, x) = spherePole p false)
    (hNorth : ∀ x, H (1, x) = spherePole p true)
    (heq : ∀ g t x, H (t, sourceAct p N g x) = act p (-g.toAdd) (H (t, x))) : False := by
  apply FairDivision.Topology.AAK.CyclicPrismObstruction.no_pole_homotopy hN ((classifier p).comp H)
  · intro x
    change classifier p (H (0, x)) = _
    rw [hSouth, classifier_pole]
  · intro x
    change classifier p (H (1, x)) = _
    rw [hNorth, classifier_pole]
  · intro g t x
    change classifier p (H (t, sourceAct p N g x)) = _
    rw [heq, classifier_equivariant]
    rfl

/-- The cyclic action on the full test map: fix the scalar and translate each row. -/
def ambientAct (p : ℕ) [Fact p.Prime] (a : ZMod p) (x : Ambient p) : Ambient p :=
  (x.1, fun i => permuteVector (cyclicPerm a) (x.2 i))

private theorem energy_ambientAct (a : ZMod p) (x : Ambient p) :
    energy p (ambientAct p a x) = energy p x := by
  unfold ambientAct energy
  congr 1
  exact Finset.sum_congr rfl fun i _ => (cyclicPerm a).symm.sum_comp (fun g => x.2 i g ^ 2)

private theorem energy_pos {x : Ambient p} (hx : x ≠ 0) : 0 < energy p x := by
  unfold energy
  by_contra! h
  have hsum : 0 ≤ ∑ i, ∑ g, x.2 i g ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => sq_nonneg (x.2 i g)
  have hscalar : x.1 ^ 2 = 0 := by linarith [sq_nonneg x.1]
  have hrows : ∑ i, ∑ g, x.2 i g ^ 2 = 0 := by linarith [sq_nonneg x.1]
  apply hx
  apply Prod.ext
  · change x.1 = 0
    simpa only [pow_two, mul_eq_zero, or_self] using hscalar
  · funext i g
    change x.2 i g = 0
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun g _ => sq_nonneg (x.2 i g))).mp hrows i (Finset.mem_univ i)
    have hg := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg (x.2 i g))).mp
      hi g (Finset.mem_univ g)
    simpa only [pow_two, mul_eq_zero, or_self] using hg

private theorem continuous_energy : Continuous (energy p) := by
  unfold energy
  exact (continuous_fst.pow 2).add (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun g _ =>
      ((continuous_apply g).comp ((continuous_apply i).comp continuous_snd)).pow 2)

private theorem energy_smul (r : ℝ) (x : Ambient p) :
    energy p (r • x) = r ^ 2 * energy p x := by
  change (r * x.1) ^ 2 + (∑ i, ∑ g, (r * x.2 i g) ^ 2) = r ^ 2 * energy p x
  simp only [energy, mul_pow, mul_add, Finset.mul_sum]

private theorem total_smul (r : ℝ) (x : ZMod p → ℝ) : total (r • x) = r * total x := by
  exact (Finset.mul_sum ..).symm

private def normalizeMap {X : Type*} [TopologicalSpace X] (F : C(X, Ambient p))
    (hred : ∀ x i, total ((F x).2 i) = 0) (hn : ∀ x, F x ≠ 0) : C(X, Sphere p) where
  toFun x := by
    have hp := energy_pos (hn x)
    refine ⟨(Real.sqrt (energy p (F x)))⁻¹ • F x, ?_, ?_⟩
    · intro i
      change total ((Real.sqrt (energy p (F x)))⁻¹ • (F x).2 i) = 0
      rw [total_smul, hred, mul_zero]
    · rw [energy_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((Real.continuous_sqrt.comp (continuous_energy.comp F.continuous)).inv₀
      (fun x => (Real.sqrt_pos.mpr (energy_pos (hn x))).ne')).smul F.continuous

private theorem normalizeMap_act {X : Type*} [TopologicalSpace X] {F : C(X, Ambient p)}
    (hred : ∀ x i, total ((F x).2 i) = 0) (hn : ∀ x, F x ≠ 0)
    (a : ZMod p) {x y : X} (h : F y = ambientAct p a (F x)) :
    normalizeMap F hred hn y = act p a (normalizeMap F hred hn x) := by
  apply Subtype.ext
  change (Real.sqrt (energy p (F y)))⁻¹ • F y =
    ambientAct p a ((Real.sqrt (energy p (F x)))⁻¹ • F x)
  rw [h, energy_ambientAct]
  rfl

private def interpolate (p : ℕ) [Fact p.Prime] (b : Bool) (t : unitInterval)
    (x : Ambient p) : Ambient p :=
  (1 - (t : ℝ)) • (spherePole p b).1 + (t : ℝ) • x

private theorem interpolate_reduced (b : Bool) (t : unitInterval) (x : Ambient p)
    (hred : ∀ i, total (x.2 i) = 0) (i : Fin 3) :
    total ((interpolate p b t x).2 i) = 0 := by
  change total (fun g => (1 - (t : ℝ)) * 0 + (t : ℝ) * x.2 i g) = 0
  simp only [mul_zero, zero_add]
  change total ((t : ℝ) • x.2 i) = 0
  rw [total_smul, hred, mul_zero]

private theorem interpolate_ne_zero (b : Bool) (t : unitInterval) (x : Ambient p)
    (hn : x ≠ 0) (hs : x.2 = 0 → if b then 0 ≤ x.1 else x.1 ≤ 0) :
    interpolate p b t x ≠ 0 := by
  intro hz
  by_cases ht : (t : ℝ) = 0
  · have hp := congrArg Prod.fst hz
    cases b <;> norm_num [interpolate, spherePole, ht] at hp
  have hE : x.2 = 0 := by
    have hh := congrArg Prod.snd hz
    have hh' : (t : ℝ) • x.2 = 0 := by simpa [interpolate, spherePole] using hh
    exact (smul_eq_zero.mp hh').resolve_left ht
  have hx : x.1 ≠ 0 := fun hh => hn (Prod.ext hh hE)
  have hT := congrArg Prod.fst hz
  have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
  have hle : (t : ℝ) ≤ 1 := t.2.2
  cases b
  · have hneg : x.1 < 0 := lt_of_le_of_ne (hs hE) hx
    have hm := mul_neg_of_pos_of_neg hp hneg
    change (1 - (t : ℝ)) * (-1) + (t : ℝ) * x.1 = 0 at hT
    linarith
  · have hpos : 0 < x.1 := lt_of_le_of_ne (hs hE) (Ne.symm hx)
    have hm := mul_pos hp hpos
    change (1 - (t : ℝ)) * 1 + (t : ℝ) * x.1 = 0 at hT
    linarith

private def Equivariant (f : C(Source p N, Sphere p)) : Prop :=
  ∀ g x, f (sourceAct p N g x) = act p (-g.toAdd) (f x)

private def boundaryHomotopy (b : Bool) (B : C(Source p N, Ambient p))
    (hred : ∀ x i, total ((B x).2 i) = 0) (hn : ∀ x, B x ≠ 0)
    (hs : ∀ x, (B x).2 = 0 → if b then 0 ≤ (B x).1 else (B x).1 ≤ 0)
    (heq : ∀ g x, B (sourceAct p N g x) = ambientAct p (-g.toAdd) (B x)) :
    ContinuousMap.HomotopyWith (ContinuousMap.const _ (spherePole p b))
      (normalizeMap B hred hn) Equivariant := by
  let A : C(unitInterval × Source p N, Ambient p) := ⟨fun z => interpolate p b z.1 (B z.2), by
    have ht : Continuous (fun z : unitInterval × Source p N => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul continuous_const).add
      (ht.smul (B.continuous.comp continuous_snd))⟩
  have hA (z : unitInterval × Source p N) (i : Fin 3) : total ((A z).2 i) = 0 :=
    interpolate_reduced b z.1 (B z.2) (hred z.2) i
  have hAn (z : unitInterval × Source p N) : A z ≠ 0 :=
    interpolate_ne_zero b z.1 (B z.2) (hn z.2) (hs z.2)
  refine { toHomotopy := ⟨normalizeMap A hA hAn, ?_, ?_⟩, prop' := ?_ }
  · intro x
    apply Subtype.ext
    change (Real.sqrt (energy p (A (0, x))))⁻¹ • A (0, x) = (spherePole p b).1
    have ha : A (0, x) = (spherePole p b).1 := by
      change (1 - (0 : ℝ)) • (spherePole p b).1 + (0 : ℝ) • B x = _
      rw [sub_zero, one_smul, zero_smul ℝ (B x), add_zero]
    rw [ha, (spherePole p b).2.2, Real.sqrt_one, inv_one, one_smul]
  · intro x
    apply Subtype.ext
    change (Real.sqrt (energy p (A (1, x))))⁻¹ • A (1, x) =
      (Real.sqrt (energy p (B x)))⁻¹ • B x
    have ha : A (1, x) = B x := by
      change (1 - (1 : ℝ)) • (spherePole p b).1 + (1 : ℝ) • B x = _
      rw [sub_self, zero_smul ℝ (spherePole p b).1, one_smul, zero_add]
    rw [ha]
  · intro t g x
    apply normalizeMap_act hA hAn
    change interpolate p b t (B (sourceAct p N g x)) =
      ambientAct p (-g.toAdd) (interpolate p b t (B x))
    rw [heq]
    rfl

/-- An equivariant full map `(T, E)` has a joint zero if the rows of `E` sum to
zero and, wherever `E` vanishes on the two ends, `T` has the respective weak
sign. No extension of `T` from the zero set of `E` is assumed here. -/
theorem exists_zero (hN : 3 * (p - 1) < N)
    (F : C(unitInterval × Source p N, Ambient p))
    (hred : ∀ z i, total ((F z).2 i) = 0)
    (heq : ∀ g t x, F (t, sourceAct p N g x) = ambientAct p (-g.toAdd) (F (t, x)))
    (hSouth : ∀ x, (F (0, x)).2 = 0 → (F (0, x)).1 ≤ 0)
    (hNorth : ∀ x, (F (1, x)).2 = 0 → 0 ≤ (F (1, x)).1) :
    ∃ t x, F (t, x) = 0 := by
  by_contra h
  have hn (z : unitInterval × Source p N) : F z ≠ 0 := fun hz => h ⟨z.1, z.2, hz⟩
  let M := normalizeMap F hred hn
  let middle : ContinuousMap.HomotopyWith (M.curry 0) (M.curry 1) Equivariant :=
    { toHomotopy := ⟨M, fun _ => rfl, fun _ => rfl⟩
      prop' := fun t g x => normalizeMap_act hred hn (-g.toAdd) (heq g t x) }
  let south := boundaryHomotopy false (F.curry 0) (fun x => hred (0, x))
    (fun x => hn (0, x)) hSouth (fun g x => heq g 0 x)
  let north := boundaryHomotopy true (F.curry 1) (fun x => hred (1, x))
    (fun x => hn (1, x)) hNorth (fun g x => heq g 1 x)
  let H := (south.trans middle).trans north.symm
  exact no_pole_homotopy hN H.toHomotopy.toContinuousMap H.apply_zero H.apply_one
    (fun g t x => H.prop t g x)


end FairDivision.Topology.AAK.ThreeBlockObstruction
