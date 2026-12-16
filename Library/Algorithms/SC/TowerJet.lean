module

public import Algorithms.SC.AdditiveJet
public import Algorithms.SC.TowerSeries
public import PaperLib.FieldTheory.FunctionField.GarciaStichtenothPlaces
import all Papers.arxiv_1807_01166.GarciaStichtenothGenus

/-! Evaluation of every computed chart coordinate agrees with the tower modulo t^L. -/
public section
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth TauCeti TauCeti.AlgebraicGeometry

variable {K : Type*} [Field K] [Fintype K] (hc : Fintype.card K = 128^2) {n : ℕ}
    (a : ↥(splittingTupleSet K hc n))

abbrev point := fullFieldEvalPlace K hc a.val
  (isTowerEvalTuple_of_mem_splittingTupleSet hc a.property)

theorem pointDegree : (point hc a).degree = 1 := by
  exact degree_fullFieldEvalPlace K hc _ _

theorem pointFinite : point hc a ≠ fullFieldInftyPlace K hc n := by
  exact fullFieldEvalPlace_ne_infty K hc _ _

@[expose] def coordinate (i : Fin (n+1)) : (point hc a).integers :=
  ⟨gen K 128 n i, gen_mem_integers_fullFieldEvalPlace K hc _ _ i⟩

theorem coordinateResidue (i : Fin (n+1)) :
    (point hc a).evalAtRational (pointDegree hc a) (coordinate hc a i) = a.val i := by
  exact evalAtRational_fullFieldEvalPlace_gen K hc _ _ i

@[expose] def parameter : (point hc a).integers :=
  coordinate hc a 0 - algebraMap K (point hc a).integers (a.val 0)

theorem parameterNonzero : (parameter hc a : fullField K 128 n) ≠ 0 := by
  change gen K 128 n 0 - ((algebraMap K (point hc a).integers (a.val 0)) : fullField K 128 n) ≠ 0
  rw [Place.coe_algebraMap_constants]
  exact Papers.arxiv_1807_01166.gen_sub_algebraMap_ne_zero (by decide : 2 ≤ 128) _ _

theorem parameterBounds :
    1 ≤ (point hc a).ord (parameter hc a) ∧ (point hc a).ord (parameter hc a) ≤ 128^n := by
  let F := fullField K 128 n
  let P := fullFieldInftyPlace K hc n
  let x := gen K 128 n 0
  let c := algebraMap K F (a.val 0)
  have he : (parameter hc a : F) = x - c := by
    rw [show c = _ from ((point hc a).coe_algebraMap_constants (a.val 0)).symm]
    rfl
  have hn := parameterNonzero hc a
  rw [he] at hn ⊢
  constructor
  · have hh : ((coordinate hc a 0 : F) - algebraMap K F
        ((point hc a).evalAtRational (pointDegree hc a) (coordinate hc a 0))) ≠ 0 := by
      rw [coordinateResidue]
      exact hn
    have hh' := Place.one_le_ord_sub_evalAtRational (pointDegree hc a) hh
    rw [coordinateResidue] at hh'
    exact hh'
  · have hm (Q : Place K F) : min (Q.ord x) 0 ≤ Q.ord (x-c) := by
      rw [sub_eq_add_neg] at hn ⊢
      have hh := Q.min_ord_le_ord_add hn
      rw [Q.ord_neg,Q.ord_algebraMap] at hh
      exact hh
    have hs : x-c ∈ riemannRochSpace ((↑(128^n : ℕ) : ℤ) • WeilDivisor.ofPoint P) := by
      apply (mem_riemannRochSpace_zsmul_ofPoint_iff hn).mpr
      constructor
      · apply le_trans _ (hm P)
        unfold P x
        rw [ord_fullFieldInftyPlace_gen_zero]
        push_cast
        exact le_min le_rfl (by exact neg_nonpos.mpr (by positivity))
      · intro Q hq
        exact le_trans (le_min
          (not_lt.mp (mt (eq_fullFieldInftyPlace_iff_ord_gen_zero_neg K hc n Q).mpr hq))
          le_rfl) (hm Q)
    exact_mod_cast ord_le_of_section (fullField_isFunctionField K hc n)
      (degree_fullFieldInftyPlace K hc n) (pointFinite hc a) hn hs

private theorem stepProduct (j : Fin n) :
    let x := coordinate hc a j.castSucc
    let y := coordinate hc a j.succ
    (y^128+y) * (x^127+1) = x^128 := by
  intro x y
  apply Subtype.ext
  change (gen K 128 n j.succ ^ 128 + gen K 128 n j.succ) *
    (gen K 128 n j.castSucc ^ (128-1) + 1) = gen K 128 n j.castSucc ^ 128
  exact (eq_div_iff (Papers.arxiv_1807_01166.gen_pow_sub_one_add_one_ne_zero
    (by decide : 2 ≤ 128) _)).mp
    (Papers.arxiv_1807_01166.gen_step_eq (by decide : 2 ≤ 128) j.isLt)

theorem chartSpec [CharP K 2] (L : ℕ) (i : Fin (n+1)) :
    PowerSeries.constantCoeff (chart a.val L i) = a.val i ∧
    jetMap K (parameter hc a) L (chart a.val L i) =
      project (parameter hc a) L (coordinate hc a i) := by
  induction i using Fin.induction with
  | zero =>
    rw [chartZero]
    constructor
    · rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    · rw [map_add, jetMap_C, jetMap_X, ← map_add, parameter, add_sub_cancel]
  | succ j ih =>
    let p := chart a.val L j.castSucc
    let t := parameter hc a
    let y := coordinate hc a j.succ
    let x := coordinate hc a j.castSucc
    let r := p ^ 128 * (p ^ 127 + 1)⁻¹
    obtain ⟨hp,hprev⟩ := ih
    obtain ⟨hden,hrec⟩ := (isTowerEvalTuple_iff 128 n _).mp
      (isTowerEvalTuple_of_mem_splittingTupleSet hc a.property) j
    rw [chartSucc]
    constructor
    · change PowerSeries.constantCoeff (liftRoot (PowerSeries.C (a.val j.succ)) r
        (L*128^n)) = _
      have hr : PowerSeries.constantCoeff r = a.val j.succ ^ 128 + a.val j.succ := by
        unfold r p
        rw [map_mul,map_pow,PowerSeries.constantCoeff_inv,map_add,map_pow,map_one,hp,
          hrec,div_eq_mul_inv]
      rw [liftRoot_map,hr,PowerSeries.constantCoeff_C]
      exact (sub_eq_zero.mp ((liftRoot_error _ _ _).trans (by
        rw [sub_self, zero_pow (by positivity : 128 ^ (L*128^n) ≠ 0)]))).symm
    · change jetMap K t L (liftRoot (PowerSeries.C (a.val j.succ)) r (L*128^n)) = project t L y
      apply liftRoot_project (pointDegree hc a) (parameterNonzero hc a)
        (by exact_mod_cast (parameterBounds hc a).2) (coordinateResidue hc a j.succ)
      have hu : PowerSeries.constantCoeff (p ^ 127 + 1) ≠ 0 := by
        unfold p
        rw [map_add,map_pow,map_one,hp]
        exact hden
      have hx : jetMap K t L p = project t L x := hprev
      have hmul : project t L (y^128+y) * jetMap K t L (p^127+1) =
          jetMap K t L (p^128) := by
        rw [map_add (jetMap K t L), map_pow, map_one, map_pow, hx,
          ← map_pow, ← map_one (project t L), ← map_add, ← map_mul, ← map_pow,
          stepProduct hc a j]
      unfold r
      rw [map_mul, ← hmul, mul_assoc, ← map_mul, PowerSeries.mul_inv_cancel _ hu,
        map_one, mul_one]

end SantaClaus.Tower
