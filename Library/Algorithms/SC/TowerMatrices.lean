module

public import Algorithms.SC.TowerSystem
public import Algorithms.SC.TowerJet
public import Mathlib.LinearAlgebra.Matrix.ToLin
import all Algorithms.SC.Truncated

/-! A concrete pair of finite matrices whose kernel image is the required Goppa code. -/
public section
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth TauCeti TauCeti.Divisor TauCeti.AlgebraicGeometry

@[expose] def precision (n m : ℕ) := exponent n * (m + slack n) + 1

variable {K : Type*} [Field K] {n m c r : ℕ}

@[expose] def constraints (u : Fin (n+1) → K) (π : Fin c ≃ Variables n m) :
    Matrix (Fin (precision n m)) (Fin c) K :=
  Matrix.of fun i j => PowerSeries.coeff i.val
    (comparison (clearing n) (exponent n) (chart u (precision n m)) (π j))

@[expose] def evaluations (a : Fin r → Fin (n+1) → K) (π : Fin c ≃ Variables n m) :
    Matrix (Fin r) (Fin c) K :=
  Matrix.of fun i j => outputColumn (clearing n) (a i) (π j)

theorem constraintCoeff (u : Fin (n+1) → K) (π : Fin c ≃ Variables n m)
    (w : Fin c → K) (i : Fin (precision n m)) :
    (constraints u π).mulVecLin w i =
      PowerSeries.coeff i.val (equation (chart u (precision n m)) (w ∘ π.symm)) := by
  rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,equation,map_sum, ← π.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.comp_apply,Equiv.symm_apply_apply,PowerSeries.algebraMap_eq,
    PowerSeries.coeff_C_mul,mul_comm]
  rfl

variable [Fintype K] (hc : Fintype.card K = 128^2)
    (u : ↥(splittingTupleSet K hc n))

theorem equationDetect [CharP K 2] (v : Variables n m → K) :
    equation (gen K 128 n) v = 0 ↔
      ∀ i : Fin (precision n m),
        PowerSeries.coeff i.val (equation (chart u.val (precision n m)) v) = 0 := by
  let Q := point hc u
  let t := parameter hc u
  let L := precision n m
  let x := coordinate hc u
  let y := chart u.val L
  let z := equation x v
  have hz : (z : fullField K 128 n) = equation (gen K 128 n) v := by
    exact mapEquation (algebraMap Q.integers (fullField K 128 n)) Q.coe_algebraMap_constants x v
  have hj : jetMap K t L (equation y v) = project t L z := by
    have he : ∀ c : K, jetMap K t L (algebraMap K (PowerSeries K) c) =
        algebraMap K (↥Q.integers ⧸ Modulus t L) c := by
      intro c
      rw [PowerSeries.algebraMap_eq,jetMap_C]
      rfl
    have he' : ∀ c : K, project t L (algebraMap K Q.integers c) =
        algebraMap K (↥Q.integers ⧸ Modulus t L) c := fun _ => rfl
    unfold z
    rw [mapEquation _ he,mapEquation _ he']
    have hin : (fun i => jetMap K t L (y i)) = (fun i => project t L (x i)) :=
      funext fun i => (chartSpec hc u L i).2
    rw [hin]
  rw [← hz]
  exact jetDetect (fullField_isFunctionField K hc n) (degree_fullFieldInftyPlace K hc n)
    (pointFinite hc u) (Nat.lt_succ_self _) (parameterNonzero hc u) (parameterBounds hc u).1
    (hz.symm ▸ equationBound hc v) hj

theorem kernelCriterion [CharP K 2] (π : Fin c ≃ Variables n m) (w : Fin c → K) :
    w ∈ LinearMap.ker (constraints u.val π).mulVecLin ↔
      equation (gen K 128 n) (w ∘ π.symm) = 0 := by
  rw [LinearMap.mem_ker, equationDetect hc u, funext_iff]
  exact forall_congr' fun i => by rw [constraintCoeff, Pi.zero_apply]

theorem outputValue (v : Variables n m → K) (z : (point hc u).integers)
    (hz : combine (v ∘ Sum.inl) = clearFactor K n * z.val) :
    (∑ j, outputColumn (clearing n) u.val j * v j) =
      (point hc u).evalAtRational (pointDegree hc u) z := by
  let Q := point hc u
  let x := coordinate hc u
  let M := clearing n
  let f := Q.evalAtRational (pointDegree hc u)
  have hel : (∑ j : Indices n (width n m),
      algebraMap K Q.integers (v (.inl j)) * mono x j) = denominator M x * z := by
    let h := algebraMap Q.integers (fullField K 128 n)
    apply (show Function.Injective h from fun _ _ he => Subtype.ext he)
    rw [map_sum,map_mul,mapDenominator]
    have he : (fun i => h (x i)) = gen K 128 n := rfl
    have ha : ∀ c, h (algebraMap K Q.integers c) = algebraMap K (fullField K 128 n) c :=
      Q.coe_algebraMap_constants
    simp only [map_mul, mapMono, he, ha]
    rw [show M = clearing n from rfl,denominatorGen]
    rw [show h z = z.val by rfl]
    simpa only [combine,Algebra.smul_def,Function.comp_apply,word,mono] using hz
  have hh := congrArg f hel
  have he : (fun i => f (x i)) = u.val := funext (coordinateResidue hc u)
  have hm (j : Indices n (width n m)) : f (mono x j) = mono u.val j :=
    (mapMono f.toRingHom x j).trans (congrArg (fun s => mono s j) he)
  have hd : f (denominator M x) = denominator M u.val :=
    (mapDenominator f.toRingHom M x).trans (congrArg (denominator M) he)
  have ha (c : K) : f (algebraMap K Q.integers c) = c :=
    Place.evalAtRational_algebraMap (pointDegree hc u) c
  simp only [map_sum,map_mul,hd,hm,ha] at hh
  have hne : denominator M u.val ≠ 0 :=
    pow_ne_zero _ (((mem_splittingTupleSet_iff K hc n u.val).mp u.property).1)
  rw [Fintype.sum_sum_type]
  simp only [outputColumn,zero_mul,Finset.sum_const_zero,add_zero,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  apply (div_eq_iff hne).mpr
  refine Eq.trans ?_ (hh.trans (mul_comm _ _))
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable (a : Fin r → ↥(splittingTupleSet K hc n))

theorem offPoint (m : ℕ) (i : Fin r) :
    ((m : ℤ) • WeilDivisor.ofPoint (fullFieldInftyPlace K hc n)).coeff
      (point hc (a i)) = 0 := by
  rw [WeilDivisor.coeff_zsmul,WeilDivisor.coeff_ofPoint_of_ne (pointFinite hc _),mul_zero]

theorem evaluationValue (π : Fin c ≃ Variables n m) (w : Fin c → K)
    (z : sections hc n m)
    (hz : combine ((w ∘ π.symm) ∘ Sum.inl) = clearFactor K n * z.val) :
    (evaluations (fun i => (a i).val) π).mulVecLin w =
      goppaEvalLinearMap (fun i => pointDegree hc (a i)) (offPoint hc a m) z := by
  funext i
  erw [goppaEvalLinearMap_apply]
  symm
  apply Eq.trans (outputValue hc (a i) (w ∘ π.symm) _ hz).symm
  rw [← π.sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem kernelImage [CharP K 2] (π : Fin c ≃ Variables n m) :
    (LinearMap.ker (constraints u.val π).mulVecLin).map
      (evaluations (fun i => (a i).val) π).mulVecLin =
      goppaEvalCode (fun i => pointDegree hc (a i)) (offPoint hc a m) := by
  ext y
  rw [Submodule.mem_map, mem_goppaEvalCode_iff]
  constructor
  · rintro ⟨w,hw,rfl⟩
    let v := w ∘ π.symm
    let z := combine (v ∘ Sum.inl) / clearFactor K n
    have hn : clearFactor K n ≠ 0 := pow_ne_zero _ branchNonzero
    have hz : combine (v ∘ Sum.inl) = clearFactor K n * z := (mul_div_cancel₀ _ hn).symm
    have hs := (systemSection hc m z).mpr ⟨v, (kernelCriterion hc u π w).mp hw, hz⟩
    exact ⟨⟨z,hs⟩, (evaluationValue hc a π w ⟨z,hs⟩ hz).symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨v,he,hz⟩ := (systemSection hc m z.val).mp z.property
    let w := v ∘ π
    have hw : w ∘ π.symm = v := by ext j; simp [w]
    refine ⟨w,(kernelCriterion hc u π w).mpr ?_,evaluationValue hc a π w z ?_⟩
    · rwa [hw]
    · rwa [hw]

end SantaClaus.Tower
