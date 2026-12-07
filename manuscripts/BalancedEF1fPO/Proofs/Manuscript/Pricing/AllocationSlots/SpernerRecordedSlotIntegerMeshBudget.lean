import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonLPSolver
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerFiniteParameterArithmetic
import Lax109476Proofs.RationalSizeBounds
import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.Construction.SpernerUniformIntegerPreprocessRAM
import Mathlib.Tactic

/-!
# A directly computable original-integer-data mesh budget

The common-LP coefficient proof is specialized to denominator-cleared input.
Its physical exponent uses only n,m and the binary lengths of V and the
Pareto denominator D. It therefore can be computed before any vertex is
queried. No canonical coefficient matrix or discrete label template needs
to be enumerated in order to choose the mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE.SpernerRecordedSlotIntegerMeshBudget

open FairDivision.FE SpernerFiniteParameterWords SpernerSlotScoreParameterRAM
open SpernerRecordedSlotCommonLP
open Lax109476Proofs.RationalSizeBounds

/-- Physical epsilon denominator, using the closed integer price-prefix sum. -/
def epsilonDen (n m V D : ℕ) : ℕ :=
  2 * deltaDen n m V D * n * (4 * V + 1) * (m / n + 1) * (m / n + 2)

def rhoQ (n m V : ℕ) : ℚ := 1 / (rhoDen n m V : ℚ)
def deltaQ (n m V D : ℕ) : ℚ := 1 / (deltaDen n m V D : ℚ)
def lambdaQ (n m V D : ℕ) : ℚ := 1 / (lambdaDen n m V D : ℚ)
def epsilonQ (n m V D : ℕ) : ℚ := 1 / (epsilonDen n m V D : ℚ)
def radiusQ (V : ℕ) : ℚ := (4 * V + 1 : ℕ)

/-- The harmless constant covers the five additions and the literal 1024
in the existing regularizer arithmetic resource bound. -/
def dataSize (n m V D : ℕ) : ℕ := 16 + n.size + m.size + V.size + D.size

theorem base_size (n m V D : ℕ) : (SpernerFiniteParameterWords.base n m V D).size ≤ dataSize n m V D := by
  have h1 := size_add_le n m
  have h2 := size_add_le (n + m) V
  have h3 := size_add_le (n + m + V) D
  have h4 := size_add_le (n + m + V + D) 1024
  rw [show (1024 : ℕ).size = 11 by decide] at h4
  unfold SpernerFiniteParameterWords.base dataSize
  omega

theorem epsilonDen_pos (n m V D : ℕ) (hn : 0 < n) : 0 < epsilonDen n m V D := by
  have hZ := deltaDen_pos n m V D hn
  unfold epsilonDen
  positivity

theorem epsilonDen_le_base (n m V D : ℕ) :
    epsilonDen n m V D ≤ SpernerFiniteParameterWords.base n m V D ^ 16 := by
  let A := SpernerFiniteParameterWords.base n m V D
  obtain ⟨hn, hm, hV, hD, hr, hpred, hR, hZ1, hZ2, hZ3, hZ, hL⟩ :=
    SpernerFiniteParameterWords.numeric_bounds n m V D
  have hA : 1024 ≤ A := by unfold A SpernerFiniteParameterWords.base; omega
  change epsilonDen n m V D ≤ A ^ 16
  unfold epsilonDen
  calc
    _ ≤ 2 * A ^ 8 * A * (5 * A) * (2 * A) * (3 * A) := by
      gcongr <;> omega
    _ = 60 * A ^ 12 := by ring
    _ ≤ A ^ 4 * A ^ 12 := Nat.mul_le_mul_right _
      ((show 60 ≤ A by omega).trans (Nat.le_self_pow (by decide) _))
    _ = _ := by ring

private theorem reciprocal_bits (k : ℕ) (hk : 0 < k) :
    sparseRatBits (1 / (k : ℚ)) = 1 + k.size := by
  simp [sparseRatBits, one_div, Rat.inv_natCast_num_of_pos hk,
    Rat.inv_natCast_den_of_pos hk]

/-- All six fixed rational parameters have jointly linear binary height in
these four integer data fields. -/
theorem parameter_bits (n m V D : ℕ) (hn : 0 < n) :
    spernerRecordedQueryParameterBits (rhoQ n m V) (epsilonQ n m V D)
      (lambdaQ n m V D) (radiusQ V) membershipGamma (deltaQ n m V D) ≤
      64 * dataSize n m V D := by
  let A := SpernerFiniteParameterWords.base n m V D
  obtain ⟨_, _, _, _, _, _, hR, _, _, _, hZ, hL⟩ :=
    SpernerFiniteParameterWords.numeric_bounds n m V D
  have hE := epsilonDen_le_base n m V D
  have hRsize := (Nat.size_le_size hR).trans (size_pow_le A 6)
  have hZsize := (Nat.size_le_size hZ).trans (size_pow_le A 8)
  have hLsize := (Nat.size_le_size hL).trans (size_pow_le A 12)
  have hEsize := (Nat.size_le_size hE).trans (size_pow_le A 16)
  have hA := base_size n m V D
  have hM1 := size_mul_le 4 V
  have hM2 := size_add_one_le (4 * V)
  rw [show (4 : ℕ).size = 3 by decide] at hM1
  have hM : sparseRatBits (radiusQ V) ≤ V.size + 5 := by
    simp only [radiusQ, sparseRatBits, Rat.num_natCast, Rat.den_natCast,
      Int.natAbs_natCast, Nat.size_one]
    omega
  unfold spernerRecordedQueryParameterBits rhoQ epsilonQ lambdaQ deltaQ
  rw [reciprocal_bits _ (rhoDen_pos n m V hn),
    reciprocal_bits _ (epsilonDen_pos n m V D hn),
    reciprocal_bits _ (lambdaDen_pos n m V D hn),
    reciprocal_bits _ (deltaDen_pos n m V D hn)]
  have hg : sparseRatBits membershipGamma = 4 := by
    norm_num [membershipGamma,sparseRatBits]
    rfl
  rw [hg]
  dsimp only [A] at *
  unfold dataSize at *
  omega

/-- The canonical denominator-cleared table has unit denominators and
bounded numerator magnitudes. -/
def IntegralBounded {n m : ℕ} (v : Fin n → Fin m → ℚ) (V : ℕ) : Prop :=
  ∀ i g, (v i g).den = 1 ∧ (v i g).num.natAbs ≤ V

theorem table_bits {n m : ℕ} (v : Fin n → Fin m → ℚ) (V : ℕ)
    (hv : IntegralBounded v V) : rationalTableInputBits v ≤ n * m * (V.size + 1) := by
  unfold rationalTableInputBits
  calc
    _ ≤ ∑ _p : Fin n × Fin m, (V.size + 1) := by
      apply Finset.sum_le_sum
      intro p _
      rw [(hv p.1 p.2).1]
      have h := Nat.size_le_size (hv p.1 p.2).2
      simpa only [Nat.size_one] using Nat.add_le_add_right h 1
    _ = _ := by simp [Fintype.card_prod]

def coefficientBits (n m V D : ℕ) : ℕ :=
  5 + 1024 * (n + 1) * (m + 1) * (n * m + 66) * dataSize n m V D

def exponent (n m V D : ℕ) : ℕ :=
  2 + (augmentedEntries n m + 1) * coefficientBits n m V D

def bound (n m V D : ℕ) : ℕ := 2 ^ exponent n m V D

def gap (n m V D : ℕ) : ℕ := gramGapDenominator (rows n m) (bound n m V D)
def mesh (n m V D : ℕ) : ℕ := spernerMeshScale n (gap n m V D)

theorem coefficientBits_dominates {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (V D : ℕ) (hv : IntegralBounded v V) :
    entryBits v (rhoQ n m V) (epsilonQ n m V D) (lambdaQ n m V D)
      (radiusQ V) membershipGamma (deltaQ n m V D) ≤ coefficientBits n m V D := by
  have ht := table_bits v V hv
  have hp := parameter_bits n m V D hn
  have hd : 1 ≤ dataSize n m V D := by unfold dataSize; omega
  have hinput : 1 + n.size + m.size + rationalTableInputBits v +
      spernerRecordedQueryParameterBits (rhoQ n m V) (epsilonQ n m V D)
        (lambdaQ n m V D) (radiusQ V) membershipGamma (deltaQ n m V D) ≤
      (n * m + 66) * dataSize n m V D := by
    have hV : V.size + 1 ≤ dataSize n m V D := by unfold dataSize; omega
    have htab := ht.trans (Nat.mul_le_mul_left (n * m) hV)
    have hdim : 1 + n.size + m.size ≤ dataSize n m V D := by unfold dataSize; omega
    nlinarith
  let input := 1 + n.size + m.size + rationalTableInputBits v +
    spernerRecordedQueryParameterBits (rhoQ n m V) (epsilonQ n m V D)
      (lambdaQ n m V D) (radiusQ V) membershipGamma (deltaQ n m V D)
  change 1 + 4 * (1 + 4 * (64 * (n + 1) * (m + 1) * input)) ≤ coefficientBits n m V D
  calc
    _ = 5 + (1024 * (n + 1) * (m + 1)) * input := by ring
    _ ≤ 5 + (1024 * (n + 1) * (m + 1)) * ((n * m + 66) * dataSize n m V D) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hinput) _
    _ = _ := by unfold coefficientBits; ring

theorem bound_dominates {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (V D : ℕ) (hv : IntegralBounded v V) :
    integerBound v (rhoQ n m V) (epsilonQ n m V D) (lambdaQ n m V D)
      (radiusQ V) membershipGamma (deltaQ n m V D) ≤ bound n m V D := by
  apply Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
  unfold integerBits exponent
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (coefficientBits_dominates hn v V D hv)) 2

theorem mesh_dominates {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (V D : ℕ) (hv : IntegralBounded v V) :
    SpernerRecordedSlotCommonLP.mesh v (rhoQ n m V) (epsilonQ n m V D)
      (lambdaQ n m V D) (radiusQ V) membershipGamma (deltaQ n m V D) ≤ mesh n m V D := by
  have hB := bound_dominates hn v V D hv
  have hgap : gramGapDenominator (rows n m)
      (integerBound v (rhoQ n m V) (epsilonQ n m V D) (lambdaQ n m V D)
        (radiusQ V) membershipGamma (deltaQ n m V D)) ≤ gap n m V D := by
    unfold gap gramGapDenominator
    gcongr
  unfold mesh SpernerRecordedSlotCommonLP.mesh spernerMeshScale
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.size_le_size (Nat.mul_le_mul_left _ hgap)

theorem mesh_pos (n m V D : ℕ) : 0 < mesh n m V D := spernerMeshScale_pos _ _

/-- The ordinary preprocessor's integer table satisfies the concrete input
condition used in the physical mesh, without supplying any extra witness. -/
theorem scaled_integral (a : SpernerUniformIntegerPreprocessRAM.Case) :
    IntegralBounded (SpernerUniformIntegerPreprocessRAM.scaled a)
      (SpernerUniformIntegerPreprocessRAM.V a) := by
  intro i g
  let j : Fin (a.d + 1) := i
  have same := fixedAgentProductScaledValues_eq_integer a.values j g
  constructor
  · change (fixedAgentProductScaledValues a.values j g).den = 1
    rw [same,Rat.den_intCast]
  · have h := SpernerUniformIntegerPreprocessRAM.scaled_value_bound a i g
    change |fixedAgentProductScaledValues a.values j g| ≤ _ at h
    change (fixedAgentProductScaledValues a.values j g).num.natAbs ≤ _
    rw [same] at h ⊢
    simpa only [Rat.num_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le] using h

/-- The six numerical fields are exactly the manuscript's selected
regularizers installed by the ordinary preprocessor. -/
theorem parameters_exact (a : SpernerUniformIntegerPreprocessRAM.Case) :
    let I := SpernerUniformIntegerPreprocessRAM.instance a
    let n := SpernerUniformIntegerPreprocessRAM.n a
    let V := SpernerUniformIntegerPreprocessRAM.V a
    let D := SpernerUniformIntegerPreprocessRAM.D a
    SpernerActualManuscriptColoring.rho I = rhoQ n a.m V ∧
    SpernerActualManuscriptColoring.delta I = deltaQ n a.m V D ∧
    SpernerActualManuscriptColoring.lam I = lambdaQ n a.m V D ∧
    SpernerActualManuscriptColoring.eps I = epsilonQ n a.m V D := by
  dsimp only
  let I := SpernerUniformIntegerPreprocessRAM.instance a
  let n := SpernerUniformIntegerPreprocessRAM.n a
  let V := SpernerUniformIntegerPreprocessRAM.V a
  let D := SpernerUniformIntegerPreprocessRAM.D a
  have hn : 0 < n := Nat.succ_pos a.d
  have hD : 0 < D := gramGapDenominator_pos (n + 1) (SpernerUniformIntegerPreprocessRAM.coefficient a)
  have hρ : SpernerActualManuscriptColoring.rho I = rhoQ n a.m V := rho_eq_reciprocal n a.m V hn
  have hδ : SpernerActualManuscriptColoring.delta I = deltaQ n a.m V D := by
    change membershipDelta n D (SpernerActualManuscriptColoring.rho I) = _
    rw [hρ]
    exact delta_eq_reciprocal n a.m V D hn hD
  have hLam : SpernerActualManuscriptColoring.lam I = lambdaQ n a.m V D := by
    change SpernerActualManuscriptColoring.delta I / (2 * dualSquareBound n a.m (V : ℚ)) = _
    rw [hδ]
    exact lambda_eq_reciprocal n a.m V D hn
  refine ⟨hρ,hδ,hLam,?_⟩
  change SpernerActualManuscriptColoring.delta I / (2 * rationalPricePrefixBound n a.m (4 * (V : ℚ) + 1)) =
    epsilonQ n a.m V D
  rw [hδ,rationalPricePrefixBound_closed]
  unfold deltaQ epsilonQ epsilonDen
  push_cast
  rw [div_div]
  congr 1
  ring

/-- The common-point theorem is valid at the physically computed mesh. -/
theorem common_simplex_at_mesh {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (V D : ℕ) (hv : IntegralBounded v V)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (x₀ : Var n m → ℚ)
    (hx₀ : Feasible hn hmn v (rhoQ n m V) (epsilonQ n m V D) (lambdaQ n m V D)
      (radiusQ V) membershipGamma (deltaQ n m V D) T x₀)
    (hnear : x₀ objectiveVar ≤ 2 * (n : ℚ) / (mesh n m V D : ℚ)) :
    ∃ w, InSimplex w ∧ ∀ i, SpernerRecordedSlotCommonValid hn hmn v
      (rhoQ n m V) (epsilonQ n m V D) (lambdaQ n m V D) (radiusQ V)
      membershipGamma (deltaQ n m V D) i (T i) w := by
  apply exists_common_simplex_of_near hn hmn v (rhoQ n m V) (epsilonQ n m V D)
    (lambdaQ n m V D) (radiusQ V) membershipGamma (deltaQ n m V D) T x₀ hx₀
  apply hnear.trans
  have hp := SpernerRecordedSlotCommonLP.mesh_pos v
    (rhoQ n m V) (epsilonQ n m V D) (lambdaQ n m V D) (radiusQ V)
    membershipGamma (deltaQ n m V D)
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hp)
  exact_mod_cast mesh_dominates hn v V D hv

end FairDivision.FE.SpernerRecordedSlotIntegerMeshBudget
