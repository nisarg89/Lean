import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonLPAffine
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerSelectedIntegerData
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonDualUnique
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.ComputableRationalFairness
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceParetoGap
import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteScoreBankGap
import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteWitnessConsolidation
import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteWitnessConsolidationExact
import FairDivision.Computation.Optimization.Prices.PriceInterlacing
import FairDivision.Computation.Optimization.Convexity.SimplexWeightBounds

/-!
# Exact fairness and fPO in the actual retained common-weight bank

This is the manuscript's final mathematical handoff, with every finite
parameter fixed by the original rational instance. The actual common LP
keeps the selected QP, sign, slot and divergence-branch regions valid.
Their shared selected prices give signed interlacing and the finite gap;
the flow consolidation and integer gap prove one retained row is accepted.
Every retained row is already fPO by the integer Pareto-gap bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRetainedCommonGuarantees

open FairDivision.Optimization SpernerUniformIntegerPreprocessRAM
open FairDivision.FE

abbrev Instance := SpernerUniformIntegerPreprocessRAM.Case

def rho (a : Instance) := SpernerActualManuscriptColoring.rho (SpernerUniformIntegerPreprocessRAM.«instance» a)
def delta (a : Instance) := SpernerActualManuscriptColoring.delta (SpernerUniformIntegerPreprocessRAM.«instance» a)
def lam (a : Instance) := SpernerActualManuscriptColoring.lam (SpernerUniformIntegerPreprocessRAM.«instance» a)
def eps (a : Instance) := SpernerActualManuscriptColoring.eps (SpernerUniformIntegerPreprocessRAM.«instance» a)
def box (a : Instance) : ℚ := 4*(V a : ℚ)+1

def ValidBank (a : Instance)
    (T : Fin (n a) → SpernerRecordedSlotCommonTemplate (n a) a.m)
    (w : Fin (n a) → ℚ) : Prop :=
  ∀ i,SpernerRecordedSlotCommonValid (Nat.succ_pos a.d) a.enoughItems (scaled a)
    (rho a) (eps a) (lam a) (box a) membershipGamma (delta a) i (T i) w

/-- At the exact actual recovered common weight, the same retained label
allocations contain an exactly fair candidate and all are exactly fPO. -/
theorem accepts_and_fpo (a : Instance)
    (T : Fin (n a) → SpernerRecordedSlotCommonTemplate (n a) a.m)
    (w : Fin (n a) → ℚ) (hw : SpernerRecordedSlotCommonLP.InSimplex w) (hAll : ValidBank a T w) :
    (∃ i,rationalFairnessTest (Nat.succ_pos a.d) a.enoughItems (scaled a) (T i).allocation=true) ∧
      ∀ i,IsConstrainedFPO (fun j g=>(scaled a j g : ℝ)) (T i).allocation.1 := by
  classical
  let hn : 0<n a:=Nat.succ_pos a.d
  let v : Fin (n a) → Fin a.m → ℝ:=fun i g=>(scaled a i g : ℝ)
  let wr : stdSimplex ℝ (Fin (n a)) := ⟨fun i => (w i : ℝ), by
    constructor
    · intro i
      change (0 : ℝ) ≤ (w i : ℝ)
      exact_mod_cast hw.1 i
    · change ∑ i, (w i : ℝ) = 1
      exact_mod_cast hw.2⟩
  let α : Fin (n a) → ℝ:=simplexWeights (rho a : ℝ) wr
  let B : Fin (n a) → BalancedAllocation (n a) a.m:=fun i=>(T i).allocation
  have hRhoQ : 0<rho a:=SpernerActualManuscriptColoring.rho_pos _
  have hDeltaQ : 0<delta a:=SpernerActualManuscriptColoring.delta_pos _
  have hLamQ : 0<lam a:=SpernerActualManuscriptColoring.lam_pos _
  have hEpsQ : 0<eps a:=SpernerActualManuscriptColoring.eps_pos _
  have hRho : (0 : ℝ)<rho a:=by exact_mod_cast hRhoQ
  have hDelta : (0 : ℝ)≤delta a:=by exact_mod_cast hDeltaQ.le
  have hLam : (0 : ℝ)≤lam a:=by exact_mod_cast hLamQ.le
  have hEps : (0 : ℝ)<eps a:=by exact_mod_cast hEpsQ
  have hUpper : (n a : ℝ)*(rho a : ℝ)<1:=by
    exact_mod_cast SpernerActualManuscriptColoring.rho_upper (SpernerUniformIntegerPreprocessRAM.«instance» a)
  have hFloor (i : Fin (n a)) : (rho a : ℝ)≤α i:=rho_le_simplexWeights _ hUpper wr i
  have hNonnegative (i : Fin (n a)) : 0≤α i:=(hRho.le.trans (hFloor i))
  have hSum : ∑ i,α i=1:=by
    simp [α,simplexWeights,Finset.sum_add_distrib,←Finset.mul_sum,wr.2.2]
  have hUnit (i : Fin (n a)) : 0≤α i ∧ α i≤1:=by
    refine ⟨hNonnegative i,?_⟩
    rw [←hSum]
    exact Finset.single_le_sum (fun j _=>hNonnegative j) (Finset.mem_univ i)
  have hWeight (i : Fin (n a)) : (spernerRationalWeight (n a) (rho a) w i : ℝ)=α i:=
    spernerRationalWeight_cast _ _ wr (fun _=>rfl) i
  have hBoxQ : 0≤box a:=by unfold box; positivity
  obtain ⟨xi,price,hCommon⟩:=recordedSlotCommonValid_sharedDual hn a.enoughItems (scaled a)
    (rho a) (eps a) (lam a) (box a) membershipGamma (delta a) w hBoxQ hLamQ T hAll
  let i₀ : Fin (n a):=⟨0,hn⟩
  obtain ⟨z₀,hRegion₀,hXi₀,hPrice₀,_,_⟩:=hCommon i₀
  let z : DualPoint (n a) a.m:=(fun i=>(xi i : ℝ),fun g=>(price g : ℝ))
  have hPoint : ((fun i=>(z₀.point.xi i : ℝ)),fun g=>(z₀.point.price g : ℝ))=z:=by
    simp only [hXi₀,hPrice₀,z]
  have hBox : z∈dualFeasibleBox v α (4*(V a : ℝ)+1):=by
    have h:=spernerRationalQPFeasible_realDual (scaled a)
      (spernerRationalWeight (n a) (rho a) w) (box a) z₀.point ((spernerQPMatrixFeasible_iff _ _ _ _ _).mp hRegion₀.toKKT.feasible)
    simpa [hPoint,v,box,hWeight] using h
  have hRegularized : ∀ y∈dualFeasibleBox v α (4*(V a : ℝ)+1),
      regularizedDualObjective (lam a : ℝ) z≤regularizedDualObjective (lam a : ℝ) y:=by
    have h:=SpernerRationalQPKKT.optimal_real (scaled a) (rho a) (box a) (lam a) w z₀.point
      hBoxQ hLamQ hRegion₀.toKKT
    simpa [hPoint,v,box,hWeight] using h
  have hScore (i : Fin (n a)) : IsScoreMax v α z.2 (eps a : ℝ) (B i).1:=by
    obtain ⟨zi,hRegion,hXi,hPrice,_,_⟩:=hCommon i
    have h:=hRegion.scoreMax hEpsQ.le
    rw [hPrice] at h
    simpa only [v,z,B,hWeight,SpernerRecordedSlotCommonTemplate.allocation] using h
  let inst:=SpernerUniformIntegerPreprocessRAM.«instance» a
  have castBox : (box a : ℝ)=4*(V a : ℝ)+1:=by simp [box]
  have prefixCast : pricePrefixBound (n a) a.m (4*(V a : ℝ)+1)=(SpernerActualManuscriptColoring.prefixBound inst : ℝ):=by
    rw [←castBox,pricePrefixBound_cast];rfl
  have squareCast : ((n a+a.m : ℕ)*(4*(V a : ℝ)+1)^2)=(SpernerSlotScoreParameterRAM.dualSquareBound (n a) a.m (V a) : ℝ):=by simp [SpernerSlotScoreParameterRAM.dualSquareBound]
  have hPrefix : (eps a : ℝ)*pricePrefixBound (n a) a.m (4*(V a : ℝ)+1)=(delta a : ℝ)/2:=by
    have h:=SpernerActualManuscriptColoring.prefix_slack_exact (SpernerUniformIntegerPreprocessRAM.«instance» a)
    rw [prefixCast]
    exact_mod_cast h
  have hSlack : (lam a : ℝ)*((n a+a.m : ℕ)*(4*(V a : ℝ)+1)^2)+
      (eps a : ℝ)*pricePrefixBound (n a) a.m (4*(V a : ℝ)+1)=(delta a : ℝ):=by
    have h:=SpernerActualManuscriptColoring.total_slack_exact (SpernerUniformIntegerPreprocessRAM.«instance» a)
    rw [prefixCast,squareCast]
    exact_mod_cast h
  have hValue : ∀ i g,|v i g|≤(V a : ℝ):=by
    intro i g
    change |(scaled a i g : ℝ)| ≤ (V a : ℝ)
    exact_mod_cast scaled_value_bound a i g
  have hGap (i : Fin (n a)) : balancedDualObjective z.1 z.2-
      weightedWelfare v α (integralFractional (B i).1)≤(delta a : ℝ):=by
    have h:=scoreMax_dual_gap_at_value_bound hn a.enoughItems v α (V a) (lam a) (eps a)
      (Nat.cast_nonneg _) hValue hUnit hLam hEps.le z hBox hRegularized (B i).1 (hScore i)
    rwa [hSlack] at h
  have hInterlace (i j k : Fin (n a)) (t : ℕ) (ht : t<a.m/n a+1) :=
    score_maximizers_price_interlace v α z.2 (eps a) hEps (B i).1 (B j).1
      (hScore i) (hScore j) k t (Finset.mem_range.mpr ht)
  have hPos (i j k : Fin (n a)) (t : ℕ) (ht : t<a.m/n a+1) :
      finitePrefixBest z.2 (bundle (B i).1 k) (t+2)-finitePrefixBest z.2 (bundle (B i).1 k) (t+1)≤
      finitePrefixBest z.2 (bundle (B j).1 k) (t+1)-finitePrefixBest z.2 (bundle (B j).1 k) t:=by
    simpa only [finitePrefixBest_fin] using (hInterlace i j k t ht).1.1
  have hNeg (i j k : Fin (n a)) (t : ℕ) (ht : t<a.m/n a+1) :
      finitePrefixBest (fun g=>-z.2 g) (bundle (B j).1 k) (t+2)-
        finitePrefixBest (fun g=>-z.2 g) (bundle (B j).1 k) (t+1)≤
      finitePrefixBest (fun g=>-z.2 g) (bundle (B i).1 k) (t+1)-
        finitePrefixBest (fun g=>-z.2 g) (bundle (B i).1 k) t:=by
    simpa only [finitePrefixBest_fin] using (hInterlace i j k t ht).2.2
  have hMin (i j : Fin (n a)) : orderedFlowDivergence
      (shiftedFairnessFlow α (fun X k l=>fairnessResidual hn a.enoughItems v X k l)
        (membershipGamma : ℝ) (delta a : ℝ)) (B i) i≤
      orderedFlowDivergence
      (shiftedFairnessFlow α (fun X k l=>fairnessResidual hn a.enoughItems v X k l)
        (membershipGamma : ℝ) (delta a : ℝ)) (B i) j:=by
    obtain ⟨zi,hRegion,hXi,hPrice,hBranch,hLabel⟩:=hCommon i
    have h:= (T i).labelRows_sound hn a.enoughItems (scaled a) (rho a) membershipGamma (delta a) w i hBranch hLabel j
    have hReal : (spernerRationalShiftedDivergence hn a.enoughItems (scaled a) (rho a)
        membershipGamma (delta a) w (B i) i : ℝ)≤
        (spernerRationalShiftedDivergence hn a.enoughItems (scaled a) (rho a)
        membershipGamma (delta a) w (B i) j : ℝ):=by exact_mod_cast h
    rw [spernerRationalShiftedDivergence_cast hn a.enoughItems (scaled a) (rho a)
        membershipGamma (delta a) w wr (fun _=>rfl),
      spernerRationalShiftedDivergence_cast hn a.enoughItems (scaled a) (rho a)
        membershipGamma (delta a) w wr (fun _=>rfl)] at hReal
    exact hReal
  let integerValues : Fin (n a) → Fin a.m → ℤ := fixedAgentProductIntegerValues a.values
  have hCast : (fun i g=>(integerValues i g : ℝ))=v:=by
    funext i g
    have val : scaled a i g = (integerValues i g : ℚ):=fixedAgentProductScaledValues_eq_integer a.values i g
    change (integerValues i g : ℝ) = ((scaled a i g : ℚ) : ℝ)
    rw [val];simp
  have hSmall : (membershipGamma : ℝ)+4*(delta a : ℝ)/(rho a : ℝ)<1:=by
    exact_mod_cast membership_fairness_lt_one (n a) (D a) (rho a) hRhoQ
  have hGamma : (0 : ℝ) ≤ membershipGamma:=by exact_mod_cast membershipGamma_pos.le
  have hFair : ∃ i,∀ j k,fairnessResidual hn a.enoughItems v (B i) j k≤0:=by
    by_cases hmod : a.m%n a=0
    · have h:=exists_integer_fair_of_finite_witnesses_exact hn a.enoughItems hmod integerValues α z.1 z.2 B
        (by simpa only [hCast] using hBox.2.2) membershipGamma (delta a) (rho a)
        hGamma hDelta hRho hFloor hSmall (by simpa only [hCast] using hGap)
        (fun i j k t ht=>hPos i j k t (by omega))
        (fun i j k t ht=>hNeg i j k t (by omega)) (by simpa only [hCast] using hMin)
      simpa only [hCast] using h
    · have h:=exists_integer_fair_of_finite_witnesses_nonzero hn a.enoughItems hmod integerValues α z.1 z.2 B
        (by simpa only [hCast] using hBox.2.2) membershipGamma (delta a) (rho a)
        hGamma hDelta hRho hFloor hSmall (by simpa only [hCast] using hGap)
        (fun i j k t ht=>hPos i j k t (by omega))
        (fun i j k t ht=>hNeg i j k t (by omega)) (by simpa only [hCast] using hMin)
      simpa only [hCast] using h
  refine ⟨?_,?_⟩
  · obtain ⟨i,hi⟩:=hFair
    exact ⟨i,(rationalFairnessTest_eq_true_iff hn a.enoughItems (scaled a) (B i)).mpr hi⟩
  · intro i
    have hIntegerBound : ∀ j g,|integerValues j g|≤(V a : ℤ):=by
      intro j g
      have h:=scaled_value_bound a j g
      have val : scaled a j g = (integerValues j g : ℚ):=fixedAgentProductScaledValues_eq_integer a.values j g
      rw [val] at h
      exact_mod_cast h
    obtain ⟨Aopt,hAopt,hMaximum,_,hLoss⟩:=scoreMax_welfare_gap hn v α z.2 (eps a)
      (4*(V a : ℝ)+1) hEps.le (by positivity) hBox.2.1 (B i).1 (hScore i)
    have hMargin : (delta a : ℝ)/2 < (rho a : ℝ)*
        (((1/(((n a+1).factorial : ℚ)*
          ((n a+1)*(2*(a.m*V a)+1)^2+1 : ℕ)^(n a+1))) : ℚ) : ℝ):=by
      have h:=membership_efficiency_margin (n a) (D a) (rho a) (SpernerUniformIntegerPreprocessRAM.«instance» a).D_pos hRhoQ
      change delta a / 2 < rho a / (D a : ℚ) at h
      have coefficient_eq : coefficient a = 2 * (a.m * V a) + 1 := by
        simp only [coefficient, Nat.mul_assoc]
      have hDen : (D a : ℚ) = ((n a + 1).factorial : ℚ) *
          (((n a + 1) * (2 * (a.m * V a) + 1)^2 + 1 : ℕ) : ℚ)^(n a + 1) := by
        simp only [D, gramGapDenominator, coefficient_eq, Nat.cast_mul, Nat.cast_pow]
      rw [hDen, div_eq_mul_one_div (rho a)] at h
      exact_mod_cast h
    have hFPO:=fpo_of_integer_welfare_loss hn integerValues (V a) hIntegerBound α (B i).1 (B i).2
      (rho a) ((delta a : ℝ)/2) hRho hFloor hMargin (by
        intro x hx
        rw [hCast]
        have h:=hMaximum x hx
        rw [hPrefix] at hLoss
        linarith)
    simpa only [hCast] using hFPO

end FairDivision.FE.SpernerRetainedCommonGuarantees
