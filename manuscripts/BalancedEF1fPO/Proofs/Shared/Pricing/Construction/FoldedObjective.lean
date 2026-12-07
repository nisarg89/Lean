import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.Regularization

/-! Both quota slopes in the folded LP, including equal bounds and canonical auxiliary coordinates. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.FoldedObjective
open Optimization FoldedSquare FoldedPriceObjective
open Lax109476.LinearProgram

def correction {n m : ℕ} (lo hi : ℚ) (x : SpernerRationalQPPoint n m) :=
  ∑ i, ((lo-((m/n:ℕ):ℚ))*x.xi i + (hi-lo-1)*x.positiveXi i)

def exactValue {n m : ℕ} (lo hi lam : ℚ) (x : SpernerRationalQPPoint n m) :=
  spernerRationalQPObjective lam x + correction lo hi x

def value {n m k : ℕ} (lo hi M lam : ℚ) (x : Point n m k) :=
  objective M lam x + correction lo hi x.original

def cost {n m k : ℕ} (lo hi M lam : ℚ) (x : FoldedPriceProgram.Vector n m k) :=
  value lo hi M lam (FoldedPriceProgram.unpack M x)

def program {n m : ℕ} (k : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (lo hi M lam : ℚ) :
    Program ℚ (FoldedPriceProgram.constraints n m k) (FoldedPriceProgram.columnCount n m k) :=
  { FoldedPriceProgram.program k v w M lam with
    c := fun j => -(FoldedPriceProgram.coefficient (cost (n := n) (m := m) (k := k) lo hi M lam) j) }

theorem canonical_value {n m : ℕ} (lo hi lam : ℚ) (x : SpernerRationalQPPoint n m) :
    (exactValue lo hi lam (spernerQPPositivePart x):ℝ) =
      regularized lo hi lam ((fun i => (x.xi i:ℝ)),fun g => (x.price g:ℝ)) := by
  have h (i) :
      (((m/n:ℕ):ℝ)*(x.xi i:ℝ)+max (x.xi i:ℝ) 0) +
        (((lo:ℝ)-((m/n:ℕ):ℝ))*(x.xi i:ℝ)+((hi:ℝ)-lo-1)*max (x.xi i:ℝ) 0) =
      rowAllowance lo hi (x.xi i:ℝ) := by unfold rowAllowance; ring
  simp only [exactValue,spernerRationalQPObjective,correction,spernerQPPositivePart,Rat.cast_add,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one,Rat.cast_pow,Rat.cast_max,Rat.cast_zero,
    regularized,dualObjective,dualQuadraticPenalty]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib] at e
  linarith only [e]

theorem canonical_improves {n m : ℕ} (lo hi lam : ℚ) (hle : lo ≤ hi) {v : Fin n → Fin m → ℚ}
    {w : Fin n → ℚ} {M : ℚ} {x : SpernerRationalQPPoint n m} (hx : SpernerRationalQPFeasible v w M x) :
    exactValue lo hi lam (spernerQPPositivePart x) ≤ exactValue lo hi lam x := by
  have each (i : Fin n) :
      (((m/n:ℕ):ℚ)*x.xi i+max (x.xi i) 0) + ((lo-((m/n:ℕ):ℚ))*x.xi i+(hi-lo-1)*max (x.xi i) 0) ≤
      (((m/n:ℕ):ℚ)*x.xi i+x.positiveXi i) + ((lo-((m/n:ℕ):ℚ))*x.xi i+(hi-lo-1)*x.positiveXi i) := by
    have hz := max_le (hx.2.2.2 i).2.2 (hx.2.2.2 i).1
    nlinarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hle)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_add_distrib] at h
  simp only [exactValue,spernerRationalQPObjective,correction,spernerQPPositivePart,Finset.sum_add_distrib]
  linarith only [h]

theorem approximation {n m k : ℕ} (lo hi : ℚ) {v : Fin n → Fin m → ℚ} {w : Fin n → ℚ} {M lam : ℚ}
    (hM : 0 < M) (hlam : 0 ≤ lam) {x : Point n m k} (hx : Feasible v w M x)
    (opt : ∀ z : Point n m k, Feasible v w M z → value lo hi M lam x ≤ value lo hi M lam z)
    {z : SpernerRationalQPPoint n m} (hz : SpernerRationalQPFeasible v w M z) :
    exactValue lo hi lam x.original-exactValue lo hi lam z ≤ 4*lam*M^2*(n+m:ℚ)*(1/4:ℚ)^k := by
  let e : ℚ := 4*M^2*(1/4:ℚ)^k
  choose tr hr er costr using fun i => exists_scaled (k := k) hM (hz.2.1 i)
  choose tp hp ep costp using fun g => exists_scaled (k := k) hM (hz.2.2.1 g)
  let y : Point n m k := ⟨z,tr,tp⟩
  have fy : Feasible v w M y := ⟨hz,fun i => ⟨hr i,er i⟩,fun g => ⟨hp g,ep g⟩⟩
  have lower {a : ℕ} (t : Fin a → Trace k) (s : Fin a → ℚ) (h : ∀ i,Rows (t i) ∧ s i=M*(2*t i 0-1)) :
      ∑ i, (s i)^2 ≤ ∑ i,scaled M (t i) := Finset.sum_le_sum fun i _ => scaled_lower (h i).1 (h i).2
  have upper {a : ℕ} (t : Fin a → Trace k) (s : Fin a → ℚ) (h : ∀ i, scaled M (t i) ≤ (s i)^2+e) :
      ∑ i, scaled M (t i) ≤ (∑ i,(s i)^2)+a*e := by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hl := mul_le_mul_of_nonneg_left (add_le_add (lower _ _ hx.2.1) (lower _ _ hx.2.2)) hlam
  have hu := mul_le_mul_of_nonneg_left (add_le_add (upper _ _ costr) (upper _ _ costp)) hlam
  have hm := opt y fy
  simp only [value,objective,y] at hm
  dsimp only [e] at hu
  unfold exactValue spernerRationalQPObjective
  linarith only [hl,hu,hm]

theorem cost_affine {n m k : ℕ} (lo hi M lam : ℚ) :
    IsFiniteRationalAffine (cost (n := n) (m := m) (k := k) lo hi M lam) := by
  apply finiteRationalAffine_add (FoldedPriceProgram.cost_affine M lam)
  apply finiteRationalAffine_sum Finset.univ
  intro i _
  apply finiteRationalAffine_add
  · apply finiteRationalAffine_smul
    exact finiteRationalAffine_smul M (finiteRationalAffine_sub
      (finiteRationalAffine_smul 2 (finiteRationalAffine_coord _)) (finiteRationalAffine_const 1))
  · exact finiteRationalAffine_smul _ (finiteRationalAffine_coord _)

theorem lp_gap {n m k : ℕ} (lo hi : ℚ) {v : Fin n → Fin m → ℚ} {w : Fin n → ℚ} {M lam : ℚ}
    (hM : 0 < M) (hlam : 0 ≤ lam) {x : FoldedPriceProgram.Vector n m k}
    (opt : IsPrimalOptimal (program k v w lo hi M lam) x) {z : SpernerRationalQPPoint n m}
    (hz : SpernerRationalQPFeasible v w M z) :
    exactValue lo hi lam (FoldedPriceProgram.unpack M x).original - exactValue lo hi lam z ≤
      4*lam*M^2*(n+m:ℚ)*(1/4:ℚ)^k := by
  let P := program k v w lo hi M lam
  have f (a : FoldedPriceProgram.Vector n m k) : PrimalFeasible P a ↔ Feasible v w M (FoldedPriceProgram.unpack M a) :=
    FoldedPriceProgram.feasible_iff v w hM.le lam a
  have val (a : FoldedPriceProgram.Vector n m k) : primalValue P a = cost lo hi M lam (0 : FoldedPriceProgram.Vector n m k)-cost lo hi M lam a := by
    change ∑ j, -FoldedPriceProgram.coefficient (cost lo hi M lam) j * a j = _
    simp only [neg_mul,Finset.sum_neg_distrib]
    have he := finiteRationalAffine_basis_expansion (cost_affine (n:=n) (m:=m) (k:=k) lo hi M lam) a
    change cost lo hi M lam a = cost lo hi M lam (0 : FoldedPriceProgram.Vector n m k) + ∑ j,FoldedPriceProgram.coefficient (cost lo hi M lam) j * a j at he
    linarith only [he]
  apply approximation lo hi hM hlam ((f _).mp opt.1) _ hz
  intro y hy
  obtain ⟨b,rfl⟩ := FoldedPriceProgram.pack_feasible v w y hy
  have ho := opt.2 b ((f b).mpr hy)
  change primalValue P b ≤ primalValue P x at ho
  rw [val,val] at ho
  change cost lo hi M lam x ≤ cost lo hi M lam b
  linarith only [ho]

end FairDivision.FE.MixedManna.Interval.FoldedObjective
