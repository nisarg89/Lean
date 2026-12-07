import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedOmittedEquations
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedTernarySamples
import ArithmeticPrograms.LinearProgramming.LaxZeroObjectiveFeasibleSolver
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder

/-! Every full-dimensional affine tuple can be sampled by one ordinary encoded feasibility LP. -/

set_option autoImplicit false

namespace FairDivision.FE.BoxedOmittedLP
open FairDivision.Optimization Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding
open BoxedOmittedEquations
variable {r c : ℕ}

/-- Coefficients and right-hand side in nonnegative shifted coordinates. -/
def line (row : Fin r → Ordering → Fin c → ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ)
    (key : Column r c) (label : Ordering) : (Fin c → ℚ) × ℚ :=
  match boxedWeakColumnFinEquiv r c key with
  | .inl j => (fun t => if t=j then 1 else 0,0)
  | .inr (.inl i) => (row i label,b i-∑ j,row i label j*lo j)
  | .inr (.inr j) => (fun t => if t=j then 1 else 0,hi j-lo j)

def program (rows : Fin c → (Fin c → ℚ) × ℚ) : Program ℚ (c+c) c where
  A i := match finSumFinEquiv.symm i with
    | .inl k => (rows k).1
    | .inr k => fun j => -(rows k).1 j
  b i := match finSumFinEquiv.symm i with
    | .inl k => (rows k).2
    | .inr k => -(rows k).2
  c _ := 0

noncomputable def reply (rows : Fin c → (Fin c → ℚ) × ℚ) (lo : Fin c → ℚ) : Option (Fin c → ℚ) :=
  match LaxCertificateDecoder.readCertificate (c+c) c
    (Lax109476Proofs.RamUniformSolver.solve (encodeProgram (program rows))) with
  | some (.optimal x _) => some (fun j => lo j+x j)
  | _ => none

theorem line_eq (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) (lo hi u : Fin c → ℚ)
    (k : Column r c) (o : Ordering) :
    (∑ j, (line (fun i _ => A i) b lo hi k o).1 j * u j) =
        (line (fun i _ => A i) b lo hi k o).2 ↔
    encode A b lo hi (fun j => lo j+u j) k=0 := by
  cases h : boxedWeakColumnFinEquiv r c k with
  | inl j => simp [line,h,encode,boxedWeakSlackEncode,ite_mul]
  | inr z =>
    cases z with
    | inl i =>
      simp only [line,h,encode,Function.comp_apply,boxedWeakSlackEncode,mul_add,Finset.sum_add_distrib]
      constructor <;> intro hx <;> linarith
    | inr j => simp [line,h,encode,boxedWeakSlackEncode,ite_mul]; constructor <;> intro hx <;> linarith

theorem feasible (rows : Fin c → (Fin c → ℚ) × ℚ) (u : Fin c → ℚ) :
    PrimalFeasible (program rows) u ↔ (∀j,0≤u j) ∧ ∀k,(∑j,(rows k).1 j*u j)=(rows k).2 := by
  constructor
  · intro hu
    refine ⟨hu.1,?_⟩
    intro k
    have h₁ := hu.2 (finSumFinEquiv (.inl k))
    have h₂ := hu.2 (finSumFinEquiv (.inr k))
    simp only [program,rowValue,Equiv.symm_apply_apply,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] at h₁ h₂
    exact le_antisymm h₁ h₂
  · rintro ⟨hu,he⟩
    refine ⟨hu,?_⟩
    intro i
    obtain ⟨k,hk⟩ := finSumFinEquiv.surjective i
    subst i
    cases k <;> simp only [program,rowValue,Equiv.symm_apply_apply,neg_mul,Finset.sum_neg_distrib,he,le_refl]

theorem hits (row : Fin r → Ordering → Fin c → ℚ) (s : Fin r → Ordering)
    (b : Fin r → ℚ) (lo hi : Fin c → ℚ) (margin : Fin c) (x : Fin c → ℚ)
    (fx : BoxedWeakFeasible (fun i => row i (s i)) b lo hi x) :
    ∃ (keys : Fin c → Column r c) (labels : Fin c → Ordering) (y : Fin c → ℚ),
      reply (fun k => line row b lo hi (keys k) (labels k)) lo = some y ∧
      BoxedWeakFeasible (fun i => row i (s i)) b lo hi y ∧ x margin≤y margin := by
  classical
  let A : Matrix (Fin r) (Fin c) ℚ := fun i => row i (s i)
  obtain ⟨J,y,hJ,fy,hy,zeros,unique⟩ := pinned A b lo hi margin x fx
  let e := J.orderIsoOfFin hJ
  let keys (j : Fin c) := (e j).val
  let colour (k : Column r c) := match boxedWeakColumnFinEquiv r c k with
    | .inr (.inl i) => s i
    | _ => Ordering.eq
  let label (k : Fin c) := colour (keys k)
  let rows (k : Fin c) := line row b lo hi (keys k) (label k)
  have H (k : Fin c) : rows k = line (fun i _ => A i) b lo hi (keys k) .eq := by
    cases hk : boxedWeakColumnFinEquiv r c (keys k) with
    | inl i => simp [rows,line,label,colour,hk]
    | inr v => cases v <;> simp [rows,line,label,colour,hk,A]
  let v (j : Fin c) := y j-lo j
  have hv : (fun j => lo j+v j)=y := by funext j; simp [v]
  have fv : PrimalFeasible (program rows) v := by
    apply (feasible rows v).mpr
    refine ⟨fun j => sub_nonneg.mpr (fy.2 j).1,?_⟩
    intro k
    rw [H]
    apply (line_eq A b lo hi v (keys k) .eq).mpr
    rw [hv]
    exact zeros _ (e k).property
  obtain ⟨u,d,hw,valid⟩ := solve_zero_objective_optimal_of_feasible (program rows) (fun _ => rfl) ⟨v,fv⟩
  have f := ((feasible rows u).mp valid.1).2
  have hu : (fun j => lo j+u j)=y := by
    apply unique
    intro k hk
    let j := e.symm ⟨k,hk⟩
    have hkey : keys j=k := congrArg Subtype.val (e.apply_symm_apply ⟨k,hk⟩)
    have hf := f j
    rw [H] at hf
    have hz := (line_eq A b lo hi u (keys j) .eq).mp hf
    simpa only [hkey] using hz
  refine ⟨keys,label,y,?_,fy,hy⟩
  change reply rows lo = some y
  simp only [reply,hw,LaxCertificateDecoder.readCertificate_encode,hu]

end FairDivision.FE.BoxedOmittedLP
