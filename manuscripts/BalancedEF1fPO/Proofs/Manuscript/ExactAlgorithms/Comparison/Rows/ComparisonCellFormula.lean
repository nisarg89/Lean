import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Rows.ComparisonShiftedRhs
import ArithmeticPrograms.Rational.RationalWordOpsFP
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP

/-! Binary rational arithmetic for one margin row, after decoding its row and column tags. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ComparisonCellFormula
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization RationalWordOpsFP
abbrev W := List Bool
def orient {T : Type} (cn : ℚ → T) (sub : T → T → T) (s b : ℕ) (x : T) :=
  if b=0 then (if s=0 then sub (cn 0) x else x) else (if s=1 then sub (cn 0) x else cn 0)
def coeff {T : Type} (cn : ℚ → T) (sub : T → T → T) (k i j b s t col : ℕ) (x y : T) :=
  if k=0 then (if t=0 then (if i=col then cn 1 else cn 0) else (if t=2 then cn (-1) else cn 0))
  else if k=1 then (if t=0 then (if b=0 then cn 1 else cn (-1)) else cn 0)
  else if t=2 then (if b=0 then (if s=1 then cn 0 else cn (-1)) else cn 0)
  else orient cn sub s b (if t=0 then sub (if col=i then x else cn 0) (if col=j then y else cn 0)
    else sub (if col=j then cn 1 else cn 0) (if col=i then cn 1 else cn 0))
def bound {T : Type} (cn : ℚ → T) (sub : T → T → T) (k i j b s : ℕ) (R : T) :=
  if k=0 then cn 0 else if k=1 then (if b=0 then cn 1 else cn (-1)) else
    let pit (a : ℕ) := if a=0 then cn 0 else sub (cn 0) R
    sub (cn 0) (orient cn sub s b (sub (pit j) (pit i)))
def fields {n m : ℕ} : ComparisonMarginRow n m → ℕ × ℕ × ℕ × ℕ × ℕ
  | .inl (.inl i) => (0,i,0,0,0)
  | .inl (.inr b) => (1,0,0,0,b.toNat)
  | .inr ((g,⟨(i,j),_⟩),b) => (2,i,j,g,b.toNat)
def columns {n : ℕ} {a : Fin n} : ComparisonMarginColumn n a → ℕ × ℕ
  | .inl (.inl i) => (0,i)
  | .inl (.inr i) => (1,i.val)
  | .inr _ => (2,0)
theorem coeff_fp {k i j b s t l : W → ℕ} {x y : W → W}
    (hk : UnaryFn k) (hi : UnaryFn i) (hj : UnaryFn j) (hb : UnaryFn b) (hs : UnaryFn s) (ht : UnaryFn t)
    (hl : UnaryFn l) (hx : x∈FP) (hy : y∈FP) :
    (fun z=>coeff rat (run .sub) (k z) (i z) (j z) (b z) (s z) (t z) (l z) (x z) (y z))∈FP := by
  unfold coeff orient
  repeat' first | assumption | apply FPPred.ite_mem_FP | apply FPPred.eq | apply run_mem_FP |
    apply UnaryFn.const | apply constFn_mem_FP
theorem bound_fp {k i j b s : W → ℕ} {R : W → W} (hk : UnaryFn k) (hi : UnaryFn i)
    (hj : UnaryFn j) (hb : UnaryFn b) (hs : UnaryFn s) (hr : R∈FP) :
    (fun z=>bound rat (run .sub) (k z) (i z) (j z) (b z) (s z) (R z))∈FP := by
  unfold bound orient
  repeat' first | assumption | apply FPPred.ite_mem_FP | apply FPPred.eq | apply run_mem_FP |
    apply UnaryFn.const | apply constFn_mem_FP
theorem coeff_exact {p m : ℕ} (v : Fin (p+1) → Fin m → ℚ) (ext : ℕ → ℕ → ℚ)
    (hv : ∀(i : Fin (p+1)) (g : Fin m),ext i g=v i g)
    (r : ComparisonMarginRow (p+1) m) (digit : Fin 3) (l : ComparisonMarginColumn (p+1) 0) :
    let (k,i,j,g,b):=fields r; let (t,a):=columns l
    coeff rat (run .sub) k i j b digit t a (rat (ext i g)) (rat (ext j g)) =
      rat (ComparisonFaceGrid.row v 0 r (BoxedTernarySamples.sign digit) l) := by
  classical
  rcases r with (i|b) | ⟨⟨g,⟨⟨i,j⟩,h⟩⟩,b⟩
  · rcases l with (u|u) | u
    · by_cases he : i.val=u.val <;> simp [fields,columns,coeff,ComparisonFaceGrid.row,comparisonMarginMatrix,Fin.ext_iff,he]
    all_goals rfl
  · cases b <;> rcases l with (u|u) | u <;> rfl
  · have hne : i.val ≠ j.val := Nat.ne_of_lt h
    have hne2 := Ne.symm hne
    rcases l with (u|u) | u
    · by_cases hi : u.val=i.val <;> by_cases hj : u.val=j.val <;> fin_cases digit <;> cases b <;>
        simp [fields,columns,coeff,orient,BoxedTernarySamples.sign,ComparisonFaceGrid.row,
          comparisonMarginMatrix,comparisonEquationMatrix,hv,Fin.ext_iff,hi,hj,hne,hne2,run_rat,Op.eval]
    · by_cases hi : u.val.val=i.val <;> by_cases hj : u.val.val=j.val <;> fin_cases digit <;> cases b <;>
        simp [fields,columns,coeff,orient,BoxedTernarySamples.sign,ComparisonFaceGrid.row,
          comparisonMarginMatrix,comparisonEquationMatrix,Fin.ext_iff,hi,hj,hne,hne2,run_rat,Op.eval]
    · fin_cases digit <;> cases b <;> rfl
theorem bound_exact {p m : ℕ} (R : ℚ) (r : ComparisonMarginRow (p+1) m) (digit : Fin 3) :
    let (k,i,j,_,b):=fields r
    bound rat (run .sub) k i j b digit (rat R) =
      rat (ComparisonShiftedRhs.rhs (0:Fin (p+1)) R (BoxedTernarySamples.sign digit) r) := by
  rcases r with (i|b) | ⟨⟨g,⟨⟨i,j⟩,h⟩⟩,b⟩
  · rfl
  · cases b <;> rfl
  · by_cases hi : i=0 <;> by_cases hj : j=0 <;> fin_cases digit <;> cases b <;>
      simp [bound,orient,fields,BoxedTernarySamples.sign,ComparisonShiftedRhs.rhs,
        ComparisonShiftedRhs.orientation,ComparisonShiftedRhs.potential,hi,hj,run_rat,Op.eval]
end FairDivision.FE.MixedManna.ComparisonCellFormula
