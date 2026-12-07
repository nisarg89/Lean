import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedLPFaceGrid
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP

/-! Polynomial-time access to any active equality and sign in a numbered face candidate on the padded input. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.GridTupleDigits
open Complexity Complexity.Tactic.PolyTime
abbrev W := List Bool
def cut (a b k : ℕ) := min (b^k) (a+1)
def digit (a b k : ℕ) := a / cut a b k % b
def rowKey (code r c j : ℕ) := digit (code / cut code 3 c) (c+(r+c)) j
def rowSign (code c j : ℕ) := digit (code % cut code 3 c) 3 j
theorem unary {code r c j : W → ℕ} (ha : UnaryFn code) (hr : UnaryFn r) (hc : UnaryFn c) (hj : UnaryFn j) :
    UnaryFn (fun z => rowKey (code z) (r z) (c z) (j z)) ∧ UnaryFn (fun z => rowSign (code z) (c z) (j z)) := by
  have hcut {a b k : W → ℕ} (a' : UnaryFn a) (b' : UnaryFn b) (k' : UnaryFn k) :
      UnaryFn (fun z => cut (a z) (b z) (k z)) := b'.powMin k' (a'.add (UnaryFn.const 1))
  have hd {a b k : W → ℕ} (a' : UnaryFn a) (b' : UnaryFn b) (k' : UnaryFn k) :
      UnaryFn (fun z => digit (a z) (b z) (k z)) := (a'.div (hcut a' b' k')).mod b'
  exact ⟨hd (ha.div (hcut ha (UnaryFn.const 3) hc)) (hc.add (hr.add hc)) hj,
    hd (ha.mod (hcut ha (UnaryFn.const 3) hc)) (UnaryFn.const 3) hj⟩

private theorem halves (a b k : ℕ) : a / cut a b k = a / b^k ∧ a % cut a b k = a % b^k := by
  by_cases h : b^k≤a+1
  · simp [cut,min_eq_left h]
  · have hp : a<b^k := by omega
    simp [cut,min_eq_right (by omega : a+1≤b^k),Nat.div_eq_of_lt hp,Nat.mod_eq_of_lt hp]

theorem exact_digits {r c : ℕ} (a : Fin (((c+(r+c))^c)*(3^c))) (j : Fin c) :
    rowKey a r c j = (finFunctionFinEquiv.symm (finProdFinEquiv.symm a).1 j).val ∧
    rowSign a c j = (finFunctionFinEquiv.symm (finProdFinEquiv.symm a).2 j).val := by
  simp only [rowKey,rowSign,digit,(halves _ _ _).1,(halves _ _ _).2]
  exact ⟨rfl,rfl⟩
end FairDivision.FE.MixedManna.GridTupleDigits
