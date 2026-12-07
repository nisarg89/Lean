import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceSampleWords
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! One dimension-only bound for all signed faces, sparse owners, and the perturbation writer. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.IntervalCandidateBudget
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime
abbrev W := List Bool
def c (n:ℕ):=n+n+1
def r (n m:ℕ):=FaceRowAddress.width n m+FaceRowAddress.width n m
def base (n m:ℕ):=3*(c n+(r n m+c n))
def faces (n m:ℕ):=base n m ^ c n
def owners (n m:ℕ):=(n*m+1)^(2*n)
theorem code {n m:ℕ} : FaceSampleWords.Code n m=Fin (faces n m) := by
  unfold FaceSampleWords.Code FaceFiniteIndex.Code faces base c r
  rw [mul_pow,Nat.mul_comm (3^_)]
theorem enough {n m:ℕ} (hn:0<n) (hm:0 < m) :
    faces n m * owners n m≤((n+2)*(m+1))^(20*(n+1)) ∧ (m+1)^n≤((n+2)*(m+1))^(20*(n+1)) := by
  let B:=(n+2)*(m+1)
  have b6:6≤B:=Nat.mul_le_mul (by omega : 3≤n+2) (by omega : 2 ≤ m+1)
  have bn:n≤B:=by dsimp [B];nlinarith
  have bm:m≤B:=by dsimp [B];nlinarith
  have m1:m+1≤B:=by dsimp [B];nlinarith
  have nz:0<B:=by omega
  have b2:36≤B^2:=by nlinarith only [Nat.pow_le_pow_left b6 2]
  have mn:m*(n*n)≤B^3:=by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using Nat.mul_le_mul bm (Nat.mul_le_mul bn bn)
  have mulB:=Nat.mul_le_mul_right B b2
  have mul3:=Nat.mul_le_mul_right (B^3) b2
  have b1:base n m≤B^5:=by
    simp only [base,c,r,FaceRowAddress.width]
    nlinarith only [bn,b6,mn,mulB,mul3,Nat.zero_le B,Nat.zero_le (B^3)]
  have ob:n*m+1≤B:=by dsimp [B];nlinarith
  have hw:faces n m≤B^(5*(2*n+1)):=by
    change base n m^(n+n+1)≤_
    rw [show n+n+1=2*n+1 by omega, pow_mul]
    exact Nat.pow_le_pow_left b1 _
  have ow:owners n m≤B^(2*n):=Nat.pow_le_pow_left ob _
  exact ⟨(Nat.mul_le_mul hw ow).trans (by rw [←pow_add];apply Nat.pow_le_pow_right nz;omega),
    (Nat.pow_le_pow_left m1 n).trans (Nat.pow_le_pow_right nz (by omega))⟩
theorem physical {n m room:W→ℕ} (hn:UnaryFn n) (hm:UnaryFn m) (h:UnaryFn room) :
    UnaryFn (fun z=>min (faces (n z) (m z)) (room z)) ∧ UnaryFn (fun z=>min (owners (n z) (m z)) (room z)) := by
  have col:=(hn.add hn).add (UnaryFn.const 1)
  have rows:=(hn.add hn).add (hm.mul (hn.mul hn))
  have b:=(UnaryFn.const 3).mul (col.add ((rows.add rows).add col))
  exact ⟨b.powMin col h,((hn.mul hm).add (UnaryFn.const 1)).powMin ((UnaryFn.const 2).mul hn) h⟩
end FairDivision.FE.MixedManna.Interval.IntervalCandidateBudget
