import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.PriceMaskBits
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PriceKKTData
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedDyadicParameters

/-! Write all interval classifier exponents in unary and all exponentially large constants in binary. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SignedPriceParameters
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime

def cap (n m b : ℕ) :=
  let R := spernerQPPaddedKKTRowCount n m
  let S := spernerQPPaddedKKTSplitCount n m
  R+S+2+(R*S+R+S)*(4+2*(FoldedDyadicParameters.scalarExp b+1))
def denExp (n m b : ℕ) := 1024*(cap n m b+1)^3
def workExp (n m b : ℕ) := b+2*denExp n m b+FoldedDyadicParameters.scalarExp b+2

theorem agree (n m b : ℕ) :
    PriceMaskBits.denCap (PriceKKTData.bitCap n m (2^b))=2^(denExp n m b) ∧
    2^b≤2^(workExp n m b) ∧
    2*((PriceMaskBits.denCap (PriceKKTData.bitCap n m (2^b)))^2*(4*(2^b)^6))≤2^(workExp n m b) := by
  have C := (FoldedDyadicParameters.agree n m b).2.1
  have capEq : PriceKKTData.bitCap n m (2^b)=cap n m b := by
    simp only [PriceKKTData.bitCap,cap,C,Nat.size_pow]
  have D : PriceMaskBits.denCap (PriceKKTData.bitCap n m (2^b))=2^(denExp n m b) := by
    rw [capEq]; rfl
  refine ⟨D,Nat.pow_le_pow_right (by decide) (by unfold workExp; omega),?_⟩
  rw [D,C]
  change 2^1*((2^(denExp n m b))^2*2^(FoldedDyadicParameters.scalarExp b))≤_
  rw [←pow_mul,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold workExp
  omega

theorem parameters_unary {n m b : List Bool → ℕ} (hn : UnaryFn n) (hm : UnaryFn m) (hb : UnaryFn b) :
    UnaryFn (fun z => denExp (n z) (m z) (b z)) ∧ UnaryFn (fun z => workExp (n z) (m z) (b z)) := by
  have C := (FoldedDyadicParameters.parameters_unary hn hm hb).2.1
  have hcap : UnaryFn (fun z => cap (n z) (m z) (b z)) := by
    unfold cap spernerQPPaddedKKTRowCount spernerQPPaddedKKTSplitCount spernerQPRowCount
    repeat' first | assumption | apply UnaryFn.add | apply UnaryFn.mul | apply UnaryFn.const
  have d : UnaryFn (fun z => denExp (n z) (m z) (b z)) := by
    let f := hcap.add (UnaryFn.const 1)
    apply ((UnaryFn.const 1024).mul ((f.mul f).mul f)).of_eq
    intro z; unfold denExp; ring
  exact ⟨d,(((hb.add ((UnaryFn.const 2).mul d)).add C).add (UnaryFn.const 2))⟩
end FairDivision.FE.MixedManna.Interval.SignedPriceParameters
