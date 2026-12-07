import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPricePrecision
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP

/-! Physical dyadic height parameters for the original folded price and KKT LPs. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.FoldedDyadicParameters
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime
open SpernerQPKKTFullBudgetByBits Lax759944.BinaryWordEncoding BooleanWordCodecsTM2
abbrev W := List Bool
def denExp (n m b : ℕ) := budgetByBits n m (b+1)
def scalarExp (b : ℕ) := 2+6*b
def depth (n m b : ℕ) := if n+m=0 then 0 else (n+m).size+16+26*b+8*denExp n m b
def powerField (e : ℕ) : W := [false,false] ++ (List.replicate e [false,true]).flatten ++ [true,false]
theorem agree (n m b : ℕ) :
    spernerQPKKTSelectedFullCoordinateDenCap n m (2^b) = 2^(denExp n m b) ∧
    4*(2^b)^6=2^(scalarExp b) ∧ FoldedPricePrecision.depth n m (2^b)=depth n m b := by
  have hd : spernerQPKKTSelectedFullCoordinateDenCap n m (2^b)=2^(denExp n m b) := by
    simp [spernerQPKKTSelectedFullCoordinateDenCap,fullBudget_eq_byBits,denExp,Nat.size_pow]
  have hC : 4*(2^b)^6=2^(scalarExp b) := by
    change 2^2*(2^b)^6=2^(2+6*b)
    rw [←pow_mul,←pow_add,Nat.mul_comm b 6]
  refine ⟨hd,hC,?_⟩
  have hR : SpernerQPSelectedAccuracyHeight.resolutionHeight n m (2^b)=2^(4*denExp n m b+7+12*b) := by
    unfold SpernerQPSelectedAccuracyHeight.resolutionHeight
    dsimp only
    rw [hd,hC]
    change ((2^(denExp n m b))^2*2^(2+6*b))^2*2^3=_
    rw [←pow_mul,←pow_add,←pow_mul,←pow_add]
    congr 1
    ring
  unfold FoldedPricePrecision.depth
  rw [hR]
  have eq : 4*(2^b)^2*(n+m)*(2^(4*denExp n m b+7+12*b))^2 =
      (n+m)*2^(16+26*b+8*denExp n m b) := by
    calc
      _ = (n+m)*((2^2*(2^b)^2)*(2^(4*denExp n m b+7+12*b))^2) := by ring
      _ = _ := by
        rw [←pow_mul,←pow_add,←pow_mul,←pow_add]
        congr 2
        ring
  rw [eq]
  by_cases h : n+m=0
  · simp [depth,h]
  · rw [←Nat.shiftLeft_eq_mul_pow,Nat.size_shiftLeft h]
    rw [depth,if_neg h]
    omega
theorem parameters_unary {n m b : W → ℕ} (hn : UnaryFn n) (hm : UnaryFn m) (hb : UnaryFn b) :
    UnaryFn (fun z => denExp (n z) (m z) (b z)) ∧ UnaryFn (fun z => scalarExp (b z)) ∧
    UnaryFn (fun z => depth (n z) (m z) (b z)) := by
  have hD : UnaryFn (fun z => denExp (n z) (m z) (b z)) := by
    unfold denExp budgetByBits spernerQPVarCount spernerQPRowCount spernerQPKKTEntryPolynomial
    repeat' first | assumption | apply UnaryFn.add | apply UnaryFn.mul | apply UnaryFn.const
  have hC : UnaryFn (fun z => scalarExp (b z)) := (UnaryFn.const 2).add ((UnaryFn.const 6).mul hb)
  have hsize : UnaryFn (fun z => (n z+m z).size) :=
    (UnaryFn.length (Complexity.bits_mem_FP (hn.add hm))).of_eq (fun z => Nat.size_eq_bits_len _)
  refine ⟨hD,hC,?_⟩
  exact UnaryFn.ite (FPPred.eq (hn.add hm) (UnaryFn.const 0)) (UnaryFn.const 0)
    (((hsize.add (UnaryFn.const 16)).add ((UnaryFn.const 26).mul hb)).add ((UnaryFn.const 8).mul hD))
theorem powerField_fp {e : W → ℕ} (he : UnaryFn e) : (fun z => powerField (e z))∈FP := by
  have h := flatMap_range_mem_FP (constFn_mem_FP [false,true]) he.mem_FP
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [false,false]) h) (constFn_mem_FP [true,false]))
  intro z
  simp [powerField,List.flatMap_def]
theorem powerField_exact (e : ℕ) : powerField e=BoundedLaxFieldsFP.field (2^e) := by
  have digits (k : ℕ) : (2^k).bits = List.replicate k false ++ [true] := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ,Nat.mul_comm,Nat.bit0_bits _ (by positivity),ih,List.replicate_succ]; rfl
  simp [BoundedLaxFieldsFP.field,powerField,encodeSymbols,encode,encodeNat,digits,List.map_append,
    List.flatMap_append,List.flatMap_def,symbolBits,List.append_assoc]
end FairDivision.FE.MixedManna.FoldedDyadicParameters
