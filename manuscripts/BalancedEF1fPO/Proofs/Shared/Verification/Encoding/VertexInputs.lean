import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexNetwork
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SignedCapacityTest
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedDyadicParameters

/-! Genuine bit-level inputs and scalar reads for a signed-rank network. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.VertexInputs
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open Lax109476.RationalEncoding
abbrev W := List Bool
def input {n m : ℕ} (L H : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ) :=
  pair (FoldedNativeInput.source H eta 0 w v) (pair (List.replicate L true) (block (encodeVector p)))
def base := pairFst
def N (z : W) := FoldedNativeInput.agents (base z)
def M (z : W) := FoldedNativeInput.items (base z)
def high (z : W) := FoldedNativeInput.depth (base z)
def low (z : W) := (pairFst (pairSnd z)).length
def bonus (z : W) := FoldedNativeInput.radius (base z)
noncomputable def weight (z : W) (i : ℕ) := FoldedNativeInput.wAt (fun _ => base z) (fun _ => i) []
noncomputable def val (z : W) (i g : ℕ) := FoldedNativeInput.vAt (fun _ => base z) (fun _ => i) (fun _ => g) []
noncomputable def price (z : W) (g : ℕ) :=
  RationalWordInputsFP.readAt (fun _ => 3*g) (fun _ => pairSnd (pairSnd z)) []
noncomputable def positive (z : W) (g : ℕ) := SignedCapacityTest.nonnegative (price z g)
noncomputable def signIndex (z : W) (g : ℕ) : ℕ := by classical exact if positive z g then 0 else 1
noncomputable def absPrice (z : W) (g : ℕ) :=
  if signIndex z g=0 then price z g else run .sub (rat 0) (price z g)
def big (e : ℕ) := BoundedLaxFieldsFP.field 0 ++ FoldedDyadicParameters.powerField e ++ BoundedLaxFieldsFP.field 1

theorem dimensions : UnaryFn N ∧ UnaryFn M ∧ UnaryFn high ∧ UnaryFn low ∧ bonus∈FP := by
  have root : base∈FP:=Cobham.fstBlock_mem_FP
  exact ⟨FoldedNativeInput.dimensions.1.comp root,FoldedNativeInput.dimensions.2.1.comp root,
    FoldedNativeInput.dimensions.2.2.comp root,UnaryFn.length (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP),
    mem_FP_comp root FoldedNativeInput.coordinates.1⟩
theorem reads {q : W→W} {i g : W→ℕ} (hq : q∈FP) (hi : UnaryFn i) (hg : UnaryFn g) :
    (fun z => weight (q z) (i z))∈FP ∧ (fun z => val (q z) (i z) (g z))∈FP ∧
    (fun z => price (q z) (g z))∈FP ∧ UnaryFn (fun z => signIndex (q z) (g z)) ∧
    (fun z => absPrice (q z) (g z))∈FP := by
  classical
  let raw:=fun z => base (q z)
  have hr : raw∈FP:=mem_FP_comp hq Cobham.fstBlock_mem_FP
  have hp : (fun z => price (q z) (g z))∈FP := RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul hg)
    (mem_FP_comp (mem_FP_comp hq Cobham.sndBlock_mem_FP) Cobham.sndBlock_mem_FP)
  have pos : FPPred (fun z => positive (q z) (g z)) :=
    FPWordPredicates.wordEq (mem_FP_comp hp (NaturalWordFrame.source_mem_FP [.emitWord (.cell 0)])) (constFn_mem_FP _)
  have si : UnaryFn (fun z => signIndex (q z) (g z)) := UnaryFn.ite pos (UnaryFn.const 0) (UnaryFn.const 1)
  exact ⟨FoldedNativeInput.w_fp (original:=raw) hr hi,FoldedNativeInput.v_fp (original:=raw) hr hi hg,hp,si,
    (FPPred.eq si (UnaryFn.const 0)).ite_mem_FP hp (run_mem_FP .sub (constFn_mem_FP _) hp)⟩
theorem on_input {n m : ℕ} (L H : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ) :
    let z:=input L H v w p eta
    N z=n ∧ M z=m ∧ high z=H ∧ low z=L ∧ bonus z=rat eta ∧ (∀ i : Fin n, weight z i=rat (w i)) ∧
    (∀ (i : Fin n) (g : Fin m), val z i g=rat (v i g)) ∧ (∀ g : Fin m,price z g=rat (p g)) ∧
    (∀ g : Fin m,signIndex z g=(VertexNetwork.side p g).val) ∧ (∀ g : Fin m,absPrice z g=rat |p g|) := by
  let z:=input L H v w p eta
  have root : base z=FoldedNativeInput.source H eta 0 w v := by simp [base,z,input]
  have pr (g : Fin m) : price z g=rat (p g) := by
    apply RationalWordInputsFP.readAt_agrees [] (encodeVector p) (p g) (3*g.val)
    · simp [z,input]
    · rfl
    · rw [Lax109476Proofs.WordDecoding.encodeVector_length]; omega
    · exact FixedBlockWordSlices.vector_slice p g
  have ps (g : Fin m) : positive z g ↔ 0≤p g := by rw [positive,pr,SignedCapacityTest.nonnegative_rat]
  have si (g : Fin m) : signIndex z g=(VertexNetwork.side p g).val := by
    by_cases h : 0≤p g <;> simp [signIndex,VertexNetwork.side,spernerPriceSign,h,ps]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,pr,si,?_⟩
  · simp [z,input,N,base,FoldedNativeInput.agents,FoldedNativeInput.source]
  · simp [z,input,M,base,FoldedNativeInput.agents,FoldedNativeInput.items,FoldedNativeInput.tail,FoldedNativeInput.source]
  · simp [z,input,high,base,FoldedNativeInput.agents,FoldedNativeInput.items,FoldedNativeInput.depth,FoldedNativeInput.tail,FoldedNativeInput.source]
  · simp [z,input,low]
  · simp [z,input,bonus,base,FoldedNativeInput.radius,FoldedNativeInput.payload,FoldedNativeInput.tail,FoldedNativeInput.source]
  · intro i
    apply FoldedNativeInput.w_correct H eta 0 w v _ _ [] i root rfl
  · intro i g
    apply FoldedNativeInput.v_correct H eta 0 w v _ _ _ [] i g root rfl rfl
  · intro g
    change absPrice z g=rat |p g|
    rw [absPrice,si,pr]
    by_cases h : 0≤p g
    · simp [VertexNetwork.side,spernerPriceSign,h,abs_of_nonneg h]
    · simp [VertexNetwork.side,spernerPriceSign,h,abs_of_neg (lt_of_not_ge h),run_rat,Op.eval]
theorem big_fp {e : W→ℕ} (he : UnaryFn e) : (fun z => big (e z))∈FP := by
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP _) (FoldedDyadicParameters.powerField_fp he)) (constFn_mem_FP _)
theorem big_exact (e : ℕ) : big e=rat ((2:ℚ)^e) := by
  rw [big,FoldedDyadicParameters.powerField_exact]
  change FoldedWordLinear.natRat (2^e)=_
  rw [FoldedWordLinear.nat_word]
  push_cast
  rfl
end FairDivision.FE.MixedManna.Interval.VertexInputs
