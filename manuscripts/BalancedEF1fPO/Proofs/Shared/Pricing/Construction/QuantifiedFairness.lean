import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerDirectFairnessScalarTM2
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP

/-! Actual direct allocation fairness tests through four bounded Cobham quantifiers. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace FairDivision.FE.MixedManna.QuantifiedFairness
open FairDivision FairDivision.Optimization SpernerDirectFairness Lax759944.BinaryWordEncoding
open Complexity Complexity.Tactic.PolyTime BoundedLaxFieldsFP BooleanWordCodecsTM2

abbrev Input := {a : SpernerDirectFairness.Input // 0<a.m}
abbrev W := List Bool
def source : ℕ → W → W
  | 0,z => z
  | d+1,z => source d (pairFst z)
def index (d : ℕ) (z : W) := (pairSnd (source d z)).length
def bind (z : W) (v : ℕ) := pair z (List.replicate v true)

def request (mode : Fin 2) (z : W) := field mode.val ++ field (index 3 z) ++ field (index 2 z) ++
  field (index 1 z) ++ field (index 0 z) ++ source 4 z

noncomputable def scalar := FiniteNaturalWordFP.bitsRun (Classical.choice SpernerDirectFairnessScalarTM2.finitePolytime)
noncomputable def modePass (mode : Fin 2) (z : W) : Prop :=
  ∀ i < get 0 z, ∀ j < get 0 (source 1 (bind z i)),
    ∃ h < get 1 (source 2 (bind (bind z i) j))+1, ∃ g < get 1 (source 3 (bind (bind (bind z i) j) h))+1,
      (scalar (request mode (bind (bind (bind (bind z i) j) h) g))).getD 0 false=true

noncomputable def bits (z : W) : W := by
  classical
  exact [decide (modePass 0 z ∧ (get 0 z ∣ get 1 z → modePass 1 z))]

private theorem source_fp (d : ℕ) : source d ∈ FP := by
  induction d with
  | zero => exact id_mem_FP
  | succ d ih => exact mem_FP_comp Cobham.fstBlock_mem_FP ih

private theorem index_unary (d : ℕ) : UnaryFn (index d) :=
  UnaryFn.length (mem_FP_comp (source_fp d) Cobham.sndBlock_mem_FP)

private theorem request_fp (mode : Fin 2) : request mode ∈ FP := by
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP (field mode.val))
      (field_fp (index_unary 3))) (field_fp (index_unary 2))) (field_fp (index_unary 1)))
      (field_fp (index_unary 0))) (source_fp 4)

private theorem dimensions (a : Input) :
    get 0 (encodeSymbols (encode (words a.1)))=a.1.n ∧ get 1 (encodeSymbols (encode (words a.1)))=a.1.m := by
  have hn := Nat.le_mul_of_pos_right a.1.n a.2
  have hm := Nat.le_mul_of_pos_left a.1.m a.1.positive
  have hnm : a.1.n*a.1.m ≤ (words a.1).length := by
    simp only [words,List.length_append,List.length_cons,List.length_nil,List.length_ofFn,
      Lax109476Proofs.WordDecoding.encodeRows_length,Nat.mul_assoc]
    omega
  have hlen := Lax109476Proofs.WordSolverSize.length_le_bitSize (words a.1)
  have bound : a.1.n*a.1.m ≤ (encodeSymbols (encode (words a.1))).length := by
    rw [encodeSymbols_length]
    change a.1.n*a.1.m ≤ 2*bitSize (words a.1)
    omega
  have zn : (words a.1).getD 0 0=a.1.n := rfl
  have zm : (words a.1).getD 1 0=a.1.m := rfl
  exact ⟨(get_agrees 0 _ (zn ▸ hn.trans bound)).trans zn,(get_agrees 1 _ (zm ▸ hm.trans bound)).trans zm⟩

theorem mode_pred (mode : Fin 2) : FPPred (modePass mode) := by
  classical
  have leaf := FPPred.getBit (mem_FP_comp (request_fp mode) (FiniteNaturalWordFP.bitsRun_mem_FP
      (Classical.choice SpernerDirectFairnessScalarTM2.finitePolytime))) (UnaryFn.const 0)
  have inner := FPPred.exists_lt (((get_unary 1).comp (source_fp 3)).add (UnaryFn.const 1)) leaf
  have both := FPPred.exists_lt (((get_unary 1).comp (source_fp 2)).add (UnaryFn.const 1)) inner
  exact FPPred.forall_lt (get_unary 0) (FPPred.forall_lt ((get_unary 0).comp (source_fp 1)) both)

theorem bits_mem_FP : bits ∈ FP := by
  classical
  have modtest := FPPred.eq ((get_unary 1).mod (get_unary 0)) (UnaryFn.const 0)
  have hd : FPPred (fun z => get 0 z ∣ get 1 z) := modtest.of_iff fun _ => Nat.dvd_iff_mod_eq_zero.symm
  have full := (mode_pred 0).and (hd.not.or (mode_pred 1))
  have f : FPPred (fun z => modePass 0 z ∧ (get 0 z ∣ get 1 z → modePass 1 z)) :=
    full.of_iff fun z => and_congr_right fun _ => or_iff_not_imp_left.trans (by
      exact ⟨fun h hd => h (not_not.mpr hd), fun h hd => h (not_not.mp hd)⟩)
  exact f.flag_mem_FP

theorem mode_on_input (mode : Fin 2) (a : Input) :
    modePass mode (encodeSymbols (encode (words a.1))) ↔
    ∀ i j : Fin a.1.n, ∃ h g : Deletion a.1, valid a.1 mode i j h g ∧ 0 ≤ score a.1 mode i j h g := by
  let z := encodeSymbols (encode (words a.1))
  have ⟨hn,hm⟩ := dimensions a
  have comp (i j : Fin a.1.n) (h g : Deletion a.1) :
      (scalar (request mode (bind (bind (bind (bind z i.val) j.val) h.val) g.val))).getD 0 false=true ↔
        valid a.1 mode i j h g ∧ 0 ≤ score a.1 mode i j h g := by
    let c : Case := ⟨a.1,mode,i,j,h,g⟩
    have eq : request mode (bind (bind (bind (bind z i.val) j.val) h.val) g.val) =
        encodeSymbols (encode (caseWords c)) := by
      simp [request,index,source,bind,z,caseWords,c,field,encode,encodeSymbols,List.flatMap_append,List.append_assoc]
    rw [eq]
    have hbits := FiniteNaturalWordFP.bitsRun_agreement (Classical.choice SpernerDirectFairnessScalarTM2.finitePolytime)
      c [SpernerDirectFairness.accepted c] (by cases e : SpernerDirectFairness.accepted c <;> simp [naturalBits])
    change ((FiniteNaturalWordFP.bitsRun _ _) : List Bool).getD 0 false=true ↔ _
    rw [hbits]
    simp [SpernerDirectFairness.accepted,c]
  unfold modePass
  simp only [source,bind,pairFst_pair,hn,hm]
  constructor
  · intro H i j
    obtain ⟨h,hh,g,hg,ok⟩ := H i.val i.isLt j.val j.isLt
    exact ⟨⟨h,hh⟩,⟨g,hg⟩,(comp i j ⟨h,hh⟩ ⟨g,hg⟩).mp ok⟩
  · intro H i hi j hj
    obtain ⟨h,g,ok⟩ := H ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨h.val,h.isLt,g.val,g.isLt,(comp ⟨i,hi⟩ ⟨j,hj⟩ h g).mpr ok⟩

theorem bits_correct (a : Input) :
    bits (encodeSymbols (encode (words a.1))) = [true] ↔
    IsEF11 (additiveAsBundleValue (fun i g => (a.1.values i g : ℝ))) a.1.allocation ∧
    (a.1.n ∣ a.1.m → IsSwapEF (fun i g => (a.1.values i g : ℝ)) a.1.allocation) := by
  classical
  have ⟨hn,hm⟩ := dimensions a
  simp only [bits,List.cons.injEq,and_true,decide_eq_true_eq,hn,hm,
    mode_on_input,SpernerDirectFairness.ef11_iff,SpernerDirectFairness.swap_iff]

end FairDivision.FE.MixedManna.QuantifiedFairness
