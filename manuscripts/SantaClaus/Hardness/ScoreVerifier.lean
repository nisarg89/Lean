import SantaClaus.Appendix.SlotWords
import SantaClaus.Hardness.ScanControl

/-! Check the allocation returned by an approximation against the gap threshold. -/
noncomputable section
namespace SantaClaus
open Complexity FairDivision.Optimization UniformLaxProgramFP Capped SlotWords
open scoped Classical

namespace ScoreTest

def record (z : Word) := pack [fieldAt (frameBody z) 0, ratBits 0]
def agents (z : Word) := agentsField (record z)
def goods (z : Word) := goodsField (record z)
def factor (z : Word) := cappedNat (fieldAt (frameBody z) 1) (agents z)
def ownerAt (z : Word) (j : ℕ) := cappedNat (fieldAt (frameRest z) j) (agents z)

def item (w : Word) :=
  let z := pairFst (pairFst w)
  if ownerAt z (ix w) = ix (pairFst w) + 1 then
    valueField (record z) (ix (pairFst w)) (ix w)
  else ratBits 0

def passed (z : Word) : Prop :=
  ∀ i < agents z, ratLE (ratBits 1)
    (ratOp .mul (numeric (factor z)) (sumWords (goods ∘ pairFst) item (child z i)))

theorem passed_fp : FPPred passed := by
  have recFP : record ∈ FP := pairPack_fp (fieldAt_fp frameBody_fp (UnaryFn.const 0))
    (constFn_mem_FP (ratBits 0))
  have hn : UnaryFn agents := field_dimensions_fp.1.comp recFP
  have hm : UnaryFn goods := field_dimensions_fp.2.comp recFP
  have ha : UnaryFn factor := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 1)) hn
  have hf : (fun z => pairFst (pairFst z)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have ho := cappedNat_fp (fieldAt_fp (mem_FP_comp hf frameRest_fp) UnaryFn.index) (hn.comp hf)
  have hv := fieldAt_fp (fieldAt_fp (fieldAt_fp (fieldAt_fp
    (mem_FP_comp hf recFP) (UnaryFn.const 0)) (UnaryFn.const 2))
    UnaryFn.index.lift) UnaryFn.index
  have hi : item ∈ FP := (FPPred.eq ho (UnaryFn.index.lift.add (UnaryFn.const 1))).ite_mem_FP
    hv (constFn_mem_FP (ratBits 0))
  have hs := sumWords_fp (k := goods ∘ pairFst) hm.lift hi
  have h := ratLE_fp (constFn_mem_FP (ratBits 1)) (ratOp_fp .mul (numeric_fp ha.lift) hs)
  apply (FPPred.forall_lt hn h).of_iff
  intro z
  simp only [passed, pairFst_pair, child]

set_option maxHeartbeats 850000 in
theorem exact_test (I : Inst) (A : ℕ) (a : Alloc I) (hA : 1 ≤ A) (ha : A ≤ I.n) :
    passed (frame (pack [encode I, natBits A]) ++ out I a) ↔ 1 / (A : ℚ) ≤ score I a := by
  obtain ⟨h₁,h₂⟩ := frame_split (pack [encode I,natBits A]) (out I a)
  generalize frame (pack [encode I,natBits A]) ++ out I a = z at h₁ h₂ ⊢
  have hrec : record z = queryWord I 0 := by
    rw [record,h₁,fieldAt_pack _ 0 (by simp)]
    rfl
  obtain ⟨hn,hm,_,hv⟩ := access I 0
  have hn' : agents z = I.n := by rw [agents,hrec,hn]
  have hm' : goods z = I.m := by rw [goods,hrec,hm]
  have ha' : factor z = A := by
    rw [factor,h₁,fieldAt_pack _ 1 (by simp),hn']
    exact cappedNat_bits ha
  have howner (j : Fin I.m) : ownerAt z j = (a j).elim 0 (fun k => k.val+1) := by
    rw [ownerAt,h₂,out,fieldAt_tab,hn']
    refine cappedNat_bits ?_
    cases a j with
    | none => exact Nat.zero_le _
    | some k => exact k.isLt
  have hs (i : Fin I.n) : sumWords (goods ∘ pairFst) item (child z i) =
      ratBits (util I a i) := by
    apply sumWords_exact (goods ∘ pairFst) item (child z i) (fun j : Fin I.m => if a j = some i then I.v i j else 0)
    · simpa only [Function.comp_apply,child,pairFst_pair] using hm'
    intro j
    simp only [item,ix,child,pairFst_pair,pairSnd_pair,List.length_replicate,
      howner j,hrec,hv i j]
    cases a j with
    | none => simp
    | some k => by_cases h : k = i <;> simp [h, ← Fin.ext_iff]
  change passed z ↔ _
  rw [passed,hn']
  have test (i : Fin I.n) : ratLE (ratBits 1)
      (ratOp .mul (numeric (factor z)) (sumWords (goods ∘ pairFst) item (child z i))) ↔
      1 / (A : ℚ) ≤ util I a i := by
    rw [hs i,ha',numeric_exact,ratOp_exact,ratLE_exact,div_le_iff₀ (by positivity : (0:ℚ) < A),
      mul_comm (util I a i)]
    rfl
  constructor
  · intro h
    exact (Finset.le_inf'_iff (show (Finset.univ : Finset (Fin I.n)).Nonempty from
      ⟨⟨0,I.hn⟩,by simp⟩) (util I a)).mpr (fun i _ => (test i).mp (h i i.isLt))
  · intro h i hi
    exact (test ⟨i,hi⟩).mpr (h.trans (Finset.inf'_le (util I a) (Finset.mem_univ _)))

end ScoreTest

theorem scoreVerifier :
    ∃ f : Word → Word, f ∈ FP ∧ ∀ (I : Inst) (A : ℕ) (a : Alloc I),
      1 ≤ A → A ≤ I.n → Restricted I → I.n ≤ I.m →
      f (frame (pack [encode I,natBits A]) ++ out I a) = [decide (1 / (A : ℚ) ≤ score I a)] := by
  refine ⟨_,ScoreTest.passed_fp.flag_mem_FP,?_⟩
  intro I A a hA ha _ _
  simp only [decide_eq_decide.mpr (ScoreTest.exact_test I A a hA ha)]

end SantaClaus
