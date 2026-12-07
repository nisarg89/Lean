import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Relation
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.KuhnPointerAgreement
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.KuhnCandidateWords
import Algorithms.Complexity.Kuhn.CircuitWitnesses.KuhnTopWitness
import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairCoreFP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputValidationProvider

/-! Reuse the checked variable-dimensional Kuhn circuit and decode the first vertex of its returned cell. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace FairDivision.FE.MixedManna.DivisibleMembership

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open RationalWordOpsFP UniformLaxProgramFP CRNT.Analysis.SpernerN SpernerND
open GameTheory.Complexity.Backend
open FairDivision.FE.Hardness

structure GridOracle where
  frame : Word → Word
  label : Word → Word
  recoverAtVertex : Word → Word
  frame_fp : frame ∈ FP
  label_fp : label ∈ FP
  recoverAtVertex_fp : recoverAtVertex ∈ FP
  specification : ∀ {n m : ℕ} (_hn : 0 < n) (_hm : 0 < m) (v : Fin n → Fin m → ℚ),
    ∃ (d q : ℕ) (top : SpernerColoring (d + 1) q),
      0 < q ∧ frame (rationalInstanceBits v) = KuhnMeshFrame.pack (rationalInstanceBits v) (d + 1) q ∧
      (∀ p : Pt (d + 1) q,
        (label (pair (rationalInstanceBits v) (block (List.ofFn p.1)))).length =
          (top.color p).val) ∧
      ∀ c : Cell (d + 1) q, isPanchromatic top.color c.simplexVerts →
        ∃ x : Fin n → Fin m → ℚ,
          recoverAtVertex (pair (rationalInstanceBits v) (block (List.ofFn (c.vertex 0).1))) =
            rationalInstanceBits x ∧ isSolution v x

theorem validInstance_pred : FPPred validInstance := by
  apply SpernerPublicInputValidation.valid_pred.of_iff
  intro input
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    exact ⟨a.n, a.m, a.values, a.positive,
      (SpernerPublicAllocationRelation.decode_some_source ha).symm⟩
  · rintro ⟨n, m, v, hn, rfl⟩
    let a : SpernerPublicAllocationRelation.Instance := ⟨n, m, hn, v⟩
    change (SpernerPublicAllocationRelation.decode (SpernerPublicAllocationRelation.source a)).isSome
    simp

def emptyItemsWord (z : Word) : Prop :=
  PublicNaturalFieldFP.body (PublicNaturalFieldFP.skip z) = []

private theorem emptyItems_pred : FPPred emptyItemsWord :=
  FPWordPredicates.wordEq
    (mem_FP_comp PublicNaturalFieldFP.skip_mem_FP PublicNaturalFieldFP.body_mem_FP)
    (constFn_mem_FP [])

theorem emptyItemsWord_on_table {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    emptyItemsWord (rationalInstanceBits v) ↔ m = 0 := by
  simp only [emptyItemsWord, rationalInstanceBits, List.append_assoc,
    PublicNaturalFieldFP.skip_encoded, PublicNaturalFieldFP.body_encoded]
  constructor
  · intro h
    apply Nat.size_eq_zero.mp
    rw [← encodeNat_length, h]
    rfl
  · rintro rfl
    rfl

private noncomputable def graphPointers (oracle : GridOracle) : FPWordPointerPair :=
  KuhnPointerAgreement.pointers KuhnCandidateWords.attempt oracle.label oracle.label_fp

private noncomputable def graphSource (oracle : GridOracle) : Word → Word :=
  KuhnCircuitWitness.circuit (graphPointers oracle) ∘ oracle.frame

private noncomputable def firstVertex (oracle : GridOracle) (z : Word) : Word :=
  KuhnVertexWords.vertex (pair
    (pair (oracle.frame (pairFst z)) (kuhnFlipSourceBit (pairSnd z))) [])

private noncomputable def decodeGraphAnswer (oracle : GridOracle) (z : Word) : Word := by
  classical
  exact if validInstance (pairFst z) then
    if emptyItemsWord (pairFst z) then pairFst z
    else oracle.recoverAtVertex (pair (pairFst z) (firstVertex oracle z))
  else []

private theorem paired_first_fp {f g r : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) (hr : r ∈ FP) :
    (fun z => r (pair (pair (f (pairFst z)) (g (pairSnd z))) ([] : Word))) ∈ FP :=
  mem_FP_comp
    (mem_FP_pair
      (mem_FP_pair (mem_FP_comp Cobham.fstBlock_mem_FP hf) (mem_FP_comp Cobham.sndBlock_mem_FP hg))
      (constFn_mem_FP ([] : Word))) hr

private theorem firstVertex_fp (oracle : GridOracle) : firstVertex oracle ∈ FP := by
  unfold firstVertex
  exact paired_first_fp oracle.frame_fp kuhnFlipSourceBit_mem_FP KuhnVertexWords.vertex_fp

private theorem decodeGraphAnswer_fp (oracle : GridOracle) : decodeGraphAnswer oracle ∈ FP := by
  classical
  have hrec := mem_FP_comp (mem_FP_pair Cobham.fstBlock_mem_FP (firstVertex_fp oracle))
    oracle.recoverAtVertex_fp
  exact (validInstance_pred.comp Cobham.fstBlock_mem_FP).ite_mem_FP
    ((emptyItems_pred.comp Cobham.fstBlock_mem_FP).ite_mem_FP Cobham.fstBlock_mem_FP hrec)
    (constFn_mem_FP [])

private theorem nonempty_case (oracle : GridOracle) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ) (answer : Word)
    (ha : rawEndOfLineRelation (graphSource oracle (rationalInstanceBits v)) answer) :
    ∃ x : Fin n → Fin m → ℚ,
      oracle.recoverAtVertex (pair (rationalInstanceBits v)
        (firstVertex oracle (pair (rationalInstanceBits v) answer))) = rationalInstanceBits x ∧
      isSolution v x := by
  obtain ⟨d, q, top, hq, hframe, hlabels, hrecover⟩ := oracle.specification hn hm v
  let input := rationalInstanceBits v
  let frame := KuhnMeshFrame.pack input (d + 1) q
  have ha' : rawEndOfLineRelation (KuhnCircuitWitness.circuit (graphPointers oracle) frame) answer :=
    by simpa only [graphSource, Function.comp_apply, hframe, frame, input] using ha
  have hwidth' : ((graphPointers oracle).ruler frame).length = kuhnNestedWordBits (d + 1) q := by
    simp [graphPointers, KuhnPointerAgreement.pointers, frame]
  have hptr (word : Word) (hlen : word.length = kuhnNestedWordBits (d + 1) q) :
      (graphPointers oracle).predecessor frame word =
        (kuhnNestedColoringFromTop top).predecessorListSpec word ∧
      (graphPointers oracle).successor frame word =
        (kuhnNestedColoringFromTop top).successorListSpec word :=
    KuhnPointerAgreement.agrees KuhnCandidateWords.attempt oracle.label oracle.label_fp input top
      hlabels word hlen
  obtain ⟨c, hflip, hpan⟩ := KuhnTopWitness.returned top hq (graphPointers oracle) frame answer
    hwidth' (fun word hlen => (hptr word hlen).1) (fun word hlen => (hptr word hlen).2) ha'
  have hverts : firstVertex oracle (pair input answer) = block (List.ofFn (c.vertex 0).1) := by
    simp only [firstVertex, pairFst_pair, pairSnd_pair, input, hframe, ← hflip]
    simpa only [child, Fin.val_zero, List.replicate_zero] using KuhnTopWitness.reads input c 0
  rw [hverts]
  exact hrecover c hpan

theorem bounds_of_raw_reduction {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    ∃ cap : Polynomial ℕ, (∀ length, length ≤ cap.eval length) ∧
      ∀ input answer, rawEndOfLineRelation (f input) answer →
        (g (pair input answer)).length ≤ cap.eval input.length := by
  obtain ⟨p, hp⟩ := Cobham.output_length_poly_of_mem_FP hf
  obtain ⟨q, hq⟩ := Cobham.output_length_poly_of_mem_FP hg
  let t : Polynomial ℕ := Polynomial.X + Polynomial.X + p + 2
  let cap : Polynomial ℕ := Polynomial.X + q.comp t
  refine ⟨cap, fun L => ?_, fun input answer h => ?_⟩
  · simp [cap]
  · have hraw : answer.length ≤ (f input).length := by
      rcases h with ⟨_, hlen, _⟩ | ⟨_, rfl⟩
      · rw [hlen]
        exact endOfLineWidth_le_length _
      · exact Nat.zero_le _
    have hlen := hraw.trans (hp input)
    have hpair : (pair input answer).length ≤ t.eval input.length := by
      simp only [pair_length, t, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    have hout := (hq (pair input answer)).trans (Complexity.polynomial_eval_mono_nat q hpair)
    exact hout.trans (by simp [cap])

theorem bounded_divisible_reduction_of_grid (oracle : GridOracle) :
    ∃ cap : Polynomial ℕ, (∀ length, length ≤ cap.eval length) ∧
      Nonempty (SearchReduction (balancedDivisibleRelationWith cap.eval) rawEndOfLineRelation) := by
  classical
  have hinst : graphSource oracle ∈ FP :=
    mem_FP_comp oracle.frame_fp (KuhnCircuitWitness.circuit_fp (graphPointers oracle))
  obtain ⟨cap, hcap, hlength⟩ := bounds_of_raw_reduction hinst (decodeGraphAnswer_fp oracle)
  refine ⟨cap, hcap, ⟨{
    instanceMap := graphSource oracle
    instanceMap_mem_FP := hinst
    decode := fun v => decodeGraphAnswer oracle (pair (v 0) (v 1))
    decode_mem_FPn := PublicAnswerPairFP.paired_mem_FPn (decodeGraphAnswer_fp oracle)
    sound := ?_ }⟩⟩
  intro x y h
  change balancedDivisibleRelationWith cap.eval x (decodeGraphAnswer oracle (pair x y))
  have hout := hlength x y h
  by_cases hv : validInstance x
  · obtain ⟨n, m, v, hn, rfl⟩ := hv
    have hValid : validInstance (rationalInstanceBits v) := ⟨n, m, v, hn, rfl⟩
    by_cases hm : m = 0
    · subst m
      simpa only [decodeGraphAnswer, pairFst_pair, ite_eq_left hValid,
        ite_eq_left ((emptyItemsWord_on_table v).mpr rfl)] using
          relation_empty_items_with cap.eval hcap hn v
    · have hout_eq : decodeGraphAnswer oracle (pair (rationalInstanceBits v) y) =
          oracle.recoverAtVertex (pair (rationalInstanceBits v)
            (firstVertex oracle (pair (rationalInstanceBits v) y))) := by
        simp only [decodeGraphAnswer, pairFst_pair, ite_eq_left hValid,
          ite_eq_right (mt (emptyItemsWord_on_table v).mp hm)]
      obtain ⟨a, ha, hfair⟩ := nonempty_case oracle hn (Nat.pos_of_ne_zero hm) v y h
      exact (relation_on_table_with cap.eval hn v _).mpr ⟨a, hout_eq.trans ha, hfair, hout⟩
  · apply (Optimization.PromiseTotalization.on_invalid hv).mpr
    simp [decodeGraphAnswer, hv]

end FairDivision.FE.MixedManna.DivisibleMembership
