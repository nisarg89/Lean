import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHardnessPrograms
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentCopyCountFP
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.NormalizedSourceFromExistingInputAgreement
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnPublicFPCodecs
import ArithmeticPrograms.WordPrograms.UniformBoundedLoop

/-!
# The literal public unary-owner stream to copied-owner numbers

The original source has n items; the supplied allocation answer has n*Q
fields. Therefore the existing full native owner validator cannot be applied
with that original source. This worker needs no acceptance test: it visits
exactly n*Q unary fields, reads their leading-true lengths, and emits the
existing grouped natural-word packet. Agreement is required for every
canonical allocation; malformed words have arbitrary total FP behavior.

All readers, symbol emitters and loop compilers below are existing services.
There is no value-table parser or LP/recovery import. The public owner codec
remains allocationBits, with one true^owner ++ [false] field per physical item.
-/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness.OwnerStream

open FairDivision FairDivision.FE Complexity FairDivision.Optimization
open SpernerPublicInputValidation Hardness.PublicNaturalFieldFP
open SpernerKuhnPublicFPCodecs BooleanWordCodecsTM2 Lax759944.BinaryWordEncoding

abbrev Word := List Bool

/-- On pair(pair(original,answer),index), retain the answer alone. -/
def answer (z : Word) : Word :=
  _root_.Complexity.pairSnd (_root_.Complexity.pairFst z)

theorem answer_mem_FP : answer ∈ FP :=
  mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP

/-- Skip one unary owner field using the existing leading-true header
operation, not the binary natural-field skip operation. -/
def suffix (z : Word) : Word :=
  UniformBoundedLoop.run afterHeader answer
    (fun w => (_root_.Complexity.pairSnd w).length) (fun w => (answer w).length) z

theorem suffix_mem_FP : suffix ∈ FP :=
  UniformBoundedLoop.run_mem_FP afterHeader_mem_FP answer_mem_FP UnaryFn.index
    (UnaryFn.length answer_mem_FP)

theorem suffix_eq (z : Word) :
    suffix z = afterHeader^[(_root_.Complexity.pairSnd z).length] (answer z) := by
  have hLength : ∀ j : ℕ,
      (afterHeader^[j] (answer z)).length ≤ (answer z).length := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (by simp [afterHeader] :
          (afterHeader (afterHeader^[j] (answer z))).length ≤
            (afterHeader^[j] (answer z)).length).trans ih
  apply UniformBoundedLoop.run_exact
  intro j _
  exact hLength j

/-- Emit one owner as the existing binary natural-symbol word. -/
def field (z : Word) : Word := numberCode (header (suffix z))

theorem field_mem_FP : field ∈ FP :=
  numberCode_mem_FP (header_unary.comp suffix_mem_FP)

/-- The body visits exactly the number of literal copied items, n*Q. -/
def fields (f : Polynomial ℚ) (z : Word) : Word :=
  (List.range (agents (_root_.Complexity.pairFst z) *
    copies f (agents (_root_.Complexity.pairFst z)))).flatMap fun k =>
      field (_root_.Complexity.pair z (List.replicate k true))

theorem fields_mem_FP (f : Polynomial ℚ)
    (hCopies : UnaryFn (fun input => copies f (agents input))) : fields f ∈ FP := by
  have hN := agents_unary.comp Cobham.fstBlock_mem_FP
  have hQ := hCopies.comp Cobham.fstBlock_mem_FP
  apply mem_FP_of_eq (flatMap_range_mem_FP field_mem_FP (hN.mul hQ).mem_FP)
  intro z
  simp only [fields, List.length_replicate]

/-- The exact existing countPacket header followed by its actual owners. -/
def ownerParser (f : Polynomial ℚ) (z : Word) : Word :=
  numberCode (agents (_root_.Complexity.pairFst z)) ++
    numberCode (copies f (agents (_root_.Complexity.pairFst z))) ++ fields f z

theorem ownerParser_mem_FP (f : Polynomial ℚ)
    (hCopies : UnaryFn (fun input => copies f (agents input))) : ownerParser f ∈ FP := by
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP
      (numberCode_mem_FP (agents_unary.comp Cobham.fstBlock_mem_FP))
      (numberCode_mem_FP (hCopies.comp Cobham.fstBlock_mem_FP)))
    (fields_mem_FP f hCopies))
  intro z
  simp only [ownerParser, List.append_assoc]

/-- This spelling is only an expansion used in the canonical owner proof. -/
private def unaryFields (xs : List ℕ) : Word :=
  xs.flatMap (fun i => List.replicate i true ++ [false])

private theorem allocation_fields {n m : ℕ} (A : Allocation n m) :
    allocationBits A = unaryFields (rationalParetoOwnerWords A) := by
  unfold allocationBits unaryFields rationalParetoOwnerWords
  rw [List.flatMap, List.map_ofFn]
  rfl

private theorem fields_value (xs : List ℕ) (k : ℕ) (hk : k < xs.length) :
    header (afterHeader^[k] (unaryFields xs)) = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
      have hHead : header (unaryFields (a :: xs)) = a := by
        simpa only [unaryFields, List.flatMap_cons, List.append_assoc,
          List.singleton_append] using header_replicate a (unaryFields xs)
      cases k with
      | zero => simpa only [Function.iterate_zero_apply, List.getElem_cons_zero] using hHead
      | succ k =>
          have hSkip : afterHeader (unaryFields (a :: xs)) = unaryFields xs := by
            unfold afterHeader
            rw [hHead]
            simp [unaryFields, List.drop_append]
          rw [Function.iterate_succ_apply, hSkip]
          exact ih k (Nat.lt_of_succ_lt_succ hk)

/-- The raw owner value used by the direct histogram. This exposes the
existing local field proof, with no source-dimension or quota premise. -/
theorem header_on_owner {n m : ℕ} (A : Allocation n m) (input : Word) (g : Fin m) :
    header (suffix (_root_.Complexity.pair
      (_root_.Complexity.pair input (allocationBits A)) (List.replicate g.val true))) =
      (A g).val := by
  have hValue : header (afterHeader^[g.val] (allocationBits A)) = (A g).val := by
    rw [allocation_fields]
    have hk : g.val < (rationalParetoOwnerWords A).length := by
      simpa only [rationalParetoOwnerWords_length] using g.isLt
    simpa only [rationalParetoOwnerWords, List.getElem_ofFn] using
      fields_value (rationalParetoOwnerWords A) g.val hk
  rw [suffix_eq]
  simp only [answer, _root_.Complexity.pairFst_pair, _root_.Complexity.pairSnd_pair,
    List.length_replicate]
  exact hValue

/-- The old field interface is just the existing number emitter applied to
the raw value; the scanner and all public output words are unchanged. -/
theorem field_on_owner {n m : ℕ} (A : Allocation n m) (input : Word) (g : Fin m) :
    field (_root_.Complexity.pair
      (_root_.Complexity.pair input (allocationBits A)) (List.replicate g.val true)) =
      numberCode (A g).val := by
  exact congrArg numberCode (header_on_owner A input g)

/-- Existing one-number codes concatenate to the existing natural-list code. -/
theorem numberCodes_eq (xs : List ℕ) :
    xs.flatMap numberCode = encodeSymbols (encode xs) := by
  have hNumber : numberCode = (fun x => encodeSymbols (encode [x])) :=
    funext numberCode_eq
  rw [hNumber]
  simp only [encode, encodeSymbols, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatMap_assoc]

/-- Every actual owner allocation gives exactly the literal n,Q,owners
packet required by the replication decoder, including the Q=0 edge case. -/
theorem ownerParser_on_code (f : Polynomial ℚ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (A : Allocation n (n * copies f n)) :
    ownerParser f (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) =
      countPacket A := by
  have hN := (NativeTableInputAgreement.agents_items_on_table hn hn u).1
  have hFields :
      fields f (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) =
        (rationalParetoOwnerWords A).flatMap numberCode := by
    unfold fields
    simp only [_root_.Complexity.pairFst_pair, hN]
    have hRange : List.range (n * copies f n) =
        (List.finRange (n * copies f n)).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hRange, List.flatMap_map]
    simp only [field_on_owner]
    rw [rationalParetoOwnerWords, List.ofFn_eq_map, List.flatMap_map]
  unfold ownerParser
  rw [hFields]
  simp only [_root_.Complexity.pairFst_pair, hN]
  calc
    _ = ([n, copies f n] ++ rationalParetoOwnerWords A).flatMap numberCode := by simp
    _ = countPacket A := numberCodes_eq _

/-- The active linear source polynomial supplies the actual unary copy
count, so this is an implemented total FP owner worker without a count child. -/
theorem linear_ownerParser_mem_FP (c : ℚ) (hc : 0 ≤ c) :
    ownerParser (Polynomial.X + Polynomial.C c) ∈ FP :=
  ownerParser_mem_FP _ (CopyCount.copies_linear_unary c hc agents_unary)

end FEBlueprint.CurrentExactHardness.OwnerStream

#print axioms FEBlueprint.CurrentExactHardness.OwnerStream.ownerParser_on_code
#print axioms FEBlueprint.CurrentExactHardness.OwnerStream.linear_ownerParser_mem_FP
