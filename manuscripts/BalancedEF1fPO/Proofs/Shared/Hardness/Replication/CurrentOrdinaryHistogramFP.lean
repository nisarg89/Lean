import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentOwnerStreamFP
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHistogramArithmeticFP
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentTableCodecWriter
import Mathlib.Algebra.BigOperators.Fin

/-!
# The actual ordinary-owner histogram and count/Q decoder

For each row-major (agent, original-good) entry, scan the Q literal copy
positions in the ordinary public unary owner answer and count equal owners.
Reduce that count/Q with the passed bounded canonical-arithmetic service,
emit the EXISTING grouped rational-table packet, then call the existing
ordinary table writer. No packet is read back, no source validity test is
needed, and no balance/fairness/quota premise is used in the agreement.

All loops are the existing UnaryFn.sum and flatMap_range_mem_FP compilers.
The polynomial copy-count bound is supplied by the actual fixed linear
source tolerance in the final theorem. Arbitrary malformed words have the
same total bounded-loop fallback as the reused owner scanner and writer.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.CurrentExactHardness.OrdinaryHistogram

open FairDivision FairDivision.FE Complexity FairDivision.Optimization
open SpernerPublicInputValidation Hardness.PublicNaturalFieldFP
open SpernerKuhnPublicFPCodecs BooleanWordCodecsTM2 Lax759944.BinaryWordEncoding
open Hardness SpernerExactToIntegralHardness

abbrev Word := List Bool

namespace ByQuota

/-- z is the ordinary source/answer pair. -/
def dimension (z : Word) : ℕ := agents (_root_.Complexity.pairFst z)
def quota (copyQuota : ℕ → ℕ) (z : Word) : ℕ := copyQuota (dimension z)

theorem dimension_unary : UnaryFn dimension :=
  agents_unary.comp Cobham.fstBlock_mem_FP

theorem quota_unary (copyQuota : ℕ → ℕ)
    (hCopies : UnaryFn (fun input => copyQuota (agents input))) : UnaryFn (quota copyQuota) :=
  hCopies.comp Cobham.fstBlock_mem_FP

/-- A cell request is pair(z,unary flat-index), using the SAME existing
row-major product-index order as fixedAgentFlatRationalValues. -/
def row (request : Word) : ℕ :=
  (_root_.Complexity.pairSnd request).length / dimension (_root_.Complexity.pairFst request)
def good (request : Word) : ℕ :=
  (_root_.Complexity.pairSnd request).length % dimension (_root_.Complexity.pairFst request)

theorem row_unary : UnaryFn row := UnaryFn.index.div dimension_unary.lift
theorem good_unary : UnaryFn good := UnaryFn.index.mod dimension_unary.lift

/-- A copy-loop request is pair(cell-request,unary c). Select exactly the
physical item good*Q+c in the ordinary answer. -/
def probe (copyQuota : ℕ → ℕ) (w : Word) : Word :=
  let request := _root_.Complexity.pairFst w
  _root_.Complexity.pair (_root_.Complexity.pairFst request)
    (List.replicate (good request * quota copyQuota (_root_.Complexity.pairFst request) +
      (_root_.Complexity.pairSnd w).length) true)

theorem probe_mem_FP (copyQuota : ℕ → ℕ)
    (hCopies : UnaryFn (fun input => copyQuota (agents input))) : probe copyQuota ∈ FP := by
  have hBase : (fun w : Word =>
      _root_.Complexity.pairFst (_root_.Complexity.pairFst w)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hIndex := (good_unary.lift.mul (quota_unary copyQuota hCopies).lift.lift).add UnaryFn.index
  exact Cobham.pairFn_mem_FP hBase hIndex.mem_FP

/-- Literal copy histogram: one equality comparison for each c<Q. -/
def count (copyQuota : ℕ → ℕ) (request : Word) : ℕ :=
  ∑ c ∈ Finset.range (quota copyQuota (_root_.Complexity.pairFst request)),
    if header (OwnerStream.suffix (probe copyQuota
      (_root_.Complexity.pair request (List.replicate c true)))) = row request
    then 1 else 0

theorem count_unary (copyQuota : ℕ → ℕ)
    (hCopies : UnaryFn (fun input => copyQuota (agents input))) : UnaryFn (count copyQuota) := by
  have hOwner : UnaryFn (fun w => header (OwnerStream.suffix (probe copyQuota w))) :=
    header_unary.comp (mem_FP_comp (probe_mem_FP copyQuota hCopies) OwnerStream.suffix_mem_FP)
  have hTest := FPPred.eq hOwner row_unary.lift
  apply ((quota_unary copyQuota hCopies).lift.sum
    (UnaryFn.ite hTest (UnaryFn.const 1) (UnaryFn.const 0))).of_eq
  intro request
  simp only [count, _root_.Complexity.pairFst_pair]

/-- The native rational value of the cell, including its total Q=0 fallback. -/
def value (copyQuota : ℕ → ℕ) (request : Word) : ℚ :=
  (count copyQuota request : ℚ) / (quota copyQuota (_root_.Complexity.pairFst request) : ℚ)

theorem value_sign (copyQuota : ℕ → ℕ) (request : Word) :
    Lax109476Proofs.RamRationalArrays.rationalSign (value copyQuota request) = 0 := by
  have hNum : 0 ≤ (value copyQuota request).num := by
    rw [value, HistogramArithmetic.quotient_num]
    positivity
  exact ite_eq_right (not_lt.mpr hNum)

theorem value_numAbs_unary (copyQuota : ℕ → ℕ)
    (hCopies : UnaryFn (fun input => copyQuota (agents input))) :
    UnaryFn (fun request => (value copyQuota request).num.natAbs) :=
  HistogramArithmetic.quotient_numAbs_unary
    (count_unary copyQuota hCopies) (quota_unary copyQuota hCopies).lift

theorem value_den_unary (copyQuota : ℕ → ℕ)
    (hCopies : UnaryFn (fun input => copyQuota (agents input))) :
    UnaryFn (fun request => (value copyQuota request).den) :=
  HistogramArithmetic.quotient_den_unary
    (count_unary copyQuota hCopies) (quota_unary copyQuota hCopies).lift

/-- One complete scalar track of the EXISTING grouped rational codec. -/
def fields (copyQuota : ℕ → ℕ) (F : ℚ → ℕ) (z : Word) : Word :=
  (List.range (dimension z * dimension z)).flatMap fun k =>
    numberCode (F (value copyQuota (_root_.Complexity.pair z (List.replicate k true))))

theorem fields_mem_FP (copyQuota : ℕ → ℕ) (F : ℚ → ℕ)
    (hF : UnaryFn (fun request => F (value copyQuota request))) : fields copyQuota F ∈ FP := by
  apply mem_FP_of_eq (flatMap_range_mem_FP (numberCode_mem_FP hF)
    (dimension_unary.mul dimension_unary).mem_FP)
  intro z
  simp only [fields, List.length_replicate]

/-- The shared n,n,n²/sign/absolute-numerator/denominator packet. -/
def packet (copyQuota : ℕ → ℕ) (z : Word) : Word :=
  numberCode (dimension z) ++
    numberCode (dimension z) ++
    numberCode (dimension z * dimension z) ++
    fields copyQuota Lax109476Proofs.RamRationalArrays.rationalSign z ++
    fields copyQuota (fun q => q.num.natAbs) z ++ fields copyQuota (fun q => q.den) z

set_option maxHeartbeats 400000 in
theorem packet_mem_FP (copyQuota : ℕ → ℕ)
    (hCopies : UnaryFn (fun input => copyQuota (agents input))) : packet copyQuota ∈ FP := by
  have hSign : UnaryFn (fun request =>
      Lax109476Proofs.RamRationalArrays.rationalSign (value copyQuota request)) :=
    (UnaryFn.const 0).of_eq (fun request => (value_sign copyQuota request).symm)
  have hSigns : fields copyQuota Lax109476Proofs.RamRationalArrays.rationalSign ∈ FP :=
    fields_mem_FP copyQuota Lax109476Proofs.RamRationalArrays.rationalSign hSign
  have hNumerators : fields copyQuota (fun q : ℚ => q.num.natAbs) ∈ FP :=
    fields_mem_FP copyQuota (fun q : ℚ => q.num.natAbs) (value_numAbs_unary copyQuota hCopies)
  have hDenominators : fields copyQuota (fun q : ℚ => q.den) ∈ FP :=
    fields_mem_FP copyQuota (fun q : ℚ => q.den) (value_den_unary copyQuota hCopies)
  have hSize : (fun z : Word => numberCode (dimension z * dimension z)) ∈ FP :=
    numberCode_mem_FP (dimension_unary.mul dimension_unary)
  have hDimension : (fun z : Word => numberCode (dimension z)) ∈ FP :=
    numberCode_mem_FP dimension_unary
  have hHeader : (fun z : Word =>
      numberCode (dimension z) ++ numberCode (dimension z)) ∈ FP :=
    Cobham.appendFn_mem_FP hDimension hDimension
  have hSized : (fun z : Word =>
      numberCode (dimension z) ++ numberCode (dimension z) ++
        numberCode (dimension z * dimension z)) ∈ FP :=
    Cobham.appendFn_mem_FP hHeader hSize
  have hSigned : (fun z : Word =>
      numberCode (dimension z) ++ numberCode (dimension z) ++
        numberCode (dimension z * dimension z) ++
        fields copyQuota Lax109476Proofs.RamRationalArrays.rationalSign z) ∈ FP :=
    Cobham.appendFn_mem_FP hSized hSigns
  have hNumbered : (fun z : Word =>
      numberCode (dimension z) ++ numberCode (dimension z) ++
        numberCode (dimension z * dimension z) ++
        fields copyQuota Lax109476Proofs.RamRationalArrays.rationalSign z ++
        fields copyQuota (fun q : ℚ => q.num.natAbs) z) ∈ FP :=
    Cobham.appendFn_mem_FP hSigned hNumerators
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP hNumbered hDenominators)
  intro z
  rfl

/-- The count is the manuscript's EXISTING literal copyCount, for every
allocation and every flat cell, without balance or any quota assumption. -/
theorem count_on_owner (copyQuota : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (A : Allocation n (n * copyQuota n)) (k : Fin (n * n)) :
    count copyQuota (_root_.Complexity.pair
      (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A))
      (List.replicate k.val true)) =
      copyCount (copied A) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  let z := _root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)
  let request := _root_.Complexity.pair z (List.replicate k.val true)
  let i : Fin n := (finProdFinEquiv.symm k).1
  let g : Fin n := (finProdFinEquiv.symm k).2
  have hN : dimension z = n := by
    simpa only [dimension, z, _root_.Complexity.pairFst_pair] using
      (NativeTableInputAgreement.agents_items_on_table hn hn u).1
  have hQ : quota copyQuota z = copyQuota n := by rw [quota, hN]
  have hRow : row request = i.val := by
    simpa only [row, request, _root_.Complexity.pairFst_pair,
      _root_.Complexity.pairSnd_pair, List.length_replicate, hN] using
      (show k.val / n = i.val from rfl)
  have hGood : good request = g.val := by
    simpa only [good, request, _root_.Complexity.pairFst_pair,
      _root_.Complexity.pairSnd_pair, List.length_replicate, hN] using
      (show k.val % n = g.val from rfl)
  have hProbe (c : Fin (copyQuota n)) :
      probe copyQuota (_root_.Complexity.pair request (List.replicate c.val true)) =
        _root_.Complexity.pair z
          (List.replicate (finProdFinEquiv (g, c)).val true) := by
    simp only [probe, _root_.Complexity.pairFst_pair,
      _root_.Complexity.pairSnd_pair, List.length_replicate, hGood]
    have hBase : _root_.Complexity.pairFst request = z :=
      _root_.Complexity.pairFst_pair _ _
    rw [hBase, hQ]
    have hIndex : g.val * copyQuota n + c.val = (finProdFinEquiv (g, c)).val := by
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    rw [hIndex]
  change count copyQuota request = copyCount (copied A) i g
  unfold count
  have hBase : _root_.Complexity.pairFst request = z :=
    _root_.Complexity.pairFst_pair _ _
  rw [hBase, hQ, ← Fin.sum_univ_eq_sum_range]
  unfold copyCount
  apply Finset.sum_congr rfl
  intro c hc
  rw [hProbe c]
  have hOwner := OwnerStream.header_on_owner A (rationalInstanceBits u)
    (finProdFinEquiv (g, c))
  change header (OwnerStream.suffix (_root_.Complexity.pair z
    (List.replicate (finProdFinEquiv (g, c)).val true))) = _ at hOwner
  rw [hOwner, hRow]
  simp only [copied, Fin.ext_iff]

/-- Exact canonical rational cell, in the shared row-major flat-vector owner. -/
theorem value_on_owner (copyQuota : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (A : Allocation n (n * copyQuota n)) (k : Fin (n * n)) :
    value copyQuota (_root_.Complexity.pair
      (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A))
      (List.replicate k.val true)) = fixedAgentFlatRationalValues (aggregate A) k := by
  have hN := (NativeTableInputAgreement.agents_items_on_table hn hn u).1
  unfold value
  rw [count_on_owner copyQuota hn u A k]
  simp only [quota, dimension, _root_.Complexity.pairFst_pair, hN,
    fixedAgentFlatRationalValues, aggregate, ReplicatedRationalCounts.allocation]

private theorem fields_on_owner (copyQuota : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (A : Allocation n (n * copyQuota n)) (F : ℚ → ℕ) :
    fields copyQuota F (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) =
      ((List.ofFn (fixedAgentFlatRationalValues (aggregate A))).map F).flatMap numberCode := by
  have hN : dimension (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) = n := by
    simpa only [dimension, _root_.Complexity.pairFst_pair] using
      (NativeTableInputAgreement.agents_items_on_table hn hn u).1
  have hRange : List.range (n * n) = (List.finRange (n * n)).map Fin.val := by
    apply List.ext_getElem <;> simp
  unfold fields
  rw [hN, hRange, List.flatMap_map]
  simp only [value_on_owner copyQuota hn u A, List.map_ofFn, List.ofFn_eq_map, List.flatMap_map]

/-- Every canonical allocation yields exactly the existing shared writer
packet of aggregate A, including the total Q=0 case. -/
theorem packet_on_owner (copyQuota : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (A : Allocation n (n * copyQuota n)) :
    packet copyQuota (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) =
      tablePacket (aggregateInstance hn A) := by
  let xs := List.ofFn (fixedAgentFlatRationalValues (aggregate A))
  have hN : dimension (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) = n := by
    simpa only [dimension, _root_.Complexity.pairFst_pair] using
      (NativeTableInputAgreement.agents_items_on_table hn hn u).1
  unfold packet
  rw [hN, fields_on_owner copyQuota hn u A, fields_on_owner copyQuota hn u A,
    fields_on_owner copyQuota hn u A]
  calc
    _ = ([n, n, n * n] ++ xs.map Lax109476Proofs.RamRationalArrays.rationalSign ++
          xs.map (fun q => q.num.natAbs) ++ xs.map (fun q => q.den)).flatMap numberCode := by
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, xs]
    _ = tablePacket (aggregateInstance hn A) := by
      rw [OwnerStream.numberCodes_eq]
      simp only [tablePacket, aggregateInstance, fixedAgentValuationWordTape,
        List.length_ofFn, List.nil_append, List.cons_append, List.append_assoc, xs]

/-- The complete ordinary matching answer, from the existing native writer. -/
def decode (copyQuota : ℕ → ℕ) (z : Word) : Word := TableWriter.write (packet copyQuota z)

theorem decode_mem_FP (copyQuota : ℕ → ℕ)
    (hCopies : UnaryFn (fun input => copyQuota (agents input))) : decode copyQuota ∈ FP :=
  mem_FP_comp (packet_mem_FP copyQuota hCopies) TableWriter.write_mem_FP

theorem decode_on_owner (copyQuota : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (A : Allocation n (n * copyQuota n)) :
    decode copyQuota (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) =
      rationalInstanceBits (aggregate A) := by
  unfold decode
  rw [packet_on_owner copyQuota hn u A, TableWriter.write_packet]
  rfl

end ByQuota

/-- Main-paper specializations of the shared owner-word histogram. -/
abbrev dimension := @ByQuota.dimension
abbrev quota (f : Polynomial ℚ) := @ByQuota.quota (copies f)
abbrev dimension_unary := @ByQuota.dimension_unary
abbrev quota_unary (f : Polynomial ℚ) := @ByQuota.quota_unary (copies f)
abbrev row := @ByQuota.row
abbrev good := @ByQuota.good
abbrev row_unary := @ByQuota.row_unary
abbrev good_unary := @ByQuota.good_unary
abbrev probe (f : Polynomial ℚ) := @ByQuota.probe (copies f)
abbrev probe_mem_FP (f : Polynomial ℚ) := @ByQuota.probe_mem_FP (copies f)
abbrev count (f : Polynomial ℚ) := @ByQuota.count (copies f)
abbrev count_unary (f : Polynomial ℚ) := @ByQuota.count_unary (copies f)
abbrev value (f : Polynomial ℚ) := @ByQuota.value (copies f)
abbrev value_sign (f : Polynomial ℚ) := @ByQuota.value_sign (copies f)
abbrev value_numAbs_unary (f : Polynomial ℚ) := @ByQuota.value_numAbs_unary (copies f)
abbrev value_den_unary (f : Polynomial ℚ) := @ByQuota.value_den_unary (copies f)
abbrev fields (f : Polynomial ℚ) := @ByQuota.fields (copies f)
abbrev fields_mem_FP (f : Polynomial ℚ) := @ByQuota.fields_mem_FP (copies f)
abbrev packet (f : Polynomial ℚ) := @ByQuota.packet (copies f)
abbrev packet_mem_FP (f : Polynomial ℚ) := @ByQuota.packet_mem_FP (copies f)
abbrev count_on_owner (f : Polynomial ℚ) := @ByQuota.count_on_owner (copies f)
abbrev value_on_owner (f : Polynomial ℚ) := @ByQuota.value_on_owner (copies f)
abbrev packet_on_owner (f : Polynomial ℚ) := @ByQuota.packet_on_owner (copies f)
abbrev decode (f : Polynomial ℚ) := @ByQuota.decode (copies f)
abbrev decode_mem_FP (f : Polynomial ℚ) := @ByQuota.decode_mem_FP (copies f)
abbrev decode_on_owner (f : Polynomial ℚ) := @ByQuota.decode_on_owner (copies f)

/-- The actual fixed source polynomial discharges the only arithmetic bound. -/
theorem linear_decode_mem_FP (c : ℚ) (hc : 0 ≤ c) :
    decode (Polynomial.X + Polynomial.C c) ∈ FP :=
  decode_mem_FP _ (CopyCount.copies_linear_unary c hc agents_unary)

end FEBlueprint.CurrentExactHardness.OrdinaryHistogram

#print axioms FEBlueprint.CurrentExactHardness.OrdinaryHistogram.count_on_owner
#print axioms FEBlueprint.CurrentExactHardness.OrdinaryHistogram.decode_on_owner
#print axioms FEBlueprint.CurrentExactHardness.OrdinaryHistogram.linear_decode_mem_FP
