import ArithmeticPrograms.CircuitCompiler.UniformCompilerCodeLemmas
import ArithmeticPrograms.CircuitCompiler.UniformAIGScalarCorrectness
import ArithmeticPrograms.CircuitCompiler.AIGBoolCircuit
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryInputCodec

/-!
# Actual FP public StrongSperner serialization of a literal AIG

Input is `(unaryDimension,(unarySideLength,(outputFanins,graph)))`.
Every AIG node produces its positive gate and explicit negative gate, exactly
as AIGBoolCircuit.toBoolCircuit. Output fanins already name those two-gate
addresses. The writer emits the existing public self-delimiting unary codec.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIGStrongSpernerWriter

open Complexity Complexity.Tactic.PolyTime Std.Sat AIGRawBuilder UniformNatTable
open FairDivision.FE FairDivision.FE.Hardness StrongSpernerUnaryInputCodec

abbrev Word := List Bool

def dimension (z : Word) : ℕ := (pairFst z).length
def sideLength (z : Word) : ℕ := (pairFst (pairSnd z)).length
def outputVector (z : Word) : Word := pairFst (pairSnd (pairSnd z))
def graph (z : Word) : Word := pairSnd (pairSnd (pairSnd z))
def gateCount (z : Word) : ℕ := 2 * slot (graph z) 0

def rowField (u : Word) (column : ℕ) : ℕ :=
  slot (graph (pairFst u)) (1 + 4 * ((pairSnd u).length / 2) + column)

def unaryField (n : Word → ℕ) (z : Word) : Word := List.replicate (n z) true ++ [false]

def gateRecord (u : Word) : Word :=
  if (pairSnd u).length % 2 = 1 then
    [false, true, true] ++ unaryField (fun u => 2 * ((pairSnd u).length / 2)) u
  else if rowField u 0 = 0 then [false, false, true]
  else if rowField u 0 = 1 then [false, false, false] ++ unaryField (fun u => rowField u 1) u
  else [true, false, false] ++ unaryField (fun u => rowField u 1) u ++
    unaryField (fun u => rowField u 2) u

def outputRecord (u : Word) : Word :=
  unaryField (fun u => UniformVectorTable.get (outputVector (pairFst u)) (pairSnd u).length) u

def emit (z : Word) : Word :=
  unaryField dimension z ++ unaryField sideLength z ++ unaryField gateCount z ++
    catRange gateRecord (pair (List.replicate (gateCount z) true) z) ++
    catRange outputRecord (pair (List.replicate (dimension z) true) z)

@[polytime] theorem dimension_unary : UnaryFn dimension := by polytime [dimension]
@[polytime] theorem sideLength_unary : UnaryFn sideLength := by polytime [sideLength]
@[polytime] theorem outputVector_mem_FP : outputVector ∈ FP := by polytime [outputVector]
@[polytime] theorem graph_mem_FP : graph ∈ FP := by polytime [graph]
@[polytime] theorem gateCount_unary : UnaryFn gateCount := by polytime [gateCount]
@[polytime] theorem rowField_unary (column : ℕ) : UnaryFn (fun u => rowField u column) := by
  apply slot_computed_unary (mem_FP_comp Cobham.fstBlock_mem_FP graph_mem_FP)
  polytime

@[polytime] theorem unaryField_mem_FP {n : Word → ℕ} (hn : UnaryFn n) : unaryField n ∈ FP :=
  Cobham.appendFn_mem_FP hn.mem_FP (constFn_mem_FP [false])

@[polytime] theorem gateRecord_mem_FP : gateRecord ∈ FP := by
  have hTag := rowField_unary 0
  have hFirst := rowField_unary 1
  have hSecond := rowField_unary 2
  have hNegative := unaryField_mem_FP
    ((UnaryFn.const 2).mul (UnaryFn.index.div (UnaryFn.const 2)))
  have hPositiveFirst := unaryField_mem_FP hFirst
  have hPositiveSecond := unaryField_mem_FP hSecond
  unfold gateRecord
  polytime

@[polytime] theorem outputRecord_mem_FP : outputRecord ∈ FP := by
  apply unaryField_mem_FP
  apply slot_computed_unary (mem_FP_comp Cobham.fstBlock_mem_FP outputVector_mem_FP)
  exact (UnaryFn.const 1).add UnaryFn.index

/-- Actual complete public source writer, including all gate operands. -/
theorem emit_mem_FP : emit ∈ FP := by
  have hGates := mem_FP_comp (mem_FP_pair gateCount_unary.mem_FP id_mem_FP)
    (catRange_mem_FP gateRecord_mem_FP)
  have hOutputs := mem_FP_comp (mem_FP_pair dimension_unary.mem_FP id_mem_FP)
    (catRange_mem_FP outputRecord_mem_FP)
  unfold emit
  polytime

variable {N M W : ℕ}

def frame (N M : ℕ) {K outputs : ℕ} (W : ℕ) (aig : AIG (Fin K))
    (out : Fin outputs → AIG.Ref aig) : Word :=
  pair (List.replicate N true) (pair (List.replicate M true)
    (pair (UniformVectorTable.encode W (List.ofFn (fun i => 2 * (out i).gate + (out i).invert.toNat)))
      (UniformAIG.encode W aig)))

private theorem rowField_frame {K outputs : ℕ} (aig : AIG (Fin K))
    (out : Fin outputs → AIG.Ref aig) (hFit : UniformAIG.Fits W aig)
    (i : Fin (2 * aig.decls.size)) (column : Fin 3) :
    rowField (pair (frame N M W aig out) (List.replicate i.val true)) column.val =
      if column.val = 0 then UniformAIG.kind aig.decls[i.val / 2]
      else if column.val = 1 then UniformAIG.first aig.decls[i.val / 2]
      else UniformAIG.second aig.decls[i.val / 2] := by
  have hi : i.val / 2 < aig.decls.size := by have := i.isLt; omega
  simp only [rowField, graph, frame, pairFst_pair, pairSnd_pair, List.length_replicate]
  rw [UniformAIG.slot_encode aig hFit _ (by omega)]
  have hColumn : column.val < 3 := column.isLt
  by_cases hZero : column.val = 0
  · simpa [hZero] using UniformAIG.scalar_row aig ⟨i.val / 2, hi⟩ (0 : Fin 4)
  by_cases hOne : column.val = 1
  · simpa [hOne] using UniformAIG.scalar_row aig ⟨i.val / 2, hi⟩ (1 : Fin 4)
  have hTwo : column.val = 2 := by omega
  simpa [hTwo] using UniformAIG.scalar_row aig ⟨i.val / 2, hi⟩ (2 : Fin 4)

/-- Literal gate records coincide with the two-polarity AIG expansion. -/
theorem gateRecord_frame {K outputs : ℕ} (aig : AIG (Fin K))
    (out : Fin outputs → AIG.Ref aig) (hFit : UniformAIG.Fits W aig)
    (i : Fin (2 * aig.decls.size)) :
    gateRecord (pair (frame N M W aig out) (List.replicate i.val true)) =
      boolGateBits ((AIGBoolCircuit.toBoolCircuit aig out).gate i) := by
  let packet := pair (frame N M W aig out) (List.replicate i.val true)
  let node := AIGBoolCircuit.nodeIndex aig i
  have hRow := rowField_frame (N := N) (M := M) aig out hFit i
  have hTag : rowField packet 0 = UniformAIG.kind aig.decls[node.val] := by
    simpa [node, AIGBoolCircuit.nodeIndex, packet] using hRow 0
  have hFirst : rowField packet 1 = UniformAIG.first aig.decls[node.val] := by
    simpa [node, AIGBoolCircuit.nodeIndex, packet] using hRow 1
  have hSecond : rowField packet 2 = UniformAIG.second aig.decls[node.val] := by
    simpa [node, AIGBoolCircuit.nodeIndex, packet] using hRow 2
  have hIndex : (pairSnd packet).length = i.val := by simp [packet]
  change gateRecord packet = _
  by_cases hEven : i.val % 2 = 0
  · have hOdd : i.val % 2 ≠ 1 := by omega
    simp only [gateRecord, hIndex, ite_eq_right hOdd, AIGBoolCircuit.toBoolCircuit,
      ite_eq_left hEven]
    change _ = boolGateBits (AIGBoolCircuit.bodyGate aig node)
    cases hd : aig.decls[node.val] with
    | false =>
        have hBody : AIGBoolCircuit.bodyGate aig node = .constant false := by
          unfold AIGBoolCircuit.bodyGate
          split <;> simp_all
        simp [hTag, hd, UniformAIG.kind, hBody, boolGateBits]
    | atom a =>
        have hBody : AIGBoolCircuit.bodyGate aig node = .input a := by
          unfold AIGBoolCircuit.bodyGate
          split <;> simp_all
        simp [hTag, hFirst, hd, UniformAIG.kind, UniformAIG.first, hBody,
          boolGateBits, unaryField, unaryFinBits, unaryNatBits]
    | gate a b =>
        have hBody : AIGBoolCircuit.bodyGate aig node = .conj
            (AIGBoolCircuit.literalRef aig a ((aig.hdag node.isLt hd).1.trans node.isLt))
            (AIGBoolCircuit.literalRef aig b ((aig.hdag node.isLt hd).2.trans node.isLt)) := by
          unfold AIGBoolCircuit.bodyGate
          split
          · simp_all
          · simp_all
          · rename_i left right hActual
            have hGate : AIG.Decl.gate left right = AIG.Decl.gate a b :=
              hActual.symm.trans hd
            injection hGate with hLeft hRight
            subst left
            subst right
            rfl
        simp [hTag, hFirst, hSecond, hd, UniformAIG.kind, UniformAIG.first,
          UniformAIG.second, hBody, AIGBoolCircuit.literalRef, boolGateBits,
          unaryField, unaryFinBits, unaryNatBits, UniformAIG.fanin_value]
  · have hOdd : i.val % 2 = 1 := by omega
    simp [gateRecord, hIndex, hOdd, AIGBoolCircuit.toBoolCircuit,
      AIGBoolCircuit.nodeIndex, AIGBoolCircuit.nodeRef, boolGateBits,
      unaryField, unaryFinBits, unaryNatBits]

private theorem boolGatePrefixBits_eq_flatMap {inputs total : ℕ} (count : ℕ)
    (table : Fin count → BoolGate inputs total) :
    boolGatePrefixBits inputs total count table = (List.ofFn table).flatMap boolGateBits := by
  induction count with
  | zero => simp [boolGatePrefixBits]
  | succ count ih =>
      simp only [boolGatePrefixBits, List.ofFn_succ, List.flatMap_cons, ih]
      rfl

private theorem flatMap_range_eq_ofFn {n : ℕ} (record : ℕ → Word)
    (f : Fin n → Word) (h : ∀ i, record i.val = f i) :
    (List.range n).flatMap record = (List.ofFn f).flatten := by
  simp only [List.flatMap]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact h ⟨i, by simpa using hi⟩

set_option maxHeartbeats 900000 in
/-- Exact existing public source word of the actual native circuit. -/
theorem emit_frame (aig : AIG (Fin (N * M.size))) (out : Fin N → AIG.Ref aig)
    (hFit : UniformAIG.Fits W aig) (hN : N ≤ W)
    (hRefs : ∀ i, 2 * (out i).gate + (out i).invert.toNat ≤ W) :
    emit (frame N M W aig out) = strongSpernerCircuitBits
      (⟨AIGBoolCircuit.toBoolCircuit aig out, AIGBoolCircuit.wellScoped aig out⟩ :
        StrongSpernerCircuit N M (2 * aig.decls.size)) := by
  have hCount : gateCount (frame N M W aig out) = 2 * aig.decls.size := by
    simp only [gateCount, graph, frame, pairSnd_pair]
    rw [UniformAIG.slot_encode aig hFit 0 (by have := aig.hzero; omega)]
    simp [UniformAIG.scalar]
  have hGateList : catRange gateRecord (pair (List.replicate (2 * aig.decls.size) true)
      (frame N M W aig out)) = boolGateTableBits (N * M.size) (2 * aig.decls.size)
        (AIGBoolCircuit.toBoolCircuit aig out).gate := by
    rw [boolGateTableBits, boolGatePrefixBits_eq_flatMap]
    simp only [catRange, pairFst_pair, pairSnd_pair, List.length_replicate]
    simpa only [List.flatMap, List.map_ofFn, Function.comp_def] using
      flatMap_range_eq_ofFn
        (fun i => gateRecord (pair (frame N M W aig out) (List.replicate i true)))
        (fun i => boolGateBits ((AIGBoolCircuit.toBoolCircuit aig out).gate i))
        (gateRecord_frame (N := N) (M := M) aig out hFit)
  have hOutputList : catRange outputRecord (pair (List.replicate N true) (frame N M W aig out)) =
      boolOutputBits N (2 * aig.decls.size) (AIGBoolCircuit.toBoolCircuit aig out).output := by
    simp only [catRange, pairFst_pair, pairSnd_pair, List.length_replicate, boolOutputBits]
    have hRecord (i : Fin N) :
        outputRecord (pair (frame N M W aig out) (List.replicate i.val true)) =
          unaryFinBits ((AIGBoolCircuit.toBoolCircuit aig out).output i) := by
      let refs : AIGRawBuilder.Word N := fun j => AIG.Fanin.mk (out j).gate (out j).invert
      have hRefsFit : ∀ v ∈ UniformVectorTable.addresses refs, v ≤ W := by
        intro v hv
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        change (AIG.Fanin.mk (out j).gate (out j).invert).val ≤ W
        rw [UniformAIG.fanin_mk_value]
        exact hRefs j
      have hRead := UniformCompilerTemplate.vectorCode_get refs hN hRefsFit i
      simpa [outputRecord, outputVector, frame, unaryField, unaryFinBits, unaryNatBits,
        AIGBoolCircuit.toBoolCircuit, AIGBoolCircuit.nodeRef,
        UniformCompilerTemplate.registerCode, UniformVectorTable.addresses,
        UniformAIG.fanin_mk_value, refs] using congrArg (fun k => unaryNatBits k) hRead
    simpa only [List.flatMap, List.map_ofFn, Function.comp_def] using
      flatMap_range_eq_ofFn
        (fun i => outputRecord (pair (frame N M W aig out) (List.replicate i true)))
        (fun i => unaryFinBits ((AIGBoolCircuit.toBoolCircuit aig out).output i)) hRecord
  have hDimension : dimension (frame N M W aig out) = N := by
    simp only [dimension, frame, pairFst_pair, List.length_replicate]
  have hSide : sideLength (frame N M W aig out) = M := by
    simp only [sideLength, frame, pairSnd_pair, pairFst_pair, List.length_replicate]
  simp only [emit, unaryField, hDimension, hSide, hCount, hGateList, hOutputList,
    strongSpernerCircuitBits, unaryNatBits]

end FairDivision.Optimization.UniformAIGStrongSpernerWriter

#print axioms FairDivision.Optimization.UniformAIGStrongSpernerWriter.emit_mem_FP
#print axioms FairDivision.Optimization.UniformAIGStrongSpernerWriter.emit_frame
