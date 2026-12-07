import ArithmeticPrograms.CircuitCompiler.UniformBitblastFrames
import ArithmeticPrograms.WordPrograms.UniformRegisterBounds

/-!
# Actual all-word FP initialization of the rational grid compiler

The parameter table is `[dimension, sideLength, workingWidth, tableWidth]`.
The initializer installs one cached atom per public grid bit, in exact native
order, keeps the resulting literal atom addresses, then writes the fraction
bank: false signs, zero-extended coordinate numerators, and the literal
binary denominator sideLength−1. Output is `(inputBank,graph)`.

Both numeric widths are explicit. The global table width bounds addresses
and differs from the working arithmetic word width. Malformed parameter
words still have total FP behavior through a protected atom loop.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformGridInput

open Complexity Complexity.Tactic.PolyTime Std.Sat AIGRawBuilder
open UniformNatTable UniformBitblastFrames

abbrev Word := List Bool

def dimension (z : Word) : ℕ := slot z 0
def sideLength (z : Word) : ℕ := slot z 1
def workingWidth (z : Word) : ℕ := slot z 2
def tableWidth (z : Word) : ℕ := slot z 3
def coordinateBits (z : Word) : ℕ := (sideLength z).size
def atomCount (z : Word) : ℕ := dimension z * coordinateBits z

def emptyGraph (z : Word) : Word :=
  UniformNatTable.produce tableWidth (fun _ => 5)
    (fun u => if (pairSnd u).length = 0 then 1 else 0) z

def zeroAtoms (z : Word) : Word :=
  UniformVectorTable.produce tableWidth atomCount (fun _ => 0) z

def atomInit (z : Word) : Word := pack z 0 0 (pair (zeroAtoms z) (emptyGraph z))

def atomArguments : Word → Word :=
  UniformNatTable.produce (fun s => tableWidth (source s)) (fun _ => 1)
    (fun u => index (pairFst u))

def atomRequest (s : Word) : Word := pair (UniformBitblastFrames.graph s) (atomArguments s)

def atomCall : Word → Word := UniformAIG.mkAtom ∘ atomRequest

def atomAddress (u : Word) : ℕ := UniformAIG.resultWire ((atomCall ∘ pairFst) u)

def atomGraph : Word → Word := UniformAIG.resultGraph ∘ atomCall

/-- Replace this atom's address, retaining all installed and future slots. -/
def atomVector (s : Word) : Word :=
  UniformVectorTable.produce (fun s => tableWidth (source s))
    (fun s => atomCount (source s))
    (fun u => if (pairSnd u).length = index (pairFst u) then atomAddress u
    else UniformVectorTable.get (vector (pairFst u)) (pairSnd u).length) s

def atomStep (s : Word) : Word :=
  if index s < atomCount (source s) then
    pack (source s) (index s + 1) 0 (pair (atomVector s) (atomGraph s))
  else s

/-- A fixed polynomial covers all canonical intermediate atom tables. -/
def cap (z : Word) : ℕ := 1000 * (z.length + 1)^6

def atoms (z : Word) : Word := UniformBoundedLoop.run atomStep atomInit atomCount cap z

def bankStride (s : Word) : ℕ := 1 + 2 * workingWidth (source s)

def bankValue (u : Word) : ℕ :=
  let s := pairFst u
  let i := (pairSnd u).length
  let w := workingWidth (source s)
  let row := (i - 2) / (1 + 2*w)
  let col := (i - 2) % (1 + 2*w)
  if i = 0 then w else if i = 1 then dimension (source s)
  else if col = 0 then 0
  else if col < 1 + w then
    if col - 1 < coordinateBits (source s) then
      UniformVectorTable.get (vector s) (coordinateBits (source s) * row + col - 1)
    else 0
  else if (sideLength (source s) - 1) / 2 ^ (col - 1 - w) % 2 = 1 then 1 else 0

def bank (s : Word) : Word :=
  UniformNatTable.produce (fun s => tableWidth (source s))
    (fun s => 2 + bankStride s * dimension (source s)) bankValue s

/-- Actual finite-word initial graph and complete input-register bank. -/
def «initialize» (z : Word) : Word := pair (bank (atoms z)) (UniformBitblastFrames.graph (atoms z))

@[polytime] theorem dimension_unary : UnaryFn dimension := slot_unary (UnaryFn.const 0)
@[polytime] theorem sideLength_unary : UnaryFn sideLength := slot_unary (UnaryFn.const 1)
@[polytime] theorem workingWidth_unary : UnaryFn workingWidth := slot_unary (UnaryFn.const 2)
@[polytime] theorem tableWidth_unary : UnaryFn tableWidth := slot_unary (UnaryFn.const 3)
@[polytime] theorem coordinateBits_unary : UnaryFn coordinateBits := sideLength_unary.size
@[polytime] theorem atomCount_unary : UnaryFn atomCount := dimension_unary.mul coordinateBits_unary
@[polytime] theorem emptyGraph_mem_FP : emptyGraph ∈ FP := by
  exact UniformNatTable.produce_mem_FP tableWidth_unary (UnaryFn.const 5)
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0))
      (UnaryFn.const 1) (UnaryFn.const 0))
@[polytime] theorem zeroAtoms_mem_FP : zeroAtoms ∈ FP := by polytime [zeroAtoms]
@[polytime] theorem atomInit_mem_FP : atomInit ∈ FP := by polytime [atomInit]
theorem atomCall_mem_FP : atomCall ∈ FP := by
  have hArguments : atomArguments ∈ FP :=
    UniformNatTable.produce_mem_FP (tableWidth_unary.comp source_mem_FP)
      (UnaryFn.const 1) index_unary.lift
  have hRequest : atomRequest ∈ FP :=
    mem_FP_pair UniformBitblastFrames.graph_mem_FP hArguments
  exact mem_FP_comp hRequest UniformAIG.mkAtom_mem_FP
@[polytime] theorem atomVector_mem_FP : atomVector ∈ FP := by
  unfold atomVector
  have hCall : (atomCall ∘ pairFst) ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP atomCall_mem_FP
  have hResult : UnaryFn atomAddress := UniformAIG.resultWire_unary.comp hCall
  have hOld := UniformNatTable.slot_computed_unary (mem_FP_comp Cobham.fstBlock_mem_FP vector_mem_FP)
    ((UnaryFn.const 1).add UnaryFn.index)
  exact UniformVectorTable.produce_mem_FP (tableWidth_unary.comp source_mem_FP)
    (atomCount_unary.comp source_mem_FP)
    (UnaryFn.ite (FPPred.eq UnaryFn.index index_unary.lift) hResult hOld)

@[polytime] theorem atomStep_mem_FP : atomStep ∈ FP := by
  have hGraph : atomGraph ∈ FP :=
    mem_FP_comp atomCall_mem_FP UniformAIG.resultGraph_mem_FP
  have hStep : (fun s => pack (source s) (index s + 1) 0
      (pair (atomVector s) (atomGraph s))) ∈ FP :=
    pack_mem_FP source_mem_FP (mem_FP_pair atomVector_mem_FP hGraph)
      (index_unary.add (UnaryFn.const 1)) (UnaryFn.const 0)
  unfold atomStep
  exact (FPPred.lt index_unary (atomCount_unary.comp source_mem_FP)).ite_mem_FP hStep id_mem_FP

@[polytime] theorem cap_unary : UnaryFn cap := by polytime [cap]
@[polytime] theorem atoms_mem_FP : atoms ∈ FP :=
  UniformBoundedLoop.run_mem_FP atomStep_mem_FP atomInit_mem_FP atomCount_unary cap_unary
@[polytime] theorem bankStride_unary : UnaryFn bankStride := by polytime [bankStride]
@[polytime] theorem bankValue_unary : UnaryFn bankValue := by
  have hSource := mem_FP_comp Cobham.fstBlock_mem_FP source_mem_FP
  have hWidth := workingWidth_unary.comp hSource
  have hDimension := dimension_unary.comp hSource
  have hSide := sideLength_unary.comp hSource
  have hCoordinates := coordinateBits_unary.comp hSource
  have hStride := (UnaryFn.const 1).add ((UnaryFn.const 2).mul hWidth)
  have hPayloadIndex := UnaryFn.index.sub (UnaryFn.const 2)
  have hRow := hPayloadIndex.div hStride
  have hColumn := hPayloadIndex.mod hStride
  have hAtomIndex := ((hCoordinates.mul hRow).add hColumn).sub (UnaryFn.const 1)
  have hVector := mem_FP_comp Cobham.fstBlock_mem_FP vector_mem_FP
  have hAtom := UniformNatTable.slot_computed_unary hVector
    ((UnaryFn.const 1).add hAtomIndex)
  have hBitIndex := (hColumn.sub (UnaryFn.const 1)).sub hWidth
  have hBit := (bit_fpPred (hSide.sub (UnaryFn.const 1))).comp
    (mem_FP_pair id_mem_FP hBitIndex.mem_FP)
  have hNumerator := UnaryFn.ite (FPPred.lt (hColumn.sub (UnaryFn.const 1)) hCoordinates)
    hAtom (UnaryFn.const 0)
  have hDenominator := UnaryFn.ite hBit (UnaryFn.const 1) (UnaryFn.const 0)
  have hFields := UnaryFn.ite (FPPred.eq hColumn (UnaryFn.const 0)) (UnaryFn.const 0)
    (UnaryFn.ite (FPPred.lt hColumn ((UnaryFn.const 1).add hWidth)) hNumerator hDenominator)
  exact (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hWidth
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hDimension hFields)).of_eq
      (fun u => by simp only [bankValue, pairFst_pair, pairSnd_pair, List.length_replicate]; rfl)

@[polytime] theorem bank_mem_FP : bank ∈ FP :=
  UniformNatTable.produce_mem_FP (tableWidth_unary.comp source_mem_FP)
    ((UnaryFn.const 2).add (bankStride_unary.mul (dimension_unary.comp source_mem_FP)))
    bankValue_unary

/-- The initializer is a total actual machine FP function on every word. -/
theorem initialize_mem_FP : «initialize» ∈ FP := by polytime [«initialize»]

end FairDivision.Optimization.UniformGridInput
