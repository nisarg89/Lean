import ArithmeticPrograms.Rational.UniformRationalPostorder

/-!
# Uniform arithmetic, pointer and finite-fold expression builders

Every constructor writes a concrete postorder table using the shared record
layout. Right folds use the literal postorder of the expression tree: all
child programs, the seed literal, then operations in reverse index order.
The Boolean conjunction fold includes its literal false node at every step,
matching `Expression.select condition rest (literal 0)` exactly.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalExpressionBuilders

open Complexity Complexity.Tactic.PolyTime
open UniformRationalProgramTable UniformRationalPostorder

abbrev Word := List Bool

def two (f g : Word → Word) (u : Word) : Word :=
  if (pairSnd u).length = 0 then f (pairFst u) else g (pairFst u)

def three (f g h : Word → Word) (u : Word) : Word :=
  if (pairSnd u).length = 0 then f (pairFst u)
  else if (pairSnd u).length = 1 then g (pairFst u) else h (pairFst u)

@[polytime] theorem two_mem_FP {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) : two f g ∈ FP := by
  unfold two
  exact (FPPred.eq UnaryFn.index (UnaryFn.const 0)).ite_mem_FP
    (mem_FP_comp Cobham.fstBlock_mem_FP hf)
    (mem_FP_comp Cobham.fstBlock_mem_FP hg)

@[polytime] theorem three_mem_FP {f g h : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) (hh : h ∈ FP) :
    three f g h ∈ FP := by
  unfold three
  exact (FPPred.eq UnaryFn.index (UnaryFn.const 0)).ite_mem_FP
    (mem_FP_comp Cobham.fstBlock_mem_FP hf)
    ((FPPred.eq UnaryFn.index (UnaryFn.const 1)).ite_mem_FP
      (mem_FP_comp Cobham.fstBlock_mem_FP hg)
      (mem_FP_comp Cobham.fstBlock_mem_FP hh))

def binary (n A : Word → ℕ) (opcode : ℕ) (f g : Word → Word) : Word → Word :=
  let p := collect (two f g) n A (fun _ => 2)
  append p (binaryRule opcode p)

def unary (opcode : ℕ) (f : Word → Word) : Word → Word := append f (unaryRule opcode f)

def select (n A : Word → ℕ) (c f g : Word → Word) : Word → Word :=
  let p := collect (three c f g) n A (fun _ => 3)
  append p (selectRule p)

def pointer (n A count tag output gates : Word → ℕ) (args : Word → Word) : Word → Word :=
  let p := collect args n A count
  append p (pointerRule p tag output gates)

@[polytime] theorem binary_mem_FP {n A : Word → ℕ} (opcode : ℕ) {f g : Word → Word}
    (hn : UnaryFn n) (hA : UnaryFn A) (hf : f ∈ FP) (hg : g ∈ FP) : binary n A opcode f g ∈ FP := by
  have hp := collect_mem_FP (two_mem_FP hf hg) hn hA (UnaryFn.const 2)
  exact append_mem_FP hp (binaryRule_unary opcode hp)

@[polytime] theorem unary_mem_FP (opcode : ℕ) {f : Word → Word} (hf : f ∈ FP) : unary opcode f ∈ FP :=
  append_mem_FP hf (unaryRule_unary opcode hf)

@[polytime] theorem select_mem_FP {n A : Word → ℕ} {c f g : Word → Word}
    (hn : UnaryFn n) (hA : UnaryFn A) (hc : c ∈ FP) (hf : f ∈ FP) (hg : g ∈ FP) :
    select n A c f g ∈ FP := by
  have hp := collect_mem_FP (three_mem_FP hc hf hg) hn hA (UnaryFn.const 3)
  exact append_mem_FP hp (selectRule_unary hp)

@[polytime] theorem pointer_mem_FP {n A count tag output gates : Word → ℕ} {args : Word → Word}
    (hn : UnaryFn n) (hA : UnaryFn A) (hc : UnaryFn count) (ht : UnaryFn tag)
    (ho : UnaryFn output) (hg : UnaryFn gates) (ha : args ∈ FP) :
    pointer n A count tag output gates args ∈ FP := by
  have hp := collect_mem_FP ha hn hA hc
  exact append_mem_FP hp (pointerRule_unary hp ht ho hg)

def binaryScalar (opcode a b i : ℕ) : ℕ :=
  if i = 0 then opcode else if i = 4 then a else if i = 5 then b else 0

def selectScalar (c a b i : ℕ) : ℕ :=
  if i = 0 then selectTag else if i = 4 then a else if i = 5 then b else if i = 6 then c else 0

@[polytime] theorem binaryScalar_unary {opcode a b i : Word → ℕ}
    (ho : UnaryFn opcode) (ha : UnaryFn a) (hb : UnaryFn b) (hi : UnaryFn i) :
    UnaryFn (fun z => binaryScalar (opcode z) (a z) (b z) (i z)) := by polytime [binaryScalar]

@[polytime] theorem selectScalar_unary {c a b i : Word → ℕ}
    (hc : UnaryFn c) (ha : UnaryFn a) (hb : UnaryFn b) (hi : UnaryFn i) :
    UnaryFn (fun z => selectScalar (c z) (a z) (b z) (i z)) := by polytime [selectScalar, selectTag]

/-- Exact right-fold postorder row producer, parameterized by a literal seed. -/
def foldValue («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let p := «prefix» z
  let c := cells p
  let k := count z
  if i = 0 then inputs p else if i = 1 then maxArity p else if i = 2 then c + 1 + k
  else if i = 3 then 1 else if i = 4 then c + k
  else
    let row := (i - 5) / rowWidth p
    let fld := (i - 5) % rowWidth p
    if row < c then recordField p row fld
    else if row = c then
      literalRule (fun _ => if q.num < 0 then 1 else 0) (fun _ => q.num.natAbs) (fun _ => q.den)
        (pair z (List.replicate fld true))
    else
      let t := row - c - 1
      binaryScalar opcode (outputRef p (k - 1 - t)) (c + t) fld

def foldWidth («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ) (z : Word) : ℕ :=
  UniformNatTable.width («prefix» z) + cells («prefix» z) + count z + inputs («prefix» z) +
    maxArity («prefix» z) + opcode + q.num.natAbs + q.den + 20

def foldCount («prefix» : Word → Word) (count : Word → ℕ) (z : Word) : ℕ :=
  5 + rowWidth («prefix» z) * (cells («prefix» z) + 1 + count z)

def fold (n A count : Word → ℕ) (opcode : ℕ) (q : ℚ) (args : Word → Word) : Word → Word :=
  let p := collect args n A count
  UniformNatTable.produce (foldWidth p count opcode q) (foldCount p count) (foldValue p count opcode q)

@[polytime] theorem fold_mem_FP {n A count : Word → ℕ} (opcode : ℕ) (q : ℚ) {args : Word → Word}
    (hn : UnaryFn n) (hA : UnaryFn A) (hc : UnaryFn count) (ha : args ∈ FP) :
    fold n A count opcode q args ∈ FP := by
  let p : Word → Word := collect args n A count
  have hp : p ∈ FP := collect_mem_FP ha hn hA hc
  have hWidth : UnaryFn (fun z => UniformNatTable.width (p z)) :=
    UniformNatTable.width_unary.comp hp
  have hCells : UnaryFn (fun z => cells (p z)) := cells_unary.comp hp
  have hInputs : UnaryFn (fun z => inputs (p z)) := inputs_unary.comp hp
  have hArity : UnaryFn (fun z => maxArity (p z)) := maxArity_unary.comp hp
  have hRowWidth : UnaryFn (fun z => rowWidth (p z)) := rowWidth_unary.comp hp
  have hW : UnaryFn (foldWidth p count opcode q) := by
    unfold foldWidth
    exact ((((((((hWidth.add hCells).add hc).add hInputs).add hArity).add
      (UnaryFn.const opcode)).add (UnaryFn.const q.num.natAbs)).add
      (UnaryFn.const q.den)).add (UnaryFn.const 20))
  have hN : UnaryFn (foldCount p count) := by
    unfold foldCount
    exact (UnaryFn.const 5).add
      (hRowWidth.mul ((hCells.add (UnaryFn.const 1)).add hc))
  have hSource : (fun u : Word => p (pairFst u)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP hp
  let row : Word → ℕ := fun u => ((pairSnd u).length - 5) / rowWidth (p (pairFst u))
  let fld : Word → ℕ := fun u => ((pairSnd u).length - 5) % rowWidth (p (pairFst u))
  have hRow : UnaryFn row := (UnaryFn.index.sub (UnaryFn.const 5)).div hRowWidth.lift
  have hFld : UnaryFn fld := (UnaryFn.index.sub (UnaryFn.const 5)).mod hRowWidth.lift
  have hRecord := recordField_unary hSource hRow hFld
  have hLiteralArg : (fun u : Word => pair (pairFst u) (List.replicate (fld u) true)) ∈ FP :=
    mem_FP_pair Cobham.fstBlock_mem_FP hFld.mem_FP
  have hLiteral := (literalRule_unary (UnaryFn.const (if q.num < 0 then 1 else 0))
    (UnaryFn.const q.num.natAbs) (UnaryFn.const q.den)).comp hLiteralArg
  have hStep := (hRow.sub hCells.lift).sub (UnaryFn.const 1)
  have hOutput := outputRef_unary hSource ((hc.lift.sub (UnaryFn.const 1)).sub hStep)
  have hBinary := binaryScalar_unary (UnaryFn.const opcode) hOutput
    (hCells.lift.add hStep) hFld
  have hTail := UnaryFn.ite (FPPred.lt hRow hCells.lift) hRecord
    (UnaryFn.ite (FPPred.eq hRow hCells.lift) hLiteral hBinary)
  have hValue : UnaryFn (foldValue p count opcode q) := by
    unfold foldValue
    exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hInputs.lift
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hArity.lift
        (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 2))
          ((hCells.lift.add (UnaryFn.const 1)).add hc.lift)
          (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 3)) (UnaryFn.const 1)
            (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 4))
              (hCells.lift.add hc.lift) hTail))))
  change UniformNatTable.produce (foldWidth p count opcode q)
    (foldCount p count) (foldValue p count opcode q) ∈ FP
  exact UniformNatTable.produce_mem_FP hW hN hValue

/-- `allList` is a fold by `select condition rest 0`, so its postorder has
one seed and two new nodes per element. The branch order is preserved. -/
def andFoldValue («prefix» : Word → Word) (count : Word → ℕ) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let p := «prefix» z
  let c := cells p
  let k := count z
  if i = 0 then inputs p else if i = 1 then maxArity p else if i = 2 then c + 1 + 2 * k
  else if i = 3 then 1 else if i = 4 then c + 2 * k
  else
    let row := (i - 5) / rowWidth p
    let fld := (i - 5) % rowWidth p
    if row < c then recordField p row fld
    else if row = c then literalRule (fun _ => 0) (fun _ => 1) (fun _ => 1)
      (pair z (List.replicate fld true))
    else
      let t := (row - c - 1) / 2
      if (row - c - 1) % 2 = 0 then literalRule (fun _ => 0) (fun _ => 0) (fun _ => 1)
        (pair z (List.replicate fld true))
      else selectScalar (outputRef p (k - 1 - t)) (c + 2 * t) (c + 2 * t + 1) fld

def andFoldWidth («prefix» : Word → Word) (count : Word → ℕ) (z : Word) : ℕ :=
  UniformNatTable.width («prefix» z) + cells («prefix» z) + 2 * count z +
    inputs («prefix» z) + maxArity («prefix» z) + 20

def andFoldCount («prefix» : Word → Word) (count : Word → ℕ) (z : Word) : ℕ :=
  5 + rowWidth («prefix» z) * (cells («prefix» z) + 1 + 2 * count z)

def andFold (n A count : Word → ℕ) (args : Word → Word) : Word → Word :=
  let p := collect args n A count
  UniformNatTable.produce (andFoldWidth p count) (andFoldCount p count) (andFoldValue p count)

@[polytime] theorem andFold_mem_FP {n A count : Word → ℕ} {args : Word → Word}
    (hn : UnaryFn n) (hA : UnaryFn A) (hc : UnaryFn count) (ha : args ∈ FP) :
    andFold n A count args ∈ FP := by
  let p : Word → Word := collect args n A count
  have hp : p ∈ FP := collect_mem_FP ha hn hA hc
  have hWidth : UnaryFn (fun z => UniformNatTable.width (p z)) :=
    UniformNatTable.width_unary.comp hp
  have hCells : UnaryFn (fun z => cells (p z)) := cells_unary.comp hp
  have hInputs : UnaryFn (fun z => inputs (p z)) := inputs_unary.comp hp
  have hArity : UnaryFn (fun z => maxArity (p z)) := maxArity_unary.comp hp
  have hRowWidth : UnaryFn (fun z => rowWidth (p z)) := rowWidth_unary.comp hp
  have hW : UnaryFn (andFoldWidth p count) := by
    unfold andFoldWidth
    exact (((((hWidth.add hCells).add ((UnaryFn.const 2).mul hc)).add hInputs).add
      hArity).add (UnaryFn.const 20))
  have hN : UnaryFn (andFoldCount p count) := by
    unfold andFoldCount
    exact (UnaryFn.const 5).add
      (hRowWidth.mul ((hCells.add (UnaryFn.const 1)).add ((UnaryFn.const 2).mul hc)))
  have hSource : (fun u : Word => p (pairFst u)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP hp
  let row : Word → ℕ := fun u => ((pairSnd u).length - 5) / rowWidth (p (pairFst u))
  let fld : Word → ℕ := fun u => ((pairSnd u).length - 5) % rowWidth (p (pairFst u))
  have hRow : UnaryFn row := (UnaryFn.index.sub (UnaryFn.const 5)).div hRowWidth.lift
  have hFld : UnaryFn fld := (UnaryFn.index.sub (UnaryFn.const 5)).mod hRowWidth.lift
  have hRecord := recordField_unary hSource hRow hFld
  have hLiteralArg : (fun u : Word => pair (pairFst u) (List.replicate (fld u) true)) ∈ FP :=
    mem_FP_pair Cobham.fstBlock_mem_FP hFld.mem_FP
  have h0 := (literalRule_unary (UnaryFn.const 0) (UnaryFn.const 0)
    (UnaryFn.const 1)).comp hLiteralArg
  have h1 := (literalRule_unary (UnaryFn.const 0) (UnaryFn.const 1)
    (UnaryFn.const 1)).comp hLiteralArg
  have hDelta := (hRow.sub hCells.lift).sub (UnaryFn.const 1)
  have hStep := hDelta.div (UnaryFn.const 2)
  have hOutput := outputRef_unary hSource ((hc.lift.sub (UnaryFn.const 1)).sub hStep)
  have hLeft := hCells.lift.add ((UnaryFn.const 2).mul hStep)
  have hSelect := selectScalar_unary hOutput hLeft (hLeft.add (UnaryFn.const 1)) hFld
  have hStepValue := UnaryFn.ite
    (FPPred.eq (hDelta.mod (UnaryFn.const 2)) (UnaryFn.const 0)) h0 hSelect
  have hTail := UnaryFn.ite (FPPred.lt hRow hCells.lift) hRecord
    (UnaryFn.ite (FPPred.eq hRow hCells.lift) h1 hStepValue)
  have hValue : UnaryFn (andFoldValue p count) := by
    unfold andFoldValue
    exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hInputs.lift
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hArity.lift
        (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 2))
          ((hCells.lift.add (UnaryFn.const 1)).add ((UnaryFn.const 2).mul hc.lift))
          (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 3)) (UnaryFn.const 1)
            (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 4))
              (hCells.lift.add ((UnaryFn.const 2).mul hc.lift)) hTail))))
  change UniformNatTable.produce (andFoldWidth p count)
    (andFoldCount p count) (andFoldValue p count) ∈ FP
  exact UniformNatTable.produce_mem_FP hW hN hValue

end FairDivision.Optimization.UniformRationalExpressionBuilders
