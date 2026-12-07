import ArithmeticPrograms.Rational.UniformRationalProgramTable

/-!
# Actual FP postorder builders for finite rational instruction tables

The builders below concatenate actual child programs, relocate every cell
reference, and emit an actual final instruction. Finite coordinate families
are collected by bounded prefix sums and the first matching prefix interval.
All those operations reuse Complexitylib's machine-certified range closure;
there is no arbitrary-evaluator or uniformity premise hidden in a cost tag.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalPostorder

open Complexity Complexity.Tactic.PolyTime
open UniformRationalProgramTable

abbrev Word := List Bool

def rangeSum (f : Word → ℕ) (z : Word) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f (pair z (List.replicate i true))

@[polytime] theorem rangeSum_unary {f : Word → ℕ} {source : Word → Word} {n : Word → ℕ}
    (hf : UnaryFn f) (hs : source ∈ FP) (hn : UnaryFn n) :
    UnaryFn (fun z => rangeSum f (source z) (n z)) := by
  have hArg : (fun u => pair (source (pairFst u)) (List.replicate (pairSnd u).length true)) ∈ FP := by
    polytime
  exact (hn.sum (hf.comp hArg)).of_eq (fun z => by
    simp only [rangeSum, pairFst_pair, pairSnd_pair, List.length_replicate])

def child (f : Word → Word) (z : Word) (i : ℕ) : Word := f (pair z (List.replicate i true))

def prefixCells (f : Word → Word) (z : Word) (n : ℕ) : ℕ :=
  rangeSum (fun u => cells (f u)) z n

def prefixWidths (f : Word → Word) (z : Word) (n : ℕ) : ℕ :=
  rangeSum (fun u => UniformNatTable.width (f u)) z n

@[polytime] theorem child_mem_FP {f source : Word → Word} {i : Word → ℕ}
    (hf : f ∈ FP) (hs : source ∈ FP) (hi : UnaryFn i) :
    (fun z => child f (source z) (i z)) ∈ FP := by polytime [child]

@[polytime] theorem prefixCells_unary {f source : Word → Word} {n : Word → ℕ}
    (hf : f ∈ FP) (hs : source ∈ FP) (hn : UnaryFn n) :
    UnaryFn (fun z => prefixCells f (source z) (n z)) :=
  rangeSum_unary (cells_unary.comp hf) hs hn

@[polytime] theorem prefixWidths_unary {f source : Word → Word} {n : Word → ℕ}
    (hf : f ∈ FP) (hs : source ∈ FP) (hn : UnaryFn n) :
    UnaryFn (fun z => prefixWidths f (source z) (n z)) :=
  rangeSum_unary (UniformNatTable.width_unary.comp hf) hs hn

/-- Empty intermediate programs still carry their actual dimension and
maximum pointer arity. The empty program has no output references. -/
def emptyValue (n A : Word → ℕ) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  if i = 0 then n z else if i = 1 then A z else 0

def empty (n A : Word → ℕ) : Word → Word :=
  UniformNatTable.produce (fun z => n z + A z + 20) (fun _ => 4) (emptyValue n A)

@[polytime] theorem empty_mem_FP {n A : Word → ℕ} (hn : UnaryFn n) (hA : UnaryFn A) :
    empty n A ∈ FP := by
  apply UniformNatTable.produce_mem_FP
  · polytime
  · polytime
  · unfold emptyValue
    exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hn.lift
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hA.lift
        (UnaryFn.const 0))

theorem empty_eq (n A : Word → ℕ) (z : Word) :
    empty n A z = UniformRationalProgramTable.encode (n z + A z + 20) (n z) (A z) [] [] := by
  simp [empty, UniformNatTable.produce_eq, emptyValue, UniformRationalProgramTable.encode,
    UniformRationalProgramTable.values, List.range_succ]

/-- First child interval containing an actual code row; returns `count` if
none exists. No malformed table is assumed to have a valid interval. -/
def childAt (f : Word → Word) (count : ℕ) (z : Word) (row : ℕ) : ℕ :=
  (List.range count).findIdx (fun j => decide (row < prefixCells f z (j + 1)))

@[polytime] theorem childAt_unary {f source : Word → Word} {count row : Word → ℕ}
    (hf : f ∈ FP) (hs : source ∈ FP) (hc : UnaryFn count) (hr : UnaryFn row) :
    UnaryFn (fun z => childAt f (count z) (source z) (row z)) := by
  have hPrefix : UnaryFn (fun u => prefixCells f (source (pairFst u)) ((pairSnd u).length + 1)) :=
    prefixCells_unary hf (mem_FP_comp Cobham.fstBlock_mem_FP hs)
      (UnaryFn.index.add (UnaryFn.const 1))
  exact (hc.find (FPPred.lt hr.lift hPrefix)).of_eq (fun z => by
    simp only [childAt, pairFst_pair, pairSnd_pair, List.length_replicate])

/-- The per-field algorithm for collecting a dynamically sized family of
actual one-output programs, including relocation of copied pointer args. -/
def collectValue (f : Word → Word) (n A count : Word → ℕ) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let k := count z
  let c := prefixCells f z k
  if i = 0 then n z else if i = 1 then A z else if i = 2 then c else if i = 3 then k
  else if i < 4 + k then
    let j := i - 4
    outputRef (child f z j) 0 + prefixCells f z j
  else
    let row := (i - 4 - k) / (11 + A z)
    let fld := (i - 4 - k) % (11 + A z)
    let j := childAt f k z row
    let offset := prefixCells f z j
    let localRow := row - offset
    let opcode := recordField (child f z j) localRow 0
    relocateField offset opcode fld (recordField (child f z j) localRow fld)

def collectWidth (f : Word → Word) (n A count : Word → ℕ) (z : Word) : ℕ :=
  prefixWidths f z (count z) + prefixCells f z (count z) + n z + A z + count z + 20

def collectCount (f : Word → Word) (A count : Word → ℕ) (z : Word) : ℕ :=
  4 + count z + (11 + A z) * prefixCells f z (count z)

def collect (f : Word → Word) (n A count : Word → ℕ) : Word → Word :=
  UniformNatTable.produce (collectWidth f n A count) (collectCount f A count)
    (collectValue f n A count)

@[polytime] theorem collectValue_unary {f : Word → Word} {n A count : Word → ℕ}
    (hf : f ∈ FP) (hn : UnaryFn n) (hA : UnaryFn A) (hc : UnaryFn count) :
    UnaryFn (collectValue f n A count) := by
  have hEmpty : FPPred (fun u : Word => pairSnd u = []) :=
    (FPPred.eq UnaryFn.index (UnaryFn.const 0)).of_iff
      (fun _ => List.length_eq_zero_iff)
  have hnLift := hn.lift
  have hALift := hA.lift
  have hcLift := hc.lift
  have hSource : (fun u : Word => pairFst u) ∈ FP := Cobham.fstBlock_mem_FP
  have hIndex : UnaryFn (fun u : Word => (pairSnd u).length) := UnaryFn.index
  have hRows : UnaryFn (fun u => prefixCells f (pairFst u) (count (pairFst u))) := by polytime
  have hRow : UnaryFn (fun u => ((pairSnd u).length - 4 - count (pairFst u)) / (11 + A (pairFst u))) := by
    polytime
  have hFld : UnaryFn (fun u => ((pairSnd u).length - 4 - count (pairFst u)) % (11 + A (pairFst u))) := by
    polytime
  have hOwner : UnaryFn (fun u => childAt f (count (pairFst u)) (pairFst u)
      (((pairSnd u).length - 4 - count (pairFst u)) / (11 + A (pairFst u)))) := by polytime
  have hOffset : UnaryFn (fun u => prefixCells f (pairFst u) (childAt f (count (pairFst u))
      (pairFst u) (((pairSnd u).length - 4 - count (pairFst u)) / (11 + A (pairFst u))))) := by
    polytime
  unfold collectValue
  polytime

/-- Actual FP, including on malformed words. Canonical agreement is proved
separately from the finite-list postorder equations. -/
@[polytime] theorem collect_mem_FP {f : Word → Word} {n A count : Word → ℕ}
    (hf : f ∈ FP) (hn : UnaryFn n) (hA : UnaryFn A) (hc : UnaryFn count) :
    collect f n A count ∈ FP := by
  apply UniformNatTable.produce_mem_FP
  · unfold collectWidth; polytime
  · unfold collectCount; polytime
  · exact collectValue_unary hf hn hA hc

/-- The final instruction's per-field rule receives the original source and
the field index; this general append is instantiated only by actual fixed
literal/coordinate/arithmetic/pointer record rules below. -/
def appendValue («prefix» : Word → Word) (record : Word → ℕ) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let p := «prefix» z
  let c := cells p
  if i = 0 then inputs p else if i = 1 then maxArity p else if i = 2 then c + 1
  else if i = 3 then 1 else if i = 4 then c
  else
    let row := (i - 5) / rowWidth p
    let fld := (i - 5) % rowWidth p
    if row < c then recordField p row fld else record (pair z (List.replicate fld true))

def appendWidth («prefix» : Word → Word) (record : Word → ℕ) (z : Word) : ℕ :=
  UniformNatTable.width («prefix» z) + cells («prefix» z) + inputs («prefix» z) + maxArity («prefix» z) + 20 +
    (Finset.range (rowWidth («prefix» z))).sup (fun j => record (pair z (List.replicate j true)))

def appendCount («prefix» : Word → Word) (z : Word) : ℕ :=
  5 + rowWidth («prefix» z) * (cells («prefix» z) + 1)

def append («prefix» : Word → Word) (record : Word → ℕ) : Word → Word :=
  UniformNatTable.produce (appendWidth «prefix» record) (appendCount «prefix») (appendValue «prefix» record)

@[polytime] theorem append_mem_FP {«prefix» : Word → Word} {record : Word → ℕ}
    (hp : «prefix» ∈ FP) (hr : UnaryFn record) : append «prefix» record ∈ FP := by
  have hPrefix : (fun u : Word => «prefix» (pairFst u)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP hp
  have hWidth : UnaryFn (fun z => UniformNatTable.width («prefix» z)) :=
    UniformNatTable.width_unary.comp hp
  have hCells : UnaryFn (fun z => cells («prefix» z)) := cells_unary.comp hp
  have hInputs : UnaryFn (fun z => inputs («prefix» z)) := inputs_unary.comp hp
  have hArity : UnaryFn (fun z => maxArity («prefix» z)) := maxArity_unary.comp hp
  have hRowWidth : UnaryFn (fun z => rowWidth («prefix» z)) := rowWidth_unary.comp hp
  have hCellsLift := hCells.lift
  have hInputsLift := hInputs.lift
  have hArityLift := hArity.lift
  have hRowWidthLift := hRowWidth.lift
  have hEmpty : FPPred (fun u : Word => pairSnd u = []) :=
    (FPPred.eq UnaryFn.index (UnaryFn.const 0)).of_iff
      (fun _ => List.length_eq_zero_iff)
  have hField := (UnaryFn.index.sub (UnaryFn.const 5)).mod hRowWidthLift
  have hRecordArg : (fun u : Word => pair (pairFst u)
      (List.replicate (((pairSnd u).length - 5) % rowWidth («prefix» (pairFst u))) true)) ∈ FP :=
    mem_FP_pair Cobham.fstBlock_mem_FP hField.mem_FP
  have hRecord := hr.comp hRecordArg
  have hMax : UnaryFn (fun z => (Finset.range (rowWidth («prefix» z))).sup
      (fun j => record (pair z (List.replicate j true)))) := hRowWidth.bmax hr
  apply UniformNatTable.produce_mem_FP
  · unfold appendWidth; polytime
  · unfold appendCount; polytime
  · unfold appendValue; polytime

/-- Scalar rules for literal and coordinate records use only supplied unary
numbers. Their final field emitters are explicit case distinctions. -/
def literalRule (negative numerator denominator : Word → ℕ) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  if i = 0 then literalTag else if i = 1 then negative z
  else if i = 2 then numerator z else if i = 3 then denominator z else 0

def coordinateRule (coordinate : Word → ℕ) (u : Word) : ℕ :=
  if (pairSnd u).length = 0 then coordinateTag
  else if (pairSnd u).length = 4 then coordinate (pairFst u) else 0

def unaryRule (opcode : ℕ) («prefix» : Word → Word) (u : Word) : ℕ :=
  if (pairSnd u).length = 0 then opcode
  else if (pairSnd u).length = 4 then outputRef («prefix» (pairFst u)) 0 else 0

def binaryRule (opcode : ℕ) («prefix» : Word → Word) (u : Word) : ℕ :=
  if (pairSnd u).length = 0 then opcode
  else if (pairSnd u).length = 4 then outputRef («prefix» (pairFst u)) 0
  else if (pairSnd u).length = 5 then outputRef («prefix» (pairFst u)) 1 else 0

def selectRule («prefix» : Word → Word) (u : Word) : ℕ :=
  if (pairSnd u).length = 0 then selectTag
  else if (pairSnd u).length = 4 then outputRef («prefix» (pairFst u)) 1
  else if (pairSnd u).length = 5 then outputRef («prefix» (pairFst u)) 2
  else if (pairSnd u).length = 6 then outputRef («prefix» (pairFst u)) 0 else 0

def pointerRule («prefix» : Word → Word) (tag output gates : Word → ℕ) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  if i = 0 then pointerTag else if i = 7 then outputs («prefix» z)
  else if i = 8 then gates z else if i = 9 then tag z else if i = 10 then output z
  else if 11 ≤ i then outputRef («prefix» z) (i - 11) else 0

@[polytime] theorem literalRule_unary {negative numerator denominator : Word → ℕ}
    (hs : UnaryFn negative) (hn : UnaryFn numerator) (hd : UnaryFn denominator) :
    UnaryFn (literalRule negative numerator denominator) := by
  unfold literalRule
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0))
    (UnaryFn.const literalTag)
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hs.lift
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 2)) hn.lift
        (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 3)) hd.lift
          (UnaryFn.const 0))))

@[polytime] theorem coordinateRule_unary {coordinate : Word → ℕ} (hj : UnaryFn coordinate) :
    UnaryFn (coordinateRule coordinate) := by
  unfold coordinateRule
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0))
    (UnaryFn.const coordinateTag)
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 4)) hj.lift
      (UnaryFn.const 0))

@[polytime] theorem unaryRule_unary (opcode : ℕ) {«prefix» : Word → Word} (hp : «prefix» ∈ FP) :
    UnaryFn (unaryRule opcode «prefix») := by
  have hPrefix : (fun u : Word => «prefix» (pairFst u)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP hp
  have hOutput := outputRef_unary hPrefix (UnaryFn.const 0)
  unfold unaryRule
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) (UnaryFn.const opcode)
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 4)) hOutput (UnaryFn.const 0))

@[polytime] theorem binaryRule_unary (opcode : ℕ) {«prefix» : Word → Word} (hp : «prefix» ∈ FP) :
    UnaryFn (binaryRule opcode «prefix») := by
  have hPrefix : (fun u : Word => «prefix» (pairFst u)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP hp
  have hOutput0 := outputRef_unary hPrefix (UnaryFn.const 0)
  have hOutput1 := outputRef_unary hPrefix (UnaryFn.const 1)
  unfold binaryRule
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) (UnaryFn.const opcode)
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 4)) hOutput0
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 5)) hOutput1 (UnaryFn.const 0)))

@[polytime] theorem selectRule_unary {«prefix» : Word → Word} (hp : «prefix» ∈ FP) :
    UnaryFn (selectRule «prefix») := by
  have hPrefix : (fun u : Word => «prefix» (pairFst u)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP hp
  have hOutput0 := outputRef_unary hPrefix (UnaryFn.const 0)
  have hOutput1 := outputRef_unary hPrefix (UnaryFn.const 1)
  have hOutput2 := outputRef_unary hPrefix (UnaryFn.const 2)
  unfold selectRule
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) (UnaryFn.const selectTag)
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 4)) hOutput1
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 5)) hOutput2
        (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 6)) hOutput0 (UnaryFn.const 0))))

@[polytime] theorem pointerRule_unary {«prefix» : Word → Word} {tag output gates : Word → ℕ}
    (hp : «prefix» ∈ FP) (ht : UnaryFn tag) (ho : UnaryFn output) (hg : UnaryFn gates) :
    UnaryFn (pointerRule «prefix» tag output gates) := by
  have hPrefix : (fun u : Word => «prefix» (pairFst u)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP hp
  have hOutput := outputRef_unary hPrefix (UnaryFn.index.sub (UnaryFn.const 11))
  unfold pointerRule
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) (UnaryFn.const pointerTag)
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 7)) (outputs_unary.comp hPrefix)
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 8)) hg.lift
        (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 9)) ht.lift
          (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 10)) ho.lift
            (UnaryFn.ite (FPPred.le (UnaryFn.const 11) UnaryFn.index)
              hOutput (UnaryFn.const 0))))))

def literal (n A negative numerator denominator : Word → ℕ) : Word → Word :=
  append (empty n A) (literalRule negative numerator denominator)

def coordinate (n A index : Word → ℕ) : Word → Word :=
  append (empty n A) (coordinateRule index)

@[polytime] theorem literal_mem_FP {n A negative numerator denominator : Word → ℕ}
    (hn : UnaryFn n) (hA : UnaryFn A) (hs : UnaryFn negative) (hNum : UnaryFn numerator)
    (hDen : UnaryFn denominator) : literal n A negative numerator denominator ∈ FP := by
  exact append_mem_FP (empty_mem_FP hn hA) (literalRule_unary hs hNum hDen)

@[polytime] theorem coordinate_mem_FP {n A index : Word → ℕ}
    (hn : UnaryFn n) (hA : UnaryFn A) (hi : UnaryFn index) : coordinate n A index ∈ FP := by
  exact append_mem_FP (empty_mem_FP hn hA) (coordinateRule_unary hi)

end FairDivision.Optimization.UniformRationalPostorder
