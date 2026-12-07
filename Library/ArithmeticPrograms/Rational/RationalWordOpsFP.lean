import ArithmeticPrograms.Machines.RationalPostorderTM2
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Complexitylib.Tactic.PolyTime

/-! Binary arithmetic on the exact reduced rational spelling used in LP tables. -/
set_option autoImplicit false
namespace FairDivision.Optimization.RationalWordOpsFP
open Complexity BooleanWordCodecsTM2 Lax759944.BinaryWordEncoding
open Lax109476.RationalEncoding RationalPostorderExpressions

abbrev Word := List Bool
def block (xs : List ℕ) : Word := encodeSymbols (encode xs)
def rat (q : ℚ) : Word := block (encodeRational q)
inductive Op | add | sub | mul
def Op.eval : Op → ℚ → ℚ → ℚ | .add => (·+·) | .sub => (·-·) | .mul => (·*·)
def Op.tag : Op → ℕ | .add => 3 | .sub => 4 | .mul => 5
def source (op : Op) (x y : Word) : Word :=
  block [0,3,0,0,0] ++ x ++ block [0,0,0] ++ y ++ block [op.tag,0,1,0,0,1]
private noncomputable def machine : FiniteTM2.FiniteComputer
    (fun a : RationalPostorderRAM.TreeInput => encode (RationalPostorderRAM.words a))
    encode (fun a => encodeRational (a.1.eval a.2)) :=
  Classical.choice (PolytimeDomainTransport.finiteChangeOutput RationalPostorderRAM.finitePolytime (fun _ => rfl))
noncomputable def run (op : Op) (x y : Word) : Word :=
  FiniteNaturalWordFP.symbolRun machine (source op x y)

theorem run_mem_FP (op : Op) {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun z => run op (f z) (g z)) ∈ FP := by
  have h := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP (block [0,3,0,0,0])) hf)
    (constFn_mem_FP (block [0,0,0]))) hg) (constFn_mem_FP (block [op.tag,0,1,0,0,1]))
  exact mem_FP_comp h (FiniteNaturalWordFP.symbolRun_mem_FP _ )

theorem run_rat (op : Op) (a b : ℚ) : run op (rat a) (rat b) = rat (op.eval a b) := by
  let e : Expr := match op with
    | .add => .add (.literal a) (.literal b)
    | .sub => .sub (.literal a) (.literal b)
    | .mul => .mul (.literal a) (.literal b)
  let T := machine
  have serial : source op (rat a) (rat b) = block (RationalPostorderRAM.words (e,0)) := by
    have app (x y : List ℕ) : block x ++ block y = block (x++y) := by
      simp [block,encodeSymbols,encode,List.flatMap_append]
    simp only [source,rat,app]
    congr 1
    cases op <;> simp [RationalPostorderRAM.words, e, Expr.inputWords, inputWords,code,
      Expr.instructions,Expr.size,Instruction.words,Op.tag,encodeRational]
  have h := FiniteNaturalWordFP.symbolRun_agreement T (e,0)
  rw [run,serial]
  change FiniteNaturalWordFP.symbolRun T (block (RationalPostorderRAM.words (e,0)))=_
  rw [show FiniteNaturalWordFP.symbolRun T (block (RationalPostorderRAM.words (e,0)))=rat (e.eval 0) from h]
  cases op <;> rfl

end FairDivision.Optimization.RationalWordOpsFP
