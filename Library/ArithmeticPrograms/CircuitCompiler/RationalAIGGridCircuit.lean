import ArithmeticPrograms.CircuitCompiler.RationalAIGGridInput

/-!
# Concrete scoped Boolean circuits for rational grid programs

This is a constructor, not a circuit-existence assertion: it creates the
literal input atoms, compiles the actual shared instruction array, and
translates the resulting Std AIG into the certificate's scoped circuit.
Boolean rational outputs are read from their numerator's low bit. The width
is supplied as an explicit resource parameter, allowing the field source to
use its closed polynomial width bound rather than recomputing rawWidth.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGGridCircuit

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros FairDivision.FE FairDivision.FE.Hardness

variable {N outputs cells : ℕ}

def built (p : Program N outputs cells) (M W : ℕ) :
    (Fin outputs → FractionRegister (workingWidth W)) × AIG (Fin (N * M.size)) :=
  let input := RationalAIGGridInput.atomPrefix (N * M.size) (N * M.size) AIG.empty
  RationalAIGProgram.compile p (RationalAIGGridInput.inputRegisters input.2 input.1) input.2

def gateCount (p : Program N outputs cells) (M W : ℕ) : ℕ :=
  2 * (built p M W).2.decls.size

def outputRef (p : Program N outputs cells) (M W : ℕ) (o : Fin outputs) :
    AIG.Ref (built p M W).2 :=
  readRef (built p M W).2 (((built p M W).1 o).numerator ⟨0, by unfold workingWidth; omega⟩)

def circuit (p : Program N outputs cells) (M W : ℕ) :
    BoolCircuit (N * M.size) outputs (gateCount p M W) :=
  AIGBoolCircuit.toBoolCircuit (built p M W).2 (outputRef p M W)

theorem circuit_scoped (p : Program N outputs cells) (M W : ℕ) :
    (circuit p M W).WellScoped := AIGBoolCircuit.wellScoped _ _

def source (p : Program N N cells) (M W : ℕ) : StrongSpernerCircuit N M (gateCount p M W) :=
  ⟨circuit p M W, circuit_scoped p M W⟩

theorem gateCount_bound (p : Program N outputs cells) (M W : ℕ) :
    gateCount p M W ≤ 2 * (1 + N * M.size +
      1024 * primitiveBudget (workingWidth W) * (p.operationCost + 1) ^ 2) := by
  let input := RationalAIGGridInput.atomPrefix (N * M.size) (N * M.size) AIG.empty
  have hi := RationalAIGGridInput.atomPrefix_size (N * M.size) (N * M.size)
    (AIG.empty : AIG (Fin (N * M.size)))
  have hp := RationalAIGProgram.compile_size p
    (RationalAIGGridInput.inputRegisters (w := workingWidth W) input.2 input.1) input.2
  change input.2.decls.size ≤ _ at hi
  norm_num [AIG.empty] at hi
  change 2 * (RationalAIGProgram.compile p
    (RationalAIGGridInput.inputRegisters (w := workingWidth W) input.2 input.1) input.2).2.decls.size ≤ _
  omega

theorem built_correct (p : Program N outputs cells) (hp : p.WellScoped)
    (M : ℕ) (hM : 2 ≤ M) (W0 W : ℕ) (hW : p.rawWidth W0 ≤ W)
    (x : Fin N → Fin M)
    (hInput : ∀ j, (gridCoordinate M hM (x j).val).width ≤ W0) (o : Fin outputs) :
    RepresentsFraction (built p M W).2 (strongSpernerCircuitPointInput x)
      ((built p M W).1 o) (encode (p.evalGrid M hM x o)) := by
  let input := RationalAIGGridInput.atomPrefix (N * M.size) (N * M.size) AIG.empty
  have hAtoms : ∀ j, RepresentsBit input.2 (strongSpernerCircuitPointInput x)
      (input.1 j) (strongSpernerCircuitPointInput x j) := by
    intro j
    exact (RationalAIGGridInput.atomPrefix_correct (N * M.size) (N * M.size)
      AIG.empty (strongSpernerCircuitPointInput x)).2 j j.isLt
  have hRegisters := RationalAIGGridInput.inputRegisters_correct
    (w := workingWidth W) input.2 input.1 hM x hAtoms
  have hOne : 1 ≤ W := (RationalAIGProgram.one_le_rawWidth p W0).trans hW
  exact RationalAIGProgram.compile_correct_of_width p hp W hOne _ input.2
    (strongSpernerCircuitPointInput x) (fun j => gridCoordinate M hM (x j).val)
    hRegisters (fun i => (RationalAIGProgram.evalCell_le_rawWidth p hp _ W0 hInput i).trans hW) o

/-- Boolean output correctness for every actual bounded grid point. -/
theorem circuit_eval (p : Program N outputs cells) (hp : p.WellScoped)
    (M : ℕ) (hM : 2 ≤ M) (W0 W : ℕ) (hW : p.rawWidth W0 ≤ W)
    (x : Fin N → Fin M)
    (hInput : ∀ j, (gridCoordinate M hM (x j).val).width ≤ W0)
    (label : Bool) (o : Fin outputs)
    (hOutput : p.evalGrid M hM x o = Fraction.ofBool label) :
    (circuit p M W).eval (strongSpernerCircuitPointInput x) o = label := by
  have h := built_correct p hp M hM W0 W hW x hInput o
  rw [hOutput] at h
  refine (AIGBoolCircuit.eval (built p M W).2 (outputRef p M W)
    (strongSpernerCircuitPointInput x) o).trans ?_
  change denoteWire (built p M W).2 (strongSpernerCircuitPointInput x)
    (((built p M W).1 o).numerator ⟨0, by unfold workingWidth; omega⟩) = label
  rw [h.2.1.2 ⟨0, by unfold workingWidth; omega⟩]
  cases label <;> simp [encode, Fraction.ofBool, Fraction.one, Fraction.zero,
    BitVec.getLsbD_ofNat, workingWidth]

/-- The standard input width discharges every grid-input premise. -/
theorem source_rawLabel (p : Program N N cells) (hp : p.WellScoped)
    (M : ℕ) (hM : 2 ≤ M) (W : ℕ) (hW : p.rawWidth (M.size + 2) ≤ W)
    (labels : (Fin N → Fin M) → Fin N → Bool)
    (hLabels : ∀ x o, p.evalGrid M hM x o = Fraction.ofBool (labels x o))
    (x : Fin N → Fin M) (o : Fin N) :
    (source p M W).rawLabel x o = labels x o :=
  circuit_eval p hp M hM (M.size + 2) W hW x
    (fun j => gridCoordinate_width M hM _ (x j).isLt) _ o (hLabels x o)

end FairDivision.Optimization.RationalAIGGridCircuit
