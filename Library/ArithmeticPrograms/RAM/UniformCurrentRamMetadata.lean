import FairDivision.Computation.Optimization.Convexity.ImpProgramResources
import ArithmeticPrograms.RAM.UniformRamInterpreterPushBound
import Lax759944Proofs.TapeRamBufferedLegacy
import Lax759944Proofs.CellToMicrocode

/-!
# Uniform metadata for the actual current-RAM simulation pipeline

This is the concrete source translation used by the finite TM2 witnesses:
current RAM → buffered native-input RAM → legacy cell RAM → accumulator
microcode. The buffered prelude has twenty instructions, each current
instruction occupies eighteen slots, the terminal halt occupies one, and
the accumulator translation triples the resulting length. Jump targets are
finite control, so they do not increase the numeric operand bound.

The resulting interpreter program length, numeric argument bound and exact
middle-program push sum are bounded by absolute polynomials in the original
source metadata. There is no hypothetical alternative interpreter here.
Source writing only; Lean has not been invoked.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformCurrentRamMetadata

open ImpProgramResources
open Lax759944Proofs Lax759944Proofs.RamToTM

/-- Exact native-input translation already used by the certificate. -/
def microcode (p : Lax808846.Ram.Program) : Microcode.Program :=
  CellToMicrocode.compile (TapeRamBufferedLegacy.lower 1 p)

/-- The native input-buffer snapshot uses no source-dependent extra code. -/
@[simp] theorem length_eq (p : Lax808846.Ram.Program) :
    (microcode p).length = 54*p.length+63 := by
  simp only [microcode,CellToMicrocode.compile_length,TapeRamBufferedLegacy.lower,
    LegacyRamProjection.eraseProgram,List.length_map,TapeRamBufferedCompiler.compile_length,
    TapeRamBufferedCompiler.location]
  omega

private theorem prelude_arguments (K : ℕ) :
    ArgumentsFit (K+67) (TapeRamBufferedCompiler.prelude 1) := by
  simp [ArgumentsFit,TapeRamBufferedCompiler.prelude,TapeRamVirtualCompiler.prelude,
    TapeRamBufferedCompiler.oneRegister,TapeRamBufferedCompiler.baseRegister,
    TapeRamBufferedCompiler.zeroRegister,TapeRamBufferedCompiler.headerRegister,
    TapeRamBufferedCompiler.lengthRegister,TapeRamBufferedCompiler.cursorRegister,
    TapeRamBufferedCompiler.remainingRegister,TapeRamBufferedCompiler.temporaryRegister,
    TapeRamVirtualCompiler.resultRegister,TapeRamVirtualCompiler.twoRegister,dataArgument]

/-- Source data addresses and literals are copied as data; all new numerical
literals are at most 67. Locations containing pc or programLength are jumps. -/
private theorem body_arguments (K programLength pc : ℕ) (i : Lax808846.Ram.Instr)
    (hi : dataArgument i ≤ K) :
    ArgumentsFit (K+67) (TapeRamBufferedCompiler.body programLength pc i) := by
  cases i <;>
    simp [ArgumentsFit,TapeRamBufferedCompiler.body,TapeRamBufferedCompiler.readBody,
      TapeRamBufferedCompiler.inputLoadBody,TapeRamVirtualCompiler.body,
      TapeRamVirtualCompiler.readCell,TapeRamVirtualCompiler.writeCell,
      TapeRamBufferedCompiler.lengthRegister,TapeRamBufferedCompiler.cursorRegister,
      TapeRamBufferedCompiler.remainingRegister,TapeRamBufferedCompiler.temporaryRegister,
      TapeRamBufferedCompiler.baseRegister,TapeRamBufferedCompiler.oneRegister,
      TapeRamBufferedCompiler.zeroRegister,TapeRamVirtualCompiler.resultRegister,
      TapeRamVirtualCompiler.addressRegister,TapeRamVirtualCompiler.twoRegister,
      dataArgument] at hi ⊢ <;> omega

private theorem paddedBody_arguments (K programLength pc : ℕ) (i : Lax808846.Ram.Instr)
    (hi : dataArgument i ≤ K) :
    ArgumentsFit (K+67) (TapeRamBufferedCompiler.paddedBody programLength pc i) := by
  rw [TapeRamBufferedCompiler.paddedBody, argumentsFit_append]
  constructor
  · exact body_arguments K programLength pc i hi
  · intro j hj
    have heq := (List.mem_replicate.mp hj).2
    subst j
    simp [dataArgument] <;> omega

private theorem branch_arguments (K pc : ℕ) (i : Lax808846.Ram.Instr) :
    ArgumentsFit (K+67) (TapeRamBufferedCompiler.branch pc i) := by
  cases i <;> simp [ArgumentsFit,TapeRamBufferedCompiler.branch,
    TapeRamVirtualCompiler.resultRegister,dataArgument] <;> omega

private theorem blocks_arguments (K programLength pc : ℕ) (p : Lax808846.Ram.Program)
    (hp : ArgumentsFit K p) :
    ArgumentsFit (K+67) (TapeRamBufferedCompiler.blocks programLength pc p) := by
  revert hp
  induction p generalizing pc with
  | nil => intro hp; simp [TapeRamBufferedCompiler.blocks,ArgumentsFit]
  | cons i p ih =>
      intro hp
      have hi : dataArgument i ≤ K := hp i (by simp)
      have hRest : ArgumentsFit K p := fun j hj => hp j (by simp [hj])
      simp only [TapeRamBufferedCompiler.blocks,TapeRamBufferedCompiler.block,
        argumentsFit_append]
      exact ⟨⟨paddedBody_arguments K programLength pc i hi,branch_arguments K pc i⟩,
        ih (pc+1) hRest⟩

/-- Explicit numeric data bound after the actual protected input-buffer pass. -/
theorem buffered_arguments (K : ℕ) (p : Lax808846.Ram.Program)
    (hp : ArgumentsFit K p) :
    ArgumentsFit (K+67) (TapeRamBufferedCompiler.compile 1 p) := by
  simp only [TapeRamBufferedCompiler.compile,argumentsFit_append]
  refine ⟨⟨prelude_arguments K,blocks_arguments K p.length 0 p hp⟩,?_⟩
  simp [ArgumentsFit,dataArgument]

/-- The actual cell-to-accumulator pass introduces only zero literals.
Its threefold jump labels remain excluded by instrArgument. -/
private theorem erased_block_arguments (i : Lax808846.Ram.Instr) :
    ∀ j ∈ CellToMicrocode.block (LegacyRamProjection.eraseInstr i),
      instrArgument j ≤ dataArgument i := by
  cases i <;>
    simp [CellToMicrocode.block,CellToMicrocode.lower,LegacyRamProjection.eraseInstr,
      instrArgument,operandArgument,dataArgument] <;> omega

/-- Every accumulator instruction has an actual numeric operand at most the
source data bound plus the fixed input-buffer constant. -/
theorem instruction_argument_le (K : ℕ) (p : Lax808846.Ram.Program)
    (hp : ArgumentsFit K p) (j : Microcode.Instr) (hj : j∈microcode p) :
    instrArgument j ≤ K+67 := by
  unfold microcode TapeRamBufferedLegacy.lower CellToMicrocode.compile at hj
  obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp hj
  obtain ⟨current,hCurrent,hErase⟩ := List.mem_map.mp hi
  subst i
  exact (erased_block_arguments current j hj).trans
    (buffered_arguments K p hp current hCurrent)

private theorem programArgumentBound_le_of_forall (p : Microcode.Program) (K : ℕ)
    (h : ∀ i∈p,instrArgument i≤K) : programArgumentBound p ≤ K := by
  revert h
  induction p with
  | nil => intro h; simp [programArgumentBound]
  | cons i p ih =>
      intro h
      have hi:=h i (by simp)
      have hRest:=ih (fun j hj=>h j (by simp [hj]))
      simpa only [programArgumentBound,List.map_cons,List.foldr_cons,max_le_iff] using
        And.intro hi hRest

/-- Uniform finite-control operand cap for the literal translated program. -/
theorem argumentBound_le (K : ℕ) (p : Lax808846.Ram.Program)
    (hp : ArgumentsFit K p) : programArgumentBound (microcode p) ≤ K+67 :=
  programArgumentBound_le_of_forall _ _ (instruction_argument_le K p hp)

/-- The exact translated metadata used by the finite interpreter is linear
in the ordinary current-RAM program length and source operand cap. -/
theorem metadata_sum_le (K : ℕ) (p : Lax808846.Ram.Program)
    (hp : ArgumentsFit K p) :
    (microcode p).length+programArgumentBound (microcode p)+2 ≤
      132*(p.length+K+1) := by
  rw [length_eq]
  have h:=argumentBound_le K p hp
  omega

/-- Direct source-metadata bound for the actual interpreter cleanup factor. -/
theorem middle_pushBound (K : ℕ) (p : Lax808846.Ram.Program)
    (hp : ArgumentsFit K p) :
    programPushBound (middleProgram (microcode p)
      (programArgumentBound (microcode p)) le_rfl) ≤
      UniformRamInterpreterPushBound.pushConstant*(132*(p.length+K+1))^4 := by
  apply (UniformRamInterpreterPushBound.middle_programPushBound_le
    (microcode p) (programArgumentBound (microcode p)) le_rfl).trans
  gcongr
  exact metadata_sum_le K p hp

open Lax808846Proofs.Imp Lax808846Proofs.Compile

/-- Full syntax metadata for the actual automatic-layout IMP compiler,
protected native-input lowering and accumulator translation. The two source
rulers distinguish literal magnitude from syntax weight. -/
theorem command_resources (c : Lax808846Proofs.Imp.Com) :
    let p := compileProgram (Lax109476Proofs.RamAutomaticLayout.layout c) c
    let S := Com.literalBound c+Com.weight c+1
    (microcode p).length ≤ 1000*S ∧
      programArgumentBound (microcode p) ≤ 1000*S ∧
      programPushBound (middleProgram (microcode p)
        (programArgumentBound (microcode p)) le_rfl) ≤
        UniformRamInterpreterPushBound.pushConstant*(3000*S)^4 := by
  dsimp
  let p:=compileProgram (Lax109476Proofs.RamAutomaticLayout.layout c) c
  let K:=Com.literalBound c+3*Com.weight c+10
  let S:=Com.literalBound c+Com.weight c+1
  obtain ⟨hLength,hArguments,hLayout⟩:=compileProgram_resources c
  have hL:(microcode p).length≤1000*S:=by
    rw [length_eq]
    dsimp [p,S]
    omega
  have hA:programArgumentBound (microcode p)≤1000*S:=by
    have h:=argumentBound_le K p hArguments
    dsimp [K,S] at *
    omega
  refine ⟨hL,hA,?_⟩
  apply (UniformRamInterpreterPushBound.middle_programPushBound_le
    (microcode p) (programArgumentBound (microcode p)) le_rfl).trans
  have hS:1≤S:=by dsimp [S]; omega
  gcongr
  omega

end FairDivision.Optimization.UniformCurrentRamMetadata
