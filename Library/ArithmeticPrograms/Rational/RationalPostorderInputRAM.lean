import Mathlib.Data.List.GetD
import ArithmeticPrograms.Rational.RationalPostorderRAMLoop
import ArithmeticPrograms.RAM.FixedAgentCandidateFrameSliceRAM
import Lax109476Proofs.RamEncoding

/-!
# Complete literal input/output program for rational expression evaluation

The physical word-list input is `[basis,instructionCount] ++ sixWordRows`.
One fixed reader loads this entire literal frame. The evaluator initializes
its own result arrays, runs the actual instruction loop, loads its last
reduced result and emits exactly one canonical rational triple.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalPostorderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface Lax109476Proofs.RationalArithmeticBounds
open RationalPostorderExpressions

abbrev TreeInput := RationalPostorderExpressions.Expr × ℕ

def words (a : TreeInput) : List ℕ := a.1.inputWords a.2

def extent (a : TreeInput) (name : String) : ℕ :=
  if name="post.code" then (words a).length
  else if name ∈ ["post.values.s","post.values.n","post.values.d"] then a.1.size else 0

def prepare : Com := .seq (.assign "post.basis" (.get "post.code" (.lit 0)))
  (.assign "post.count" (.get "post.code" (.lit 1)))

/-- Actual fixed program, independent of expression syntax and dimensions. -/
def program : Com := .seq (FairDivision.FE.CandidateFrameSliceRAM.loadFrame "post.code")
  (.seq prepare (.seq evaluate Lax109476Proofs.RamEncoding.writeReducedFraction))

def cost (N H : ℕ) : ℕ := (200*H.size+1500)*N+200

private theorem literal_of_instructions (e : Tree) (start H : ℕ)
    (h : e.LiteralsBounded H) :
    ∀ op ∈ e.instructions start, ∀ q, op=Instruction.literal q → Height q H := by
  induction e generalizing start with
  | literal r =>
      intro op hop q he
      simp only [RationalPostorderExpressions.Expr.instructions,List.mem_singleton] at hop
      subst op
      cases hop
      exact h
  | «variable» j =>
      intro op hop q he
      simp [RationalPostorderExpressions.Expr.instructions] at hop
      subst op
      cases hop
  | neg e ih =>
      intro op hop q he
      rcases List.mem_append.mp hop with hop | hop
      · exact ih start h op hop q he
      · simp at hop
        subst op
        cases hop
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      intro op hop q he
      rcases List.mem_append.mp hop with hop | hop
      · rcases List.mem_append.mp hop with ha | hb
        · exact iha start h.1 op ha q he
        · exact ihb (start+a.size) h.2 op hb q he
      · simp at hop
        subst op
        cases hop

/-- Whole loaded-code evaluation, with no expression evaluator premise. -/
theorem evaluate_tree_spec (B H basis : ℕ) (e : Tree)
    (hB : 2*(heightBase H^e.size)^2+3 < B)
    (hH : 1 ≤ H) (hCount : 6*e.size+6 < B) (hBasis : basis < B)
    (hWords : ∀ w ∈ e.inputWords basis, w+1 < B)
    (hLiterals : e.LiteralsBounded H) :
    Spec B (fun σ => σ.arrs "post.code"=e.inputWords basis ∧
      σ.vars "post.count"=e.size ∧ σ.vars "post.basis"=basis ∧
      (σ.arrs "post.values.s").length=e.size ∧
      (σ.arrs "post.values.n").length=e.size ∧
      (σ.arrs "post.values.d").length=e.size)
      evaluate (fun _ τ => FractionOutput (e.eval basis) τ)
      (cost e.size (heightBase H^e.size)-20) := by
  let M:=heightBase H^e.size
  let ops:=e.instructions 0
  have hM : 1 ≤ M:=by have h:=heightBase_two_le H; exact Nat.one_le_pow _ _ (by omega)
  have hHM : H ≤ M:=by
    have hBase : H ≤ heightBase H:=by unfold heightBase; omega
    exact hBase.trans (Nat.le_self_pow (Nat.ne_of_gt e.size_pos) (heightBase H))
  have h1 : 1 < B:=by nlinarith
  have hMB : M < B:=by dsimp [M]; nlinarith
  have hScope:=e.instructions_scoped 0
  have hExecute : execute basis ops [] = e.values basis := by
    simpa only [ops,List.length_nil,List.nil_append] using e.execute_instructions basis []
  have hRegisters : ∀ q ∈ execute basis ops [], Height q M:=by
    rw [hExecute]
    exact e.values_height basis H hLiterals
  have hLiteral : ∀ op ∈ ops, ∀ q, op=Instruction.literal q → Height q M:=by
    intro op hop q he
    exact height_mono q (literal_of_instructions e 0 H hLiterals op hop q he) hHM
  have hVariable : ∀ op ∈ ops, ∀ j, op=Instruction.variable j → j+1 < B:=by
    intro op hop j he
    have hField : j ∈ code ops:=by
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      simp [he,Instruction.words]
    exact hWords j (by exact List.mem_append_right _ hField)
  have hLoop:=loop_spec B M basis ops hB hM (by simpa [ops] using hCount) hBasis
    (fun w hw=>by have h:=hWords w hw; omega) hScope hRegisters hLiteral hVariable
  intro σ ⟨hCode,hN,hBasisσ,hS,hNum,hDen⟩
  let υ:=σ.setVar "vec.n" e.size
  have hAssign:Run B (.assign "vec.n" (.var "post.count")) σ υ 2:=by
    apply Run.assign
    simpa [hN] using evalB_var (B:=B) (σ:=σ) (x:="post.count") (by omega)
  obtain ⟨θ,hZero,hZeros,hZeroN,hZeroFrame⟩:=
    Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B e.size "post.values" (by omega) h1
      υ ⟨by simpa [υ] using hS,by simpa [υ] using hNum,by simpa [υ] using hDen,by simp [υ]⟩
  have hInit:=hAssign.seq hZero
  have hCodeθ : θ.arrs "post.code"=inputWords basis ops:=
    (hInit.frame_arr _ (by decide)).trans hCode
  have hNθ : θ.vars "post.count"=ops.length:=by
    simpa [ops] using (hInit.frame_var _ (by decide)).trans hN
  have hBasisθ : θ.vars "post.basis"=basis:=
    (hInit.frame_var _ (by decide)).trans hBasisσ
  obtain ⟨ξ,hLoopRun,hValues,hCountξ,hBasisξ⟩:=hLoop θ ⟨hCodeθ,hNθ,hBasisθ,by simpa [ops] using hZeros⟩
  have hResultIndex : e.size-1 < (execute basis ops []).length:=by
    simpa only [execute_length,ops,RationalPostorderExpressions.Expr.instructions_length,
      List.length_nil,Nat.zero_add] using Nat.sub_lt e.size_pos (by decide : 0 < 1)
  have hResult : (execute basis ops [])[e.size-1]=e.eval basis := by
    have h : (execute basis ops []).getD (e.size-1) 0 = e.eval basis := by
      simpa only [ops,List.length_nil,Nat.zero_add] using e.result_correct basis []
    rw [List.getD_eq_getElem _ _ hResultIndex] at h
    exact h
  have hLoad:=Lax109476Proofs.RamArrayResult.load_spec B "post.values" (execute basis ops [])
    (e.size-1) hResultIndex h1 (by omega)
    (by rw [hResult]; exact (e.eval_height basis H hLiterals).1.trans_lt hMB)
    (by rw [hResult]; exact (e.eval_height basis H hLiterals).2.trans_lt hMB)
  have hFinish:Spec B
      (fun η => Represents "post.values" (execute basis ops []) η ∧ η.vars "post.count"=e.size)
      finish (fun _ τ => FractionOutput (e.eval basis) τ) 20:=by
    intro η hη
    run_vcg [hLoad]
    all_goals simp_all [finish,Env.setVar,Represents,hResult]
    all_goals omega
  obtain ⟨τ,hFinishRun,hOutput⟩:=hFinish ξ ⟨hValues,by simpa [ops] using hCountξ⟩
  have hInitRun : Run B «initialize» σ θ (33*e.size+20) := by
    apply hInit.mono
    omega
  have hLoopRun' : Run B loop θ ξ ((200*M.size+1304)*e.size+6) := by
    simpa only [ops,RationalPostorderExpressions.Expr.instructions_length] using hLoopRun
  have hTail : Run B (.seq loop finish) θ τ
      (((200 * M.size + 1304) * e.size + 6) + 20) :=
    Run.seq (c := loop) (d := finish) hLoopRun' hFinishRun
  have hFull : Run B (.seq «initialize» (.seq loop finish)) σ τ
      ((33 * e.size + 20) + (((200 * M.size + 1304) * e.size + 6) + 20)) :=
    Run.seq (c := «initialize») (d := .seq loop finish) hInitRun hTail
  have hClock :
      (33 * e.size + 20) + (((200 * M.size + 1304) * e.size + 6) + 20) ≤
        cost e.size M - 20 := by
    apply Nat.le_sub_of_add_le
    dsimp only [cost]
    nlinarith only []
  have hBounded : Run B (.seq «initialize» (.seq loop finish)) σ τ
      (cost e.size M - 20) := Run.mono hFull hClock
  refine ⟨τ, ?_, hOutput⟩
  simpa only [evaluate] using hBounded

/-- The public program consumes its complete physical frame and emits the
canonical exact rational result, starting with allocated but uninitialized
private arrays. -/
theorem program_spec (B H : ℕ) (a : TreeInput)
    (hB : 2*(heightBase H^a.1.size)^2+3 < B) (hH : 1 ≤ H)
    (hCount : 6*a.1.size+6 < B) (hWords : ∀ w ∈ words a, w+1 < B)
    (hLiterals : a.1.LiteralsBounded H) :
    Spec B (fun σ => σ=initEnv (extent a) ((words a).length::words a))
      program (fun _ τ => τ.out=Lax109476.RationalEncoding.encodeRational (a.1.eval a.2))
      (cost a.1.size (heightBase H^a.1.size)+12*(words a).length+100) := by
  have hLength : (words a).length < B:=by simp [words,RationalPostorderExpressions.Expr.inputWords,inputWords]; omega
  have hBasis : a.2 < B:=by have h:=hWords a.2 (by simp [words,RationalPostorderExpressions.Expr.inputWords,inputWords]); omega
  have hReader:=FairDivision.FE.CandidateFrameSliceRAM.loadFrame_spec B "post.code" (words a)
    hLength (fun w hw=>by have h:=hWords w hw; omega)
  have hReaderFrame : Spec B
      (fun σ => σ.arrs "post.code" = List.replicate (words a).length 0 ∧
        σ.inp = (words a).length :: words a ∧
        (σ.arrs "post.values.s").length = a.1.size ∧
        (σ.arrs "post.values.n").length = a.1.size ∧
        (σ.arrs "post.values.d").length = a.1.size)
      (FairDivision.FE.CandidateFrameSliceRAM.loadFrame "post.code")
      (fun σ τ => τ.arrs "post.code" = words a ∧ τ.inp = [] ∧
        τ.out = σ.out ∧ τ.vars "minor.n" = (words a).length ∧
        (τ.arrs "post.values.s").length = a.1.size ∧
        (τ.arrs "post.values.n").length = a.1.size ∧
        (τ.arrs "post.values.d").length = a.1.size)
      (12*(words a).length+9) := by
    intro σ ⟨hCode,hInput,hS,hN,hD⟩
    obtain ⟨τ,hr,hLoaded,hEmpty,hOut,hLength⟩ := hReader σ ⟨hCode,hInput⟩
    refine ⟨τ,hr,hLoaded,hEmpty,hOut,hLength,?_,?_,?_⟩
    · rw [hr.frame_arr "post.values.s" (by decide)]
      exact hS
    · rw [hr.frame_arr "post.values.n" (by decide)]
      exact hN
    · rw [hr.frame_arr "post.values.d" (by decide)]
      exact hD
  have hEval := evaluate_tree_spec B H a.2 a.1 hB hH hCount hBasis hWords hLiterals
  have hEvalFrame : Spec B
      (fun σ => σ.arrs "post.code" = a.1.inputWords a.2 ∧
        σ.vars "post.count" = a.1.size ∧ σ.vars "post.basis" = a.2 ∧
        (σ.arrs "post.values.s").length = a.1.size ∧
        (σ.arrs "post.values.n").length = a.1.size ∧
        (σ.arrs "post.values.d").length = a.1.size)
      evaluate (fun σ τ => FractionOutput (a.1.eval a.2) τ ∧ τ.out = σ.out)
      (cost a.1.size (heightBase H^a.1.size)-20) := by
    intro σ hσ
    obtain ⟨τ,hr,hResult⟩ := hEval σ hσ
    exact ⟨τ,hr,hResult,hr.out_eq (by decide)⟩
  have hOutput:=Lax109476Proofs.RamEncoding.writeReducedFraction_spec B (a.1.eval a.2)
    (by nlinarith) ((a.1.eval_height a.2 H hLiterals).1.trans_lt (by nlinarith))
    ((a.1.eval_height a.2 H hLiterals).2.trans_lt (by nlinarith))
  rintro σ rfl
  run_vcg [hReaderFrame,hEvalFrame,hOutput]
  all_goals simp_all [program,prepare,extent,words,RationalPostorderExpressions.Expr.inputWords,inputWords,initEnv,
    Env.setVar,RationalPostorderExpressions.Expr.instructions_length,List.length_flatMap,Instruction.words_length]
  all_goals omega

end FairDivision.Optimization.RationalPostorderRAM
