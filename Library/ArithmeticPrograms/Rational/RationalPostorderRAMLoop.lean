import ArithmeticPrograms.Rational.RationalPostorderRAM
import Lax109476Proofs.RamFrame

/-!
# Exact bounded execution of the fixed rational instruction loop

The invariant stores every computed postorder value and zeroes in the
unused result suffix. The literal instruction table and all outer control
fields remain unchanged. Earlier-reference scope makes padding invisible,
and the imported exact scalar arithmetic performs each actual transition.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalPostorderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamFrame RationalPostorderExpressions

abbrev Tree := RationalPostorderExpressions.Expr

def «prefix» (ops : List Instruction) (basis i : ℕ) : List ℚ := execute basis (ops.take i) []

@[simp] theorem prefix_length (ops : List Instruction) (basis i : ℕ) (hi : i ≤ ops.length) :
    («prefix» ops basis i).length=i := by simp [«prefix»,execute_length,List.length_take,min_eq_left hi]

@[simp] theorem prefix_zero (ops : List Instruction) (basis : ℕ) : «prefix» ops basis 0=[] := by simp [«prefix»]

theorem prefix_succ (ops : List Instruction) (basis : ℕ) (i : Fin ops.length) :
    «prefix» ops basis (i.val+1) = «prefix» ops basis i.val++[ops[i].eval basis («prefix» ops basis i.val)] := by
  rw [«prefix»,List.take_succ_eq_append_getElem i.isLt,execute_append]
  simp [execute,«prefix»]

theorem execute_extends (basis : ℕ) (ops : List Instruction) (rs : List ℚ) :
    ∃ tail, execute basis ops rs=rs++tail := by
  induction ops generalizing rs with
  | nil => exact ⟨[],by simp⟩
  | cons op ops ih =>
      obtain ⟨tail,h⟩:=ih (rs++[op.eval basis rs])
      exact ⟨op.eval basis rs::tail,by simpa [execute,List.foldl_cons,List.append_assoc] using h⟩

theorem prefix_mem (ops : List Instruction) (basis i : ℕ) (q : ℚ)
    (hq : q ∈ «prefix» ops basis i) : q ∈ execute basis ops [] := by
  obtain ⟨tail,hTail⟩:=execute_extends basis (ops.drop i) («prefix» ops basis i)
  have hFull : execute basis ops []=«prefix» ops basis i++tail := by
    calc
      execute basis ops [] = execute basis (ops.take i ++ ops.drop i) [] :=
        congrArg (fun code => execute basis code []) (List.take_append_drop i ops).symm
      _ = execute basis (ops.drop i) (execute basis (ops.take i) []) :=
        execute_append basis (ops.take i) (ops.drop i) []
      _ = «prefix» ops basis i ++ tail := hTail
  rw [hFull]
  exact List.mem_append_left _ hq

def LoopInvariant (ops : List Instruction) (basis : ℕ) (σ : Env) : Prop :=
  σ.arrs "post.code"=inputWords basis ops ∧
  σ.vars "post.count"=ops.length ∧ σ.vars "post.basis"=basis ∧
  σ.vars "post.pc"≤ops.length ∧
  Represents "post.values" (filled («prefix» ops basis (σ.vars "post.pc")) ops.length) σ

def controls : List String := ["post.pc","post.count","post.basis"]

theorem step_spec (B H basis : ℕ) (ops : List Instruction)
    (hB : 2*H^2+3 < B) (hH : 1 ≤ H)
    (hCount : 6*ops.length+6 < B) (hBasis : basis < B)
    (hWords : ∀ w ∈ inputWords basis ops, w < B)
    (hScope : Scoped 0 ops)
    (hRegisters : ∀ q ∈ execute basis ops [], Height q H)
    (hLiteral : ∀ op ∈ ops, ∀ q, op=Instruction.literal q → Height q H)
    (hVariable : ∀ op ∈ ops, ∀ j, op=Instruction.variable j → j+1 < B) :
    Spec B (fun σ => LoopInvariant ops basis σ ∧ σ.vars "post.pc"<ops.length)
      step (fun σ τ => LoopInvariant ops basis τ ∧ τ.vars "post.pc"=σ.vars "post.pc"+1)
      (200*H.size+1300) := by
  intro σ ⟨⟨hCode,hCountσ,hBasisσ,hPC,hReg⟩,hLt⟩
  let i : Fin ops.length:=⟨σ.vars "post.pc",hLt⟩
  let rs:=filled («prefix» ops basis i.val) ops.length
  let q:=ops[i].eval basis («prefix» ops basis i.val)
  have hLen : rs.length=ops.length:=filled_length _ _ (by rw [prefix_length ops basis i.val i.isLt.le]; omega)
  have hScopePrefix : ops[i].Scoped («prefix» ops basis i.val).length:=by
    rw [prefix_length ops basis i.val i.isLt.le]
    simpa using hScope i
  have hScopeAll : ops[i].Scoped rs.length:=by
    cases hOp:ops[i] <;> simp_all [Instruction.Scoped,hLen]
    all_goals omega
  have hEval : ops[i].eval basis rs=q:=
    Instruction.eval_padding ops[i] basis _ _ hScopePrefix
  have hHeight : ∀ r ∈ rs, Height r H:=by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hRegisters r (prefix_mem ops basis i.val r hr)
    · have hr0 : r=0:=List.mem_replicate.mp hr |>.2
      subst r
      simp [Height]; omega
  have hqHeight : Height q H:=by
    apply hRegisters q
    apply prefix_mem ops basis (i.val+1) q
    rw [prefix_succ ops basis i]
    simp [q]
  have hRead:=spec_with_fields controls (readInstruction_spec B basis ops i hCount hWords)
    (by intro x hx; simp [controls] at hx
        rcases hx with rfl|rfl|rfl <;> decide) (by decide)
  have hHandler:=spec_with_fields controls
    (handler_spec B H basis ops[i] rs hB (by omega) hBasis hScopeAll hHeight
      (hLiteral _ (List.getElem_mem i.isLt)) (hVariable _ (List.getElem_mem i.isLt)))
    (by intro x hx; simp [controls] at hx
        rcases hx with rfl|rfl|rfl <;> decide) (by decide)
  obtain ⟨υ,hReadRun,hSelected,hReadControls,hReadArrays⟩:=hRead σ ⟨hCode,rfl⟩
  have hRegυ : Represents "post.values" rs υ:=by simpa [Represents,hReadArrays,rs] using hReg
  have hBasisυ : υ.vars "post.basis"=basis :=(hReadControls _ (by simp [controls])).trans hBasisσ
  obtain ⟨θ,hHandlerRun,hResult,hHandlerControls,hHandlerArrays⟩:=
    hHandler υ ⟨hSelected,hRegυ,hBasisυ⟩
  have hResultq : FractionOutput q θ := hEval ▸ hResult
  have hPCθ : θ.vars "post.pc"=i.val:=
    (hHandlerControls _ (by simp [controls])).trans (hReadControls _ (by simp [controls]))
  have hRegθ : Represents "post.values" rs θ:=by simpa [Represents,hHandlerArrays] using hRegυ
  have h1 : 1 < B:=by nlinarith
  have hHB : H < B:=by nlinarith
  have hStore:=Lax109476Proofs.RamRationalArrays.storeReduced_spec B "post.values" rs q i.val
    (by rw [hLen]; exact i.isLt) h1 (by have h:=i.isLt; omega)
    (hqHeight.1.trans_lt hHB) (hqHeight.2.trans_lt hHB)
  have hPCInc : i.val+1 < B:=by have h:=i.isLt; omega
  have hSuffix : Spec B
      (fun η => Represents "post.values" rs η ∧ η.vars "post.pc"=i.val ∧ FractionOutput q η)
      (.seq store (.assign "post.pc" (.add (.var "post.pc") (.lit 1))))
      (fun _ τ => Represents "post.values" (rs.set i.val q) τ ∧ τ.vars "post.pc"=i.val+1) 40:=by
    rintro η ⟨hRepη,hPCη,hResultη⟩
    have hiB : i.val < B := by omega
    have ePC : (Lax808846Proofs.Imp.Expr.var "post.pc").evalB B η = some i.val := by
      simpa only [hPCη] using
        (evalB_var (B := B) (σ := η) (x := "post.pc") (by rw [hPCη]; exact hiB))
    let ζ := η.setVar "vec.i" i.val
    have rIndex := Run.assign (x := "vec.i") ePC
    have hRepζ : Represents "post.values" rs ζ := by simpa [Represents,ζ,Env.setVar] using hRepη
    have hResultζ : FractionOutput q ζ := by simpa [ζ,Env.setVar,FractionOutput] using hResultη
    obtain ⟨υ,rStore,hRepυ⟩ := hStore ζ ⟨hRepζ,by simp [ζ,Env.setVar],hResultζ⟩
    have hPCυ : υ.vars "post.pc" = i.val := by
      rw [rStore.frame_var "post.pc" (by decide)]
      simpa [ζ,Env.setVar] using hPCη
    have ePCυ : (Lax808846Proofs.Imp.Expr.var "post.pc").evalB B υ = some i.val := by
      simpa only [hPCυ] using
        (evalB_var (B := B) (σ := υ) (x := "post.pc") (by rw [hPCυ]; exact hiB))
    have eNext := evalB_bin (op := .add) ePCυ (evalB_lit h1) hPCInc
    let τ := υ.setVar "post.pc" (i.val+1)
    have rNext := Run.assign (x := "post.pc") eNext
    refine ⟨τ,?_,?_,?_⟩
    · exact ((rIndex.seq rStore).seq rNext).mono (by
        simp only [Lax808846Proofs.Imp.Expr.size]
        omega)
    · simpa [Represents,τ,Env.setVar] using hRepυ
    · simp [τ,Env.setVar]
  obtain ⟨τ,hSuffixRun,hNewReg,hNewPC⟩:=hSuffix θ ⟨hRegθ,hPCθ,hResultq⟩
  have hRun:Run B step σ τ (200*H.size+1300):=by
    simpa [step] using (hReadRun.seq (hHandlerRun.seq hSuffixRun)).mono (by omega)
  refine ⟨τ,hRun,⟨?_,?_,?_,by rw [hNewPC]; exact Nat.succ_le_of_lt i.isLt,?_⟩,hNewPC⟩
  · exact (hRun.frame_arr "post.code" (by decide)).trans hCode
  · exact (hRun.frame_var "post.count" (by decide)).trans hCountσ
  · exact (hRun.frame_var "post.basis" (by decide)).trans hBasisσ
  · rw [hNewPC,prefix_succ ops basis i,← filled_store _ _ q
      (by rw [prefix_length ops basis i.val i.isLt.le]; exact i.isLt)]
    simpa [rs,prefix_length ops basis i.val i.isLt.le] using hNewReg

/-- The full fixed loop computes every exact rational postorder value. -/
theorem loop_spec (B H basis : ℕ) (ops : List Instruction)
    (hB : 2*H^2+3 < B) (hH : 1 ≤ H)
    (hCount : 6*ops.length+6 < B) (hBasis : basis < B)
    (hWords : ∀ w ∈ inputWords basis ops, w < B)
    (hScope : Scoped 0 ops)
    (hRegisters : ∀ q ∈ execute basis ops [], Height q H)
    (hLiteral : ∀ op ∈ ops, ∀ q, op=Instruction.literal q → Height q H)
    (hVariable : ∀ op ∈ ops, ∀ j, op=Instruction.variable j → j+1 < B) :
    Spec B (fun σ => σ.arrs "post.code"=inputWords basis ops ∧
      σ.vars "post.count"=ops.length ∧ σ.vars "post.basis"=basis ∧
      Represents "post.values" (List.replicate ops.length 0) σ)
      loop (fun _ τ => Represents "post.values" (execute basis ops []) τ ∧
        τ.vars "post.count"=ops.length ∧ τ.vars "post.basis"=basis)
      ((200*H.size+1304)*ops.length+6) := by
  have hLoop:=Spec.forRangeZero "post.pc" "post.count" (LoopInvariant ops basis) ops.length
    (200*H.size+1300) (by omega) (fun _ h=>h.2.2.2.1) (fun _ h=>h.2.1)
    (step_spec B H basis ops hB hH hCount hBasis hWords hScope hRegisters hLiteral hVariable)
  intro σ ⟨hCode,hCountσ,hBasisσ,hReg⟩
  have hInit : LoopInvariant ops basis (σ.setVar "post.pc" 0) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [Env.setVar] using hCode
    · simpa [Env.setVar] using hCountσ
    · simpa [Env.setVar] using hBasisσ
    · simp [Env.setVar]
    · simpa [Env.setVar,filled,Represents] using hReg
  obtain ⟨τ,hRun,hI,hEnd⟩ := hLoop σ hInit
  refine ⟨τ,hRun,?_,hI.2.1,hI.2.2.1⟩
  simpa [filled,«prefix»,hEnd,execute_length] using hI.2.2.2.2

end FairDivision.Optimization.RationalPostorderRAM
