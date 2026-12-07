import ArithmeticPrograms.CircuitCompiler.UniformCompilerLeafCorrectness

/-!
# Exact uniform source correctness for every fixed arithmetic template

This theorem identifies the complete emitted graph/cache and raw result with
the actual previously verified Std constructor. Metadata is immutable across
child calls. The single global room bound pays the sum of actual primitive
node budgets, so every intermediate table field is representable.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace FairDivision.Optimization.UniformCompilerTemplate

open Complexity Std.Sat AIGRawBuilder AIGExpression UniformAIG UniformNatTable

variable {K U W : ℕ}

/-- Exact construction agreement, not merely agreement of final truth values. -/
theorem Template.compile_correct (backend : WordBackend) (hBackend : backend.Correct)
    {s : AIGExpression.Sort} (e : Template s) (aig : AIG (Fin K)) (data : Word)
    (hU : wordWidth data = U) (hValid : (e.native U data).Valid aig)
    (hRoom : K + U + 2 * (aig.decls.size + primitiveBudget U * e.nodeCount + 10) ≤ W) :
    e.compile backend (pair (UniformAIG.encode W aig) data) =
      runCode s W ((e.native U data).compile aig) := by
  induction e generalizing aig with
  | bitAtom a =>
      simpa only [Template.compile, pairSnd_pair] using bitAtom_correct (U := U) (W := W) a aig data
  | wordAtom a => exact atomWord_correct a aig data hU
  | literalBit b => exact literalBit_correct b aig data
  | literalWord n => exact literalWord_correct n aig data hU
  | not e ih =>
      have hChild := ih aig hValid (by simp only [Template.nodeCount] at hRoom; nlinarith)
      change complementedResult (e.compile backend (pair (UniformAIG.encode W aig) data)) = _
      rw [hChild]
      let out := (e.native U data).compile aig
      change complementedResult (runCode (U := U) .bit W (out.1, out.2)) =
        runCode (U := U) .bit W (out.1.flip true, out.2)
      exact complementedResult_code out.2 out.1
  | @binary aSort bSort cSort op a b iha ihb =>
      let aNative := a.native U data
      let bNative := b.native U data
      let l := aNative.compile aig
      let r := bNative.compile l.2
      have hlSize := aNative.compile_size aig
      have hrSize := bNative.compile_size l.2
      simp only [aNative, bNative, Template.native_size] at hlSize hrSize
      have hLeft := iha aig hValid.1 (by
        simp only [Template.nodeCount] at hRoom
        nlinarith)
      have hRightValid : bNative.Valid l.2 :=
        Expr.valid_frame bNative (aNative.compile_prefix aig) hValid.2
      have hRight := ihb l.2 hRightValid (by
        change l.2.decls.size ≤ _ at hlSize
        simp only [Template.nodeCount] at hRoom
        nlinarith)
      have hPrimitive : PrimitiveRoom W r.2 U := by
        unfold PrimitiveRoom
        change l.2.decls.size ≤ _ at hlSize
        change r.2.decls.size ≤ _ at hrSize
        simp only [Template.nodeCount] at hRoom
        nlinarith
      have hlValid : ValidRegister aSort r.2 l.1 :=
        validRegister_frame (bNative.compile_prefix l.2) l.1 (Expr.compile_valid aNative aig hValid.1)
      have hrValid : ValidRegister bSort r.2 r.1 := Expr.compile_valid bNative l.2 hRightValid
      change binaryCall backend op (pair (UniformAIG.encode W aig) data)
        (a.compile backend (pair (UniformAIG.encode W aig) data))
        (b.compile backend (continueWith (a.compile backend (pair (UniformAIG.encode W aig) data))
          (pair (UniformAIG.encode W aig) data))) =
            runCode cSort W (op.compile l.1 r.1 r.2)
      rw [hLeft, continueWith_code, hRight]
      exact binaryCall_code backend hBackend op aig l.2 r.2 data l.1 r.1
        hU hPrimitive hlValid hrValid
  | @ite s c a b ihc iha ihb =>
      let cNative := c.native U data
      let aNative := a.native U data
      let bNative := b.native U data
      let c' := cNative.compile aig
      let a' := aNative.compile c'.2
      let b' := bNative.compile a'.2
      have hcSize := cNative.compile_size aig
      have haSize := aNative.compile_size c'.2
      have hbSize := bNative.compile_size a'.2
      simp only [cNative, aNative, bNative, Template.native_size] at hcSize haSize hbSize
      have hCondition := ihc aig hValid.1 (by
        simp only [Template.nodeCount] at hRoom; nlinarith)
      have hLeftValid : aNative.Valid c'.2 :=
        Expr.valid_frame aNative (cNative.compile_prefix aig) hValid.2.1
      have hLeft := iha c'.2 hLeftValid (by
        change c'.2.decls.size ≤ _ at hcSize
        simp only [Template.nodeCount] at hRoom; nlinarith)
      have hRightValid : bNative.Valid a'.2 :=
        Expr.valid_frame bNative (prefix_trans (cNative.compile_prefix aig) (aNative.compile_prefix c'.2)) hValid.2.2
      have hRight := ihb a'.2 hRightValid (by
        change c'.2.decls.size ≤ _ at hcSize
        change a'.2.decls.size ≤ _ at haSize
        simp only [Template.nodeCount] at hRoom; nlinarith)
      have hPrimitive : PrimitiveRoom W b'.2 U := by
        unfold PrimitiveRoom
        change c'.2.decls.size ≤ _ at hcSize
        change a'.2.decls.size ≤ _ at haSize
        change b'.2.decls.size ≤ _ at hbSize
        simp only [Template.nodeCount] at hRoom
        nlinarith
      have hcValid : validWire b'.2 c'.1 :=
        validRegister_frame (prefix_trans (aNative.compile_prefix c'.2) (bNative.compile_prefix a'.2))
          c'.1 (Expr.compile_valid cNative aig hValid.1)
      have haValid : ValidRegister s b'.2 a'.1 :=
        validRegister_frame (bNative.compile_prefix a'.2) a'.1 (Expr.compile_valid aNative c'.2 hLeftValid)
      have hbValid : ValidRegister s b'.2 b'.1 := Expr.compile_valid bNative a'.2 hRightValid
      change selectCall backend s (pair (UniformAIG.encode W aig) data)
        (c.compile backend (pair (UniformAIG.encode W aig) data))
        (a.compile backend (continueWith (c.compile backend (pair (UniformAIG.encode W aig) data))
          (pair (UniformAIG.encode W aig) data)))
        (b.compile backend (continueWith
          (a.compile backend (continueWith (c.compile backend (pair (UniformAIG.encode W aig) data))
            (pair (UniformAIG.encode W aig) data)))
          (pair (UniformAIG.encode W aig) data))) =
            runCode s W (AIGExpression.select c'.1 a'.1 b'.1 b'.2)
      rw [hCondition, continueWith_code, hLeft, continueWith_code, hRight]
      exact selectCall_code backend hBackend s aig c'.2 a'.2 b'.2 data c'.1 a'.1 b'.1
        hU hPrimitive hcValid haValid hbValid

end FairDivision.Optimization.UniformCompilerTemplate
