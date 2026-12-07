import Mathlib.Data.List.GetD
import ArithmeticPrograms.Rational.UniformFractionCompile

/-!
# Exact literal source agreement for three-field fraction compilation

The output stores literal fanins in the same order as the native fraction
register. Prefix and size estimates pay for the three successive fields.
No interpretation of rationals is needed for this construction theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace FairDivision.Optimization.UniformFractionTemplate

open Complexity Std.Sat AIGRawBuilder AIGExpression RationalAIGMacros
open UniformCompilerTemplate UniformNatTable UniformAIG

variable {K U W : ℕ}

def FractionTemplate.native (t : FractionTemplate) (U : ℕ) (data : Word) : FractionExpr U :=
  ⟨t.negative.native U data, t.numerator.native U data, t.denominator.native U data⟩

@[simp] theorem FractionTemplate.native_size (t : FractionTemplate) (U : ℕ) (data : Word) :
    (t.native U data).size = t.nodeCount := by
  simp [FractionTemplate.native, FractionExpr.size, FractionTemplate.nodeCount]

/-- Canonical fraction register, including its arithmetic width. -/
def registerFields (r : FractionRegister U) : List ℕ :=
  [U, r.negative.val] ++ UniformVectorTable.addresses r.numerator ++
    UniformVectorTable.addresses r.denominator

def registerCode (W : ℕ) (r : FractionRegister U) : Word :=
  UniformNatTable.encode W (registerFields r)

def runCode (W : ℕ) (result : FractionRegister U × AIG (Fin K)) : Word :=
  pair (registerCode W result.1) (UniformAIG.encode W result.2)

@[simp] theorem registerFields_length (r : FractionRegister U) :
    (registerFields r).length = 2 + 2 * U := by simp [registerFields]; omega

/-- Package the actual three intermediate results without re-evaluating any
field. Width and reference bounds are the sole no-clipping obligations. -/
theorem package_code (old sAig nAig dAig : AIG (Fin K)) (data : Word)
    (s : Wire) (n d : AIGRawBuilder.Word U)
    (hU : wordWidth data = U) (hUW : U ≤ W)
    (hn : ∀ v ∈ UniformVectorTable.addresses n, v ≤ W)
    (hd : ∀ v ∈ UniformVectorTable.addresses d, v ≤ W) :
    package id
      (fun _ => UniformCompilerTemplate.runCode (U := U) .bit W (s, sAig))
      (fun _ => UniformCompilerTemplate.runCode .word W (n, nAig))
      (fun _ => UniformCompilerTemplate.runCode .word W (d, dAig))
      (pair (UniformAIG.encode W old) data) =
        runCode W (⟨s, n, d⟩, dAig) := by
  have hWidth : width (UniformAIG.encode W dAig) = W := by simp [UniformAIG.encode]
  unfold package runCode registerCode
  simp only [UniformCompilerTemplate.runCode_graph, hWidth, id_eq, pairSnd_pair, hU]
  apply congrArg (fun payload => pair payload (UniformAIG.encode W dAig))
  apply UniformNatTable.produce_eq_encode
  · simp only [registerFields_length, pairSnd_pair, hU]
  · intro i hi
    have hi' : i < 2 + 2 * U := by simpa only [pairSnd_pair, hU] using hi
    simp only [outputField, id_eq, pairFst_pair, pairSnd_pair,
      List.length_replicate, hU, UniformCompilerTemplate.runCode_bit]
    by_cases h0 : i = 0
    · subst i; simp [registerFields]
    by_cases h1 : i = 1
    · subst i
      change resultWire (UniformCompilerTemplate.runCode (U := U) .bit W (s, sAig)) = s.val
      exact UniformCompilerTemplate.runCode_bit (U := U) W (s, sAig)
    have hIndex : i = (i - 2 + 1) + 1 := by omega
    have hLen : (UniformVectorTable.addresses n).length = U := by simp [UniformVectorTable.addresses]
    by_cases hleft : i < 2 + U
    · have hj : i - 2 < U := by omega
      have hGet : (registerFields (⟨s, n, d⟩ : FractionRegister U)).getD i 0 = (n ⟨i - 2, hj⟩).val := by
        simp only [registerFields, List.append_assoc, List.cons_append, List.nil_append]
        conv_lhs => rw [hIndex, List.getD_cons_succ, List.getD_cons_succ]
        have hLeft : i - 2 < (UniformVectorTable.addresses n).length := by simpa only [hLen] using hj
        rw [List.getD_append _ _ _ _ hLeft, List.getD_eq_getElem (UniformVectorTable.addresses n) 0 hLeft]
        simp [UniformVectorTable.addresses]
      simpa only [if_neg h0, if_neg h1, if_pos hleft,
        UniformCompilerTemplate.runCode, UniformCompilerTemplate.registerCode, pairFst_pair, hGet] using
        vectorCode_get n hUW hn ⟨i - 2, hj⟩
    · have hj : i - 2 - U < U := by omega
      have hGet : (registerFields (⟨s, n, d⟩ : FractionRegister U)).getD i 0 = (d ⟨i - 2 - U, hj⟩).val := by
        simp only [registerFields, List.append_assoc, List.cons_append, List.nil_append]
        conv_lhs => rw [hIndex, List.getD_cons_succ, List.getD_cons_succ]
        rw [List.getD_append_right _ _ _ _ (by rw [hLen]; omega), hLen]
        rw [List.getD_eq_getElem (UniformVectorTable.addresses d) 0
          (by simpa [UniformVectorTable.addresses] using hj)]
        simp [UniformVectorTable.addresses]
      simpa only [if_neg h0, if_neg h1, if_neg hleft,
        UniformCompilerTemplate.runCode, UniformCompilerTemplate.registerCode, pairFst_pair, hGet] using
        vectorCode_get d hUW hd ⟨i - 2 - U, hj⟩

private theorem package_eq_at (context negative numerator denominator : Word → Word)
    (z s n d : Word) (hs : negative z = s) (hn : numerator z = n) (hd : denominator z = d) :
    package context negative numerator denominator z =
      package context (fun _ => s) (fun _ => n) (fun _ => d) z := by
  simp only [package, UniformNatTable.produce_eq, outputField, pairFst_pair, hs, hn, hd]

/-- Exact native construction, including final cache state. -/
theorem FractionTemplate.compile_correct (backend : WordBackend) (hBackend : backend.Correct)
    (t : FractionTemplate) (aig : AIG (Fin K)) (data : Word)
    (hU : wordWidth data = U) (hValid : (t.native U data).Valid aig)
    (hRoom : K + U + 2 * (aig.decls.size + primitiveBudget U * (t.nodeCount + 1) + 10) ≤ W) :
    t.compile backend (pair (UniformAIG.encode W aig) data) =
      runCode W ((t.native U data).compile aig) := by
  let e := t.native U data
  let s := e.negative.compile aig
  let n := e.numerator.compile s.2
  let d := e.denominator.compile n.2
  have hsSize := e.negative.compile_size aig
  have hnSize := e.numerator.compile_size s.2
  have hdSize := e.denominator.compile_size n.2
  have hs : t.negative.compile backend (pair (UniformAIG.encode W aig) data) =
      UniformCompilerTemplate.runCode (U := U) .bit W s :=
    t.negative.compile_correct backend hBackend aig data hU hValid.1 (by
      simp only [FractionTemplate.nodeCount] at hRoom; nlinarith)
  have hnv : e.numerator.Valid s.2 :=
    UniformCompilerTemplate.Expr.valid_frame e.numerator (e.negative.compile_prefix aig) hValid.2.1
  have hn : t.numerator.compile backend (pair (UniformAIG.encode W s.2) data) =
      UniformCompilerTemplate.runCode .word W n :=
    t.numerator.compile_correct backend hBackend s.2 data hU hnv (by
      change s.2.decls.size ≤ _ at hsSize
      simp only [e, FractionTemplate.native, Template.native_size] at hsSize
      simp only [FractionTemplate.nodeCount] at hRoom; nlinarith)
  have hdv : e.denominator.Valid n.2 := UniformCompilerTemplate.Expr.valid_frame e.denominator
    (prefix_trans (e.negative.compile_prefix aig) (e.numerator.compile_prefix s.2)) hValid.2.2
  have hd : t.denominator.compile backend (pair (UniformAIG.encode W n.2) data) =
      UniformCompilerTemplate.runCode .word W d :=
    t.denominator.compile_correct backend hBackend n.2 data hU hdv (by
      change s.2.decls.size ≤ _ at hsSize
      change n.2.decls.size ≤ _ at hnSize
      simp only [e, FractionTemplate.native, Template.native_size] at hsSize hnSize
      simp only [FractionTemplate.nodeCount] at hRoom; nlinarith)
  have hnRoom : PrimitiveRoom W n.2 U := by
    unfold PrimitiveRoom
    change s.2.decls.size ≤ _ at hsSize
    change n.2.decls.size ≤ _ at hnSize
    simp only [e, FractionTemplate.native, Template.native_size] at hsSize hnSize
    simp only [FractionTemplate.nodeCount] at hRoom; nlinarith
  have hdRoom : PrimitiveRoom W d.2 U := by
    unfold PrimitiveRoom
    change s.2.decls.size ≤ _ at hsSize
    change n.2.decls.size ≤ _ at hnSize
    change d.2.decls.size ≤ _ at hdSize
    simp only [e, FractionTemplate.native, Template.native_size] at hsSize hnSize hdSize
    simp only [FractionTemplate.nodeCount] at hRoom; nlinarith
  have hnFit := register_values_fit n.2 n.1 hnRoom
    (UniformCompilerTemplate.Expr.compile_valid e.numerator s.2 hnv)
  have hdFit := register_values_fit d.2 d.1 hdRoom
    (UniformCompilerTemplate.Expr.compile_valid e.denominator n.2 hdv)
  let z := pair (UniformAIG.encode W aig) data
  let neg := t.negative.compile backend
  let num := fun z' => t.numerator.compile backend (continueWith (neg z') z')
  let den := fun z' => t.denominator.compile backend (continueWith (num z') z')
  have hNeg : neg z = UniformCompilerTemplate.runCode (U := U) .bit W s := hs
  have hNum : num z = UniformCompilerTemplate.runCode (U := U) .word W n := by
    unfold num
    rw [hNeg, show continueWith (UniformCompilerTemplate.runCode (U := U) .bit W s) z =
      pair (UniformAIG.encode W s.2) data from continueWith_code s aig data]
    exact hn
  have hDen : den z = UniformCompilerTemplate.runCode (U := U) .word W d := by
    unfold den
    rw [hNum, show continueWith (UniformCompilerTemplate.runCode (U := U) .word W n) z =
      pair (UniformAIG.encode W n.2) data from continueWith_code n aig data]
    exact hd
  change package id neg num den z = runCode W (⟨s.1, n.1, d.1⟩, d.2)
  rw [package_eq_at id neg num den z _ _ _ hNeg hNum hDen]
  exact package_code aig s.2 n.2 d.2 data s.1 n.1 d.1 hU (by omega) hnFit hdFit

end FairDivision.Optimization.UniformFractionTemplate
