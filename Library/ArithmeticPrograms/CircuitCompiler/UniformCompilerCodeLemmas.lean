import Mathlib.Data.List.GetD
import ArithmeticPrograms.CircuitCompiler.UniformCompilerNative
import ArithmeticPrograms.WordPrograms.UniformNatTableProduction
import ArithmeticPrograms.CircuitCompiler.AIGExpressionEvaluation

/-! Canonical register/result wiring lemmas used by the source interpreter's
structural correctness proof. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformCompilerTemplate

open Complexity Std.Sat AIGRawBuilder AIGExpression UniformAIG UniformNatTable

variable {K U W : ℕ}

theorem Expr.valid_frame {s : «Sort»} (e : Expr U s) {old new : AIG (Fin K)}
    (hp : AIG.IsPrefix old.decls new.decls) (he : e.Valid old) : e.Valid new := by
  induction e with
  | bit r => exact ⟨(wire_frame hp r he.1 (fun _ => false)).1, rfl⟩
  | word r =>
      refine ⟨fun i => (wire_frame hp (r i) (he.1 i) (fun _ => false)).1, ?_⟩
      intro i; exact (wordValue_bit new (fun _ => false) r i).symm
  | literal _ => trivial
  | not a ih => exact ih he
  | binary op a b iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | ite c a b ihc iha ihb => exact ⟨ihc he.1, iha he.2.1, ihb he.2.2⟩

theorem Expr.compile_valid {s : «Sort»} (e : Expr U s) (aig : AIG (Fin K))
    (he : e.Valid aig) : ValidRegister s (e.compile aig).2 (e.compile aig).1 := by
  have h := e.compiled_eval aig (fun _ => false) he
  cases s <;> exact h.1

theorem validRegister_frame {s : «Sort»} {old new : AIG (Fin K)}
    (hp : AIG.IsPrefix old.decls new.decls) (r : Register U s) (hr : ValidRegister s old r) :
    ValidRegister s new r := by
  cases s
  · exact hr.trans_le hp.size_le
  · exact fun i => (hr i).trans_le hp.size_le

theorem register_values_fit {s : «Sort»} (aig : AIG (Fin K)) (r : Register U s)
    (hRoom : PrimitiveRoom W aig U) (hr : ValidRegister s aig r) :
    match s with
    | .bit => r.val ≤ W
    | .word => ∀ v ∈ UniformVectorTable.addresses r, v ≤ W := by
  cases s
  · exact (fanin_lt_twice_size aig r hr).le.trans (by unfold PrimitiveRoom at hRoom; omega)
  · intro v hv
    simp only [UniformVectorTable.addresses, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    exact (fanin_lt_twice_size aig _ (hr i)).le.trans (by unfold PrimitiveRoom at hRoom; omega)

theorem vectorCode_get (r : AIGRawBuilder.Word U) (hU : U ≤ W)
    (h : ∀ v ∈ UniformVectorTable.addresses r, v ≤ W) (i : Fin U) :
    UniformVectorTable.get (registerCode .word W r) i.val = (r i).val := by
  unfold registerCode UniformVectorTable.encode UniformVectorTable.get
  rw [UniformNatTable.slot_encode W _ (1 + i.val) (by simp; omega)]
  have hv : (r i).val ≤ W := h _ (by simp [UniformVectorTable.addresses])
  change min (((UniformVectorTable.addresses r).length :: UniformVectorTable.addresses r).getD
    (1 + i.val) 0) W = (r i).val
  rw [Nat.add_comm 1 i.val, List.getD_cons_succ]
  have hi : i.val < (UniformVectorTable.addresses r).length := by
    simpa [UniformVectorTable.addresses] using i.isLt
  rw [List.getD_eq_getElem (UniformVectorTable.addresses r) 0 hi]
  simpa [UniformVectorTable.addresses] using min_eq_left hv

theorem continueWith_code {s : «Sort»} (result : Register U s × AIG (Fin K))
    (old : AIG (Fin K)) (data : Word) :
    continueWith (runCode s W result) (pair (UniformAIG.encode W old) data) =
      pair (UniformAIG.encode W result.2) data := by simp [continueWith]

/-- The computed request uses the exact saved left vector and actual right
output graph, with no copied or recomputed arithmetic values. -/
theorem wordArguments_code (old leftAig rightAig : AIG (Fin K)) (data : Word)
    (a b : AIGRawBuilder.Word U) (condition : ℕ)
    (hU : wordWidth data = U) (hUW : U ≤ W)
    (ha : ∀ v ∈ UniformVectorTable.addresses a, v ≤ W)
    (hb : ∀ v ∈ UniformVectorTable.addresses b, v ≤ W) :
    wordArguments (pair (UniformAIG.encode W old) data)
      (runCode .word W (a, leftAig)) (runCode .word W (b, rightAig)) condition =
        UniformVectorTable.request (UniformAIG.encode W rightAig) U condition
          (UniformVectorTable.addresses a) (UniformVectorTable.addresses b) := by
  unfold wordArguments UniformVectorTable.produceRequest UniformVectorTable.request
  simp only [runCode_graph, pairFst_pair, pairSnd_pair, hU, UniformAIG.encode,
    UniformNatTable.width_encode]
  apply congrArg (pair (UniformNatTable.encode W (UniformAIG.fields rightAig)))
  apply UniformNatTable.produce_eq_encode
  · simp <;> omega
  · intro i hi
    simp only [runCode, pairFst_pair, pairSnd_pair, List.length_replicate]
    by_cases h0 : i = 0
    · subst i; simp
    by_cases h1 : i = 1
    · subst i; simp
    by_cases hleft : i < 2 + U
    · have hj : i - 2 < U := by omega
      have hIndex : (U :: condition :: (UniformVectorTable.addresses a ++
          UniformVectorTable.addresses b)).getD i 0 = (a ⟨i - 2, hj⟩).val := by
        have hiTwo : i = (i - 2 + 1) + 1 := by omega
        conv_lhs => rw [hiTwo, List.getD_cons_succ, List.getD_cons_succ]
        rw [List.getD_append _ _ _ _ (by simpa [UniformVectorTable.addresses] using hj)]
        rw [List.getD_eq_getElem (UniformVectorTable.addresses a) 0
          (by simpa [UniformVectorTable.addresses] using hj)]
        simp [UniformVectorTable.addresses]
      simpa only [if_neg h0, if_neg h1, if_pos hleft, pairFst_pair, pairSnd_pair,
        List.length_replicate, List.append_assoc, List.cons_append, List.nil_append,
        vectorCode_get a hUW ha ⟨i - 2, hj⟩] using hIndex.symm
    · have hj : i - 2 - U < U := by omega
      have hIndex : (U :: condition :: (UniformVectorTable.addresses a ++
          UniformVectorTable.addresses b)).getD i 0 = (b ⟨i - 2 - U, hj⟩).val := by
        have hiTwo : i = (i - 2 + 1) + 1 := by omega
        conv_lhs => rw [hiTwo, List.getD_cons_succ, List.getD_cons_succ]
        rw [List.getD_append_right _ _ _ _ (by simp [UniformVectorTable.addresses]; omega)]
        have hLen : (UniformVectorTable.addresses a).length = U := by simp [UniformVectorTable.addresses]
        rw [hLen, List.getD_eq_getElem (UniformVectorTable.addresses b) 0
          (by simpa [UniformVectorTable.addresses] using hj)]
        simp [UniformVectorTable.addresses]
      simpa only [if_neg h0, if_neg h1, if_neg hleft, pairFst_pair, pairSnd_pair,
        List.length_replicate, List.append_assoc, List.cons_append, List.nil_append,
        vectorCode_get b hUW hb ⟨i - 2 - U, hj⟩] using hIndex.symm

/-- Negation changes only the complemented low bit and leaves the graph exact. -/
theorem complementedResult_code (aig : AIG (Fin K)) (r : Wire) :
    complementedResult (runCode (U := U) .bit W (r, aig)) =
      runCode (U := U) .bit W (r.flip true, aig) := by
  simp [complementedResult, runCode, registerCode, resultWire, resultGraph, flip_value]

end FairDivision.Optimization.UniformCompilerTemplate
