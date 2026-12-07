import ArithmeticPrograms.CircuitCompiler.UniformAIGComposite

/-! Exact finite-word simulation of Std's composite scalar Boolean gates.
The room bound follows solely from the actual declared node-count budgets. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace FairDivision.Optimization.UniformAIG

open Complexity Std.Sat AIGRawBuilder

variable {K W : ℕ}

@[simp] theorem resultWire_entryCode (entry : AIG.Entrypoint (Fin K)) :
    resultWire (entryCode W entry) = 2 * entry.ref.gate + entry.ref.invert.toNat := by
  simp [resultWire, entryCode]

@[simp] theorem resultGraph_entryCode (entry : AIG.Entrypoint (Fin K)) :
    resultGraph (entryCode W entry) = encode W entry.aig := by simp [resultGraph, entryCode]

@[simp] theorem writeRef_not {aig : AIG (Fin K)} (r : AIG.Ref aig) :
    (writeRef r.not).val = flip (writeRef r).val := by
  rw [flip_value, fanin_value ((writeRef r).flip true)]
  simp [writeRef, AIG.Ref.not, AIG.Ref.flip]

private theorem flip_true_eq_not {aig : AIG (Fin K)} (r : AIG.Ref aig) :
    r.flip true = r.not := rfl

private theorem flip_false_eq_self {aig : AIG (Fin K)} (r : AIG.Ref aig) :
    r.flip false = r := by
  cases r
  simp [AIG.Ref.flip]

theorem writeRef_cast {aig aig' : AIG (Fin K)} (r : AIG.Ref aig)
    (h : aig.decls.size ≤ aig'.decls.size) :
    (writeRef (r.cast h)).val = (writeRef r).val := rfl

theorem resultWire_entryCode_ref (entry : AIG.Entrypoint (Fin K)) :
    resultWire (entryCode W entry) = (writeRef entry.ref).val := by
  simpa only [writeRef, fanin_mk_value] using resultWire_entryCode (W := W) entry

@[simp] theorem complementedResult_entryCode (entry : AIG.Entrypoint (Fin K)) :
    complementedResult (entryCode W entry) = entryCode W ⟨entry.aig, entry.ref.not⟩ := by
  simp only [complementedResult, resultWire_entryCode_ref, resultGraph_entryCode, ← writeRef_not]
  simp [entryCode, writeRef]

private theorem fits_within (aig next : AIG (Fin K)) (budget : ℕ)
    (hRoom : K + 2 * (aig.decls.size + budget + 1) ≤ W)
    (hSize : next.decls.size ≤ aig.decls.size + budget) : Fits W next :=
  fits_of_size next (by omega) (by omega)

theorem callAnd_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (hK : K ≤ W) (hSize : 2 * (aig.decls.size + 1) ≤ W) :
    callAnd (encode W aig) (writeRef input.lhs).val (writeRef input.rhs).val =
      entryCode W (aig.mkAndCached input) := by
  have hL := fanin_lt_twice_size aig (writeRef input.lhs) (valid_write_ref input.lhs)
  have hR := fanin_lt_twice_size aig (writeRef input.rhs) (valid_write_ref input.rhs)
  have hArgs : binaryArguments (encode W aig) (writeRef input.lhs).val (writeRef input.rhs).val =
      binaryRequest W aig (writeRef input.lhs) (writeRef input.rhs) := by
    simp [binaryArguments, binaryRequest, UniformAIG.encode]
  unfold callAnd
  rw [hArgs]
  exact mkAnd_correct aig input (fits_of_size aig hK hSize) (by omega) (by omega) (by omega)

theorem mkOr_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (hRoom : K + 2 * (aig.decls.size + 4) ≤ W) :
    mkOr (binaryRequest W aig (writeRef input.lhs) (writeRef input.rhs)) =
      entryCode W (aig.mkOrCached input) := by
  have hFits := fits_within aig aig 3 hRoom (by omega)
  have hArgs := loaded_binaryRequest aig _ _ hFits
    ((fanin_lt_twice_size aig _ (valid_write_ref input.lhs)).le.trans (by omega))
    ((fanin_lt_twice_size aig _ (valid_write_ref input.rhs)).le.trans (by omega))
    (valid_write_ref input.lhs) (valid_write_ref input.rhs)
  have hAnd := callAnd_correct (W := W) aig (input.invert true true) (by omega) (by omega)
  unfold mkOr AIG.mkOrCached
  rw [graph_binaryRequest, hArgs.1, hArgs.2]
  simp only [AIG.BinaryInput.invert, flip_true_eq_not, writeRef_not] at hAnd
  rw [hAnd, complementedResult_entryCode]
  rfl

theorem mkXor_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (hRoom : K + 2 * (aig.decls.size + 5) ≤ W) :
    mkXor (binaryRequest W aig (writeRef input.lhs) (writeRef input.rhs)) =
      entryCode W (aig.mkXorCached input) := by
  let a := aig.mkGateCached input
  let input' := input.cast (AIG.LawfulOperator.le_size (f := AIG.mkGateCached) aig input)
  let b := a.aig.mkGateCached (input'.invert true true)
  let first := a.ref.cast
    (AIG.LawfulOperator.le_size (f := AIG.mkGateCached) a.aig (input'.invert true true))
  have hA : a.aig.decls.size ≤ aig.decls.size + 1 := StdBitblastNodeBounds.mkGateCached_size aig input
  have hB : b.aig.decls.size ≤ a.aig.decls.size + 1 :=
    StdBitblastNodeBounds.mkGateCached_size a.aig (input'.invert true true)
  have hFits := fits_within aig aig 4 hRoom (by omega)
  have hArgs := loaded_binaryRequest aig _ _ hFits
    ((fanin_lt_twice_size aig _ (valid_write_ref input.lhs)).le.trans (by omega))
    ((fanin_lt_twice_size aig _ (valid_write_ref input.rhs)).le.trans (by omega))
    (valid_write_ref input.lhs) (valid_write_ref input.rhs)
  have hWordA : callAnd (encode W aig) (writeRef input.lhs).val (writeRef input.rhs).val =
      entryCode W a := callAnd_correct (W := W) aig input (by omega) (by omega)
  have hWordB := callAnd_correct (W := W) a.aig (input'.invert true true) (by omega) (by omega)
  have hWordC := callAnd_correct (W := W) b.aig ⟨first.not, b.ref.not⟩ (by omega) (by omega)
  have hWordB' : callAnd (encode W a.aig) (flip (writeRef input.lhs).val)
      (flip (writeRef input.rhs).val) = entryCode W b := by
    simpa only [AIG.mkAndCached, AIG.BinaryInput.invert, AIG.BinaryInput.cast,
      flip_true_eq_not, writeRef_not, writeRef_cast, input', b] using hWordB
  unfold mkXor
  rw [graph_binaryRequest, hArgs.1, hArgs.2, hWordA]
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  rw [hWordB']
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  simpa only [AIG.mkXorCached, AIG.mkAndCached, writeRef_not, writeRef_cast,
    first, input', a, b] using hWordC

theorem mkBEq_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (hRoom : K + 2 * (aig.decls.size + 5) ≤ W) :
    mkBEq (binaryRequest W aig (writeRef input.lhs) (writeRef input.rhs)) =
      entryCode W (aig.mkBEqCached input) := by
  let a := aig.mkGateCached (input.invert false true)
  have hCast : aig.decls.size ≤ a.aig.decls.size :=
    AIG.LawfulOperator.le_size (f := AIG.mkGateCached) aig (input.invert false true)
  let input' := input.cast hCast
  let b := a.aig.mkGateCached (input'.invert true false)
  let first := a.ref.cast
    (AIG.LawfulOperator.le_size (f := AIG.mkGateCached) a.aig (input'.invert true false))
  have hA : a.aig.decls.size ≤ aig.decls.size + 1 :=
    StdBitblastNodeBounds.mkGateCached_size aig (input.invert false true)
  have hB : b.aig.decls.size ≤ a.aig.decls.size + 1 :=
    StdBitblastNodeBounds.mkGateCached_size a.aig (input'.invert true false)
  have hFits := fits_within aig aig 4 hRoom (by omega)
  have hArgs := loaded_binaryRequest aig _ _ hFits
    ((fanin_lt_twice_size aig _ (valid_write_ref input.lhs)).le.trans (by omega))
    ((fanin_lt_twice_size aig _ (valid_write_ref input.rhs)).le.trans (by omega))
    (valid_write_ref input.lhs) (valid_write_ref input.rhs)
  have hWordA := callAnd_correct (W := W) aig (input.invert false true) (by omega) (by omega)
  have hWordB := callAnd_correct (W := W) a.aig (input'.invert true false) (by omega) (by omega)
  have hWordC := callAnd_correct (W := W) b.aig ⟨first.not, b.ref.not⟩ (by omega) (by omega)
  have hWordA' : callAnd (encode W aig) (writeRef input.lhs).val
      (flip (writeRef input.rhs).val) = entryCode W a := by
    simpa only [AIG.mkAndCached, AIG.BinaryInput.invert, flip_true_eq_not, flip_false_eq_self,
      writeRef_not, a] using hWordA
  have hWordB' : callAnd (encode W a.aig) (flip (writeRef input.lhs).val)
      (writeRef input.rhs).val = entryCode W b := by
    have hLeft : (writeRef (input'.invert true false).lhs).val = flip (writeRef input.lhs).val := by
      change (writeRef ((input.lhs.cast (aig2 := a.aig) hCast).not)).val = _
      rw [writeRef_not, writeRef_cast]
    have hRight : (writeRef (input'.invert true false).rhs).val = (writeRef input.rhs).val := by
      change (writeRef ((input.rhs.cast (aig2 := a.aig) hCast).flip false)).val = _
      rw [flip_false_eq_self, writeRef_cast]
    rw [hLeft, hRight] at hWordB
    exact hWordB
  unfold mkBEq
  rw [graph_binaryRequest, hArgs.1, hArgs.2, hWordA']
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  rw [hWordB']
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  simpa only [AIG.mkBEqCached, AIG.mkAndCached, writeRef_not, writeRef_cast,
    first, input', a, b] using hWordC

end FairDivision.Optimization.UniformAIG
