import ArithmeticPrograms.CircuitCompiler.UniformAIGScalarCorrectness
import ArithmeticPrograms.CircuitCompiler.AIGRawBuilder

/-! Exact source simulation of the cached AND gate's complete branch tree. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Std.Sat UniformNatTable AIGRawBuilder

variable {K W : ℕ}

private theorem writeRef_div (aig : AIG (Fin K)) (r : AIG.Ref aig) :
    (writeRef r).val / 2 = r.gate := by
  simpa only [writeRef, AIG.Fanin.gate] using
    AIG.Fanin.gate_mk (g := r.gate) (i := r.invert)

theorem rowKind_of_graph (aig : AIG (Fin K)) (h : Fits W aig)
    (z : List Bool) (hz : graph z = encode W aig) (i : Fin aig.decls.size) :
    rowKind z i.val = kind aig.decls[i.val] := by
  rw [rowKind, hz, slot_encode aig h _ (by omega)]
  simpa using scalar_row aig i 0

theorem constant_tests (aig : AIG (Fin K)) (h : Fits W aig)
    (z : List Bool) (hz : graph z = encode W aig) (r : AIG.Ref aig) :
    (IsFalse z (writeRef r).val ↔ aig.getConstant r = some false) ∧
    (IsTrue z (writeRef r).val ↔ aig.getConstant r = some true) := by
  have hk := rowKind_of_graph aig h z hz ⟨r.gate, r.hgate⟩
  have hDiv := writeRef_div aig r
  have hMod : (writeRef r).val % 2 = r.invert.toNat := by
    simpa only [writeRef, AIG.Fanin.invert_mk] using fanin_mod_two (writeRef r)
  simp only [IsFalse, IsTrue, hDiv, hMod, hk, AIG.getConstant]
  cases hd : aig.decls[r.gate]'r.hgate <;> cases r.invert <;> simp [kind, hd]

theorem returnWire_ref (aig : AIG (Fin K)) (z : List Bool)
    (hz : graph z = encode W aig) (r : AIG.Ref aig) :
    returnWire z (writeRef r).val = entryCode W ⟨aig, r⟩ := by
  simp [returnWire, hz, entryCode, writeRef, fanin_mk_value]

theorem andGo_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (h : Fits W aig) (hTwo : 2 ≤ W)
    (hl : (writeRef input.lhs).val ≤ W) (hr : (writeRef input.rhs).val ≤ W) :
    andGo (binaryRequest W aig (writeRef input.lhs) (writeRef input.rhs)) =
      entryCode W (AIG.mkGateCached.go aig input) := by
  let z := binaryRequest W aig (writeRef input.lhs) (writeRef input.rhs)
  let d : AIG.Decl (Fin K) := .gate (writeRef input.lhs) (writeRef input.rhs)
  have hArgs : left z = (writeRef input.lhs).val ∧ right z = (writeRef input.rhs).val :=
    loaded_binaryRequest aig _ _ h hl hr (valid_write_ref input.lhs) (valid_write_ref input.rhs)
  have hGraph : graph z = encode W aig := graph_binaryRequest W aig _ _
  have hKey : makeRequest z 2 (left z) (right z) = request W aig d := by
    simp only [makeRequest, hGraph, hArgs.1, hArgs.2, request, kind, first, second,
      UniformNatTable.width_encode, UniformAIG.encode, d]
  have hAdmissible : Admissible aig d := ⟨valid_write_ref input.lhs, valid_write_ref input.rhs⟩
  have hCached := cachedNode_correct aig d hAdmissible h hTwo hl hr
  have hLookup := lookup_request aig d h hTwo hl hr
  have hLConst := constant_tests aig h z hGraph input.lhs
  have hRConst := constant_tests aig h z hGraph input.rhs
  have hFalse : returnWire z 0 = entryCode W ⟨aig, aig.mkConstCached false⟩ := by
    simpa [writeRef, AIG.mkConstCached] using returnWire_ref aig z hGraph (aig.mkConstCached false)
  have hL := returnWire_ref aig z hGraph input.lhs
  have hR := returnWire_ref aig z hGraph input.rhs
  have hDivL := writeRef_div aig input.lhs
  have hDivR := writeRef_div aig input.rhs
  have hModL : (writeRef input.lhs).val % 2 = input.lhs.invert.toNat := by
    simpa only [writeRef, AIG.Fanin.invert_mk] using fanin_mod_two (writeRef input.lhs)
  have hModR : (writeRef input.rhs).val % 2 = input.rhs.invert.toNat := by
    simpa only [writeRef, AIG.Fanin.invert_mk] using fanin_mod_two (writeRef input.rhs)
  change andGo z = _
  dsimp only [andGo]
  rw [hKey]
  cases hCache : aig.cache.val[d]? with
  | some j =>
      have hFound : lookup (request W aig d) ≠ 0 := by
        rw [hLookup, hCache]
        simp
      rw [if_pos hFound]
      let hit : AIG.CacheHit aig.decls d :=
        ⟨j, AIG.Cache.get?_bounds _ _ hCache, AIG.Cache.get?_property _ _ hCache⟩
      have hHit : aig.cache.get? d = some hit := by
        unfold AIG.Cache.get?
        split
        · rename_i i hi
          have he : i = j := Option.some.inj (hi.symm.trans hCache)
          simp [hit, he]
        · simp_all
      have hWord : cachedNode (request W aig d) = pair (List.replicate (2 * j) true) (encode W aig) :=
        by simpa only [hCache] using hCached
      rw [hWord]
      cases aig
      unfold AIG.mkGateCached.go
      dsimp only [d, writeRef] at hHit
      dsimp only
      rw [hHit]
      simp [entryCode, hit]
  | none =>
      have hMissing : ¬ lookup (request W aig d) ≠ 0 := by
        rw [hLookup, hCache]
        simp
      simp only [if_neg hMissing, hArgs.1, hArgs.2,
        hLConst.1, hRConst.1, hLConst.2, hRConst.2, hDivL, hDivR, hModL, hModR]
      have hHit : aig.cache.get? d = none := by
        unfold AIG.Cache.get?
        split <;> simp_all
      have hWord : cachedNode (request W aig d) =
          pair (List.replicate (2 * aig.decls.size) true) (encode W (appendCached aig d hAdmissible)) :=
        by simpa only [hCache] using hCached
      rw [hWord]
      rcases hLeft : aig.getConstant input.lhs with _ | (_ | _) <;>
        rcases hRight : aig.getConstant input.rhs with _ | (_ | _)
      all_goals
        cases aig
        unfold AIG.mkGateCached.go
        dsimp only [d, writeRef] at hHit
        dsimp only
        rw [hHit]
      all_goals simp only [hLeft, hRight, Option.some.injEq,
        Bool.false_eq_true, Bool.true_eq_false, or_false, false_or, or_true, true_or, ite_true, ite_false]
      all_goals
        first
        | exact hFalse
        | exact hL
        | exact hR
        | have hInvertNat : input.lhs.invert.toNat = input.rhs.invert.toNat ↔
              input.lhs.invert = input.rhs.invert := by
            cases input.lhs.invert <;> cases input.rhs.invert <;> decide
          simp only [beq_iff_eq, hInvertNat]
          by_cases hGate : input.lhs.gate = input.rhs.gate
          · by_cases hInvert : input.lhs.invert = input.rhs.invert
            · simp only [if_pos hGate, if_pos hInvert]
              simpa [writeRef, fanin_mk_value] using hL
            · simpa [if_pos hGate, if_neg hInvert] using hFalse
          · simp only [if_neg hGate]
            simp [entryCode, appendCached, d, writeRef]

theorem swapArguments_binaryRequest (aig : AIG (Fin K)) (a b : AIG.Fanin)
    (ha : a.val ≤ W) (hb : b.val ≤ W) :
    swapArguments (binaryRequest W aig a b) = binaryRequest W aig b a := by
  have hArgs := raw_binaryRequest aig a b ha hb
  rw [swapArguments, hArgs.1, hArgs.2, graph_binaryRequest]
  simp [binaryRequest, UniformAIG.encode]

theorem mkAnd_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (h : Fits W aig) (hTwo : 2 ≤ W)
    (hl : (writeRef input.lhs).val ≤ W) (hr : (writeRef input.rhs).val ≤ W) :
    mkAnd (binaryRequest W aig (writeRef input.lhs) (writeRef input.rhs)) =
      entryCode W (aig.mkAndCached input) := by
  have hArgs := loaded_binaryRequest aig _ _ h hl hr
    (valid_write_ref input.lhs) (valid_write_ref input.rhs)
  dsimp only [mkAnd, AIG.mkAndCached, AIG.mkGateCached]
  rw [hArgs.1, hArgs.2, writeRef_div, writeRef_div]
  by_cases hSort : input.lhs.gate < input.rhs.gate
  · simpa only [if_pos hSort] using andGo_correct aig input h hTwo hl hr
  · rw [if_neg hSort, if_neg hSort, swapArguments_binaryRequest aig _ _ hl hr]
    exact andGo_correct aig ⟨input.rhs, input.lhs⟩ h hTwo hr hl

end FairDivision.Optimization.UniformAIG
