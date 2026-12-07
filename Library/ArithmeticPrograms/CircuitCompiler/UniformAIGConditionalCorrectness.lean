import ArithmeticPrograms.CircuitCompiler.UniformAIGCompositeCorrectness

/-! Exact cached conditional simulation, completing the scalar operators
used by Std's arithmetic bit-blasters. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace FairDivision.Optimization.UniformAIG

open Complexity Std.Sat AIGRawBuilder UniformNatTable

variable {K W : ℕ}

def ternaryRequest (W : ℕ) (aig : AIG (Fin K)) (c a b : AIG.Fanin) : List Bool :=
  pair (encode W aig) (UniformNatTable.encode W [c.val, a.val, b.val])

theorem ternaryRequest_values (aig : AIG (Fin K)) (input : AIG.TernaryInput aig)
    (h : Fits W aig)
    (hc : (writeRef input.discr).val ≤ W)
    (ha : (writeRef input.lhs).val ≤ W) (hb : (writeRef input.rhs).val ≤ W) :
    graph (ternaryRequest W aig (writeRef input.discr) (writeRef input.lhs) (writeRef input.rhs)) = encode W aig ∧
    left (ternaryRequest W aig (writeRef input.discr) (writeRef input.lhs) (writeRef input.rhs)) = (writeRef input.discr).val ∧
    right (ternaryRequest W aig (writeRef input.discr) (writeRef input.lhs) (writeRef input.rhs)) = (writeRef input.lhs).val ∧
    third (ternaryRequest W aig (writeRef input.discr) (writeRef input.lhs) (writeRef input.rhs)) = (writeRef input.rhs).val := by
  have hCount : slot (encode W aig) 0 = aig.decls.size := by
    rw [slot_encode aig h 0 (by omega)]; simp [scalar]
  let values := [(writeRef input.discr).val, (writeRef input.lhs).val, (writeRef input.rhs).val]
  have hSlotC : slot (UniformNatTable.encode W values) 0 = (writeRef input.discr).val := by
    rw [UniformNatTable.slot_encode W values 0 (by change 0 < 3; decide)]
    exact min_eq_left hc
  have hSlotL : slot (UniformNatTable.encode W values) 1 = (writeRef input.lhs).val := by
    rw [UniformNatTable.slot_encode W values 1 (by change 1 < 3; decide)]
    exact min_eq_left ha
  have hSlotR : slot (UniformNatTable.encode W values) 2 = (writeRef input.rhs).val := by
    rw [UniformNatTable.slot_encode W values 2 (by change 2 < 3; decide)]
    exact min_eq_left hb
  have hGateC : (writeRef input.discr).val / 2 < aig.decls.size := valid_write_ref input.discr
  have hGateL : (writeRef input.lhs).val / 2 < aig.decls.size := valid_write_ref input.lhs
  have hGateR : (writeRef input.rhs).val / 2 < aig.decls.size := valid_write_ref input.rhs
  dsimp only [values] at hSlotC hSlotL hSlotR
  simp only [ternaryRequest, graph, args, pairFst_pair, pairSnd_pair,
    left, right, third, rawLeft, rawRight, loaded, nodeCount]
  simp only [hCount, hSlotC, hSlotL, hSlotR,
    if_pos hGateC, if_pos hGateL, if_pos hGateR, true_and, and_self, eq_self_iff_true]

theorem callOr_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (hRoom : K + 2 * (aig.decls.size + 4) ≤ W) :
    callOr (encode W aig) (writeRef input.lhs).val (writeRef input.rhs).val =
      entryCode W (aig.mkOrCached input) := by
  simpa [callOr, binaryArguments, binaryRequest, UniformAIG.encode] using
    mkOr_correct aig input hRoom

theorem mkIf_correct (aig : AIG (Fin K)) (input : AIG.TernaryInput aig)
    (hRoom : K + 2 * (aig.decls.size + 8) ≤ W) :
    mkIf (ternaryRequest W aig (writeRef input.discr) (writeRef input.lhs) (writeRef input.rhs)) =
      entryCode W (aig.mkIfCached input) := by
  let a := aig.mkAndCached ⟨input.discr, input.lhs⟩
  have hCast : aig.decls.size ≤ a.aig.decls.size :=
    AIG.LawfulOperator.le_size (f := AIG.mkAndCached) aig ⟨input.discr, input.lhs⟩
  let input' := input.cast hCast
  let b := a.aig.mkAndCached ⟨input'.discr.not, input'.rhs⟩
  let first := a.ref.cast
    (AIG.LawfulOperator.le_size (f := AIG.mkAndCached) a.aig ⟨input'.discr.not, input'.rhs⟩)
  have hSizeA : a.aig.decls.size ≤ aig.decls.size + 1 := StdBitblastNodeBounds.mkAnd_size aig ⟨input.discr, input.lhs⟩
  have hSizeB : b.aig.decls.size ≤ a.aig.decls.size + 1 :=
    StdBitblastNodeBounds.mkAnd_size a.aig ⟨input'.discr.not, input'.rhs⟩
  have hFits : Fits W aig := fits_of_size aig (by omega) (by omega)
  have hC := fanin_lt_twice_size aig _ (valid_write_ref input.discr)
  have hL := fanin_lt_twice_size aig _ (valid_write_ref input.lhs)
  have hR := fanin_lt_twice_size aig _ (valid_write_ref input.rhs)
  have hArgs := ternaryRequest_values aig input hFits
    (by omega) (by omega) (by omega)
  have hA : callAnd (encode W aig) (writeRef input.discr).val (writeRef input.lhs).val =
      entryCode W a := callAnd_correct (W := W) aig ⟨input.discr, input.lhs⟩ (by omega) (by omega)
  have hB := callAnd_correct (W := W) a.aig ⟨input'.discr.not, input'.rhs⟩ (by omega) (by omega)
  have hB' : callAnd (encode W a.aig) (flip (writeRef input.discr).val)
      (writeRef input.rhs).val = entryCode W b := by
    have hDiscr : (writeRef input'.discr.not).val = flip (writeRef input.discr).val := by
      change (writeRef ((input.discr.cast (aig2 := a.aig) hCast).not)).val = _
      rw [writeRef_not, writeRef_cast]
    have hRight : (writeRef input'.rhs).val = (writeRef input.rhs).val := rfl
    simpa only [hDiscr, hRight, b] using hB
  have hFinal := callOr_correct (W := W) b.aig ⟨first, b.ref⟩ (by omega)
  unfold mkIf
  rw [hArgs.1, hArgs.2.1, hArgs.2.2.1, hArgs.2.2.2, hA]
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  rw [hB']
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  have hEntry : b.aig.mkOrCached ⟨first, b.ref⟩ = aig.mkIfCached input := rfl
  have hFirst : (writeRef first).val = (writeRef a.ref).val := rfl
  rw [← hEntry, ← hFirst]
  exact hFinal

end FairDivision.Optimization.UniformAIG
