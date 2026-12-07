import ArithmeticPrograms.CircuitCompiler.UniformAIGInsertion
import Std.Sat.AIG.Cached

/-! Exact source-code simulation of cached atoms and Boolean gates. The
result includes the actual updated graph, cache markers and raw output fanin;
no semantic-equivalence-only replacement is used by the source generator. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Std.Sat UniformNatTable

variable {K W : ℕ}

theorem fanin_mod_two (r : AIG.Fanin) : r.val % 2 = r.invert.toNat := by
  rcases Nat.mod_two_eq_zero_or_one r.val with h | h <;>
    simp [AIG.Fanin.invert, Nat.and_comm 1, Nat.and_one_is_mod, h]

theorem fanin_value (r : AIG.Fanin) : r.val = 2 * r.gate + r.invert.toNat := by
  rw [← fanin_mod_two r]
  change r.val = 2 * (r.val / 2) + r.val % 2
  omega

@[simp] theorem fanin_mk_value (g : ℕ) (b : Bool) :
    (AIG.Fanin.mk g b).val = 2 * g + b.toNat := by
  simpa using fanin_value (AIG.Fanin.mk g b)

theorem flip_value (r : AIG.Fanin) : flip r.val = (r.flip true).val := by
  rw [fanin_value (r.flip true), AIG.Fanin.gate_flip, AIG.Fanin.invert_flip]
  rw [flip, ← AIG.Fanin.gate, fanin_mod_two]
  cases r.invert <;> simp

def entryCode (W : ℕ) (entry : AIG.Entrypoint (Fin K)) : List Bool :=
  pair (List.replicate (2 * entry.ref.gate + entry.ref.invert.toNat) true)
    (encode W entry.aig)

def binaryRequest (W : ℕ) (aig : AIG (Fin K)) (a b : AIG.Fanin) : List Bool :=
  pair (encode W aig) (UniformNatTable.encode W [a.val, b.val])

theorem graph_binaryRequest (W : ℕ) (aig : AIG (Fin K)) (a b : AIG.Fanin) :
    graph (binaryRequest W aig a b) = encode W aig := by
  simp [graph, binaryRequest]

theorem raw_binaryRequest (aig : AIG (Fin K)) (a b : AIG.Fanin)
    (ha : a.val ≤ W) (hb : b.val ≤ W) :
    rawLeft (binaryRequest W aig a b) = a.val ∧ rawRight (binaryRequest W aig a b) = b.val := by
  simp [rawLeft, rawRight, args, binaryRequest, UniformNatTable.slot_encode,
    min_eq_left ha, min_eq_left hb]

theorem cachedNode_correct (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (hd : Admissible aig d) (h : Fits W aig)
    (hk : kind d ≤ W) (ha : first d ≤ W) (hb : second d ≤ W) :
    cachedNode (request W aig d) =
      match aig.cache.val[d]? with
      | some i => pair (List.replicate (2 * i) true) (encode W aig)
      | none => pair (List.replicate (2 * aig.decls.size) true) (encode W (appendCached aig d hd)) := by
  rw [cachedNode, lookup_request aig d h hk ha hb]
  cases hCache : aig.cache.val[d]? with
  | none => simp [hCache, nodeCount_request aig d h, insert_correct aig d hd h hk ha hb]
  | some i => simp [hCache]

def atomRequest (W : ℕ) (aig : AIG (Fin K)) (j : ℕ) : List Bool :=
  pair (encode W aig) (UniformNatTable.encode W [j])

theorem mkAtom_correct (aig : AIG (Fin K)) (j : Fin K)
    (h : Fits W aig) (hOne : 1 ≤ W) (hj : j.val ≤ W) :
    mkAtom (atomRequest W aig j.val) = entryCode W (aig.mkAtomCached j) := by
  have hRaw : rawLeft (atomRequest W aig j.val) = j.val := by
    simp [rawLeft, args, atomRequest, UniformNatTable.slot_encode, min_eq_left hj]
  unfold mkAtom
  have hReq : makeRequest (atomRequest W aig j.val) 1
      (rawLeft (atomRequest W aig j.val)) 0 = request W aig (.atom j) := by
    rw [hRaw]
    simp [makeRequest, graph, atomRequest, request, kind, first, second,
      UniformAIG.encode]
  rw [hReq, cachedNode_correct aig (.atom j) trivial h hOne hj (Nat.zero_le W)]
  cases hCache : aig.cache.val[AIG.Decl.atom j]? with
  | none =>
      have hHit : aig.cache.get? (.atom j) = none := by
        unfold AIG.Cache.get?
        split <;> simp_all
      cases aig
      unfold AIG.mkAtomCached
      dsimp only at hHit ⊢
      rw [hHit]
      simp [entryCode, appendCached]
  | some idx =>
      let hit : AIG.CacheHit aig.decls (.atom j) :=
        ⟨idx, AIG.Cache.get?_bounds _ _ hCache, AIG.Cache.get?_property _ _ hCache⟩
      have hHit : aig.cache.get? (.atom j) = some hit := by
        unfold AIG.Cache.get?
        split
        · rename_i i hi
          have he : i = idx := Option.some.inj (hi.symm.trans hCache)
          simp [hit, he]
        · simp_all
      cases aig
      unfold AIG.mkAtomCached
      dsimp only at hHit ⊢
      rw [hHit]
      simp [entryCode, hit]

/-- Valid raw arguments are loaded literally, just as in the typed builder. -/
theorem loaded_binaryRequest (aig : AIG (Fin K)) (a b : AIG.Fanin)
    (h : Fits W aig) (ha : a.val ≤ W) (hb : b.val ≤ W)
    (hga : a.gate < aig.decls.size) (hgb : b.gate < aig.decls.size) :
    left (binaryRequest W aig a b) = a.val ∧ right (binaryRequest W aig a b) = b.val := by
  have hr := raw_binaryRequest aig a b ha hb
  have hn : nodeCount (binaryRequest W aig a b) = aig.decls.size := by
    simp only [nodeCount, graph_binaryRequest]
    rw [slot_encode aig h 0 (by omega)]
    simp [scalar]
  simp only [left, right, loaded, hr.1, hr.2, hn]
  simpa only [AIG.Fanin.gate] using And.intro (if_pos hga) (if_pos hgb)

end FairDivision.Optimization.UniformAIG
