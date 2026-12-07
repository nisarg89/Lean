import ArithmeticPrograms.CircuitCompiler.UniformAIGLookup

/-! Exact source-level simulation of Std's declaration/cache append. This is
representation bookkeeping; arithmetic circuit semantics remain the imported
Std bit-blaster theorems. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Complexity.Tactic.PolyTime Std.Sat UniformNatTable

variable {K W : ℕ}

def Admissible (aig : AIG (Fin K)) : AIG.Decl (Fin K) → Prop
  | .false | .atom _ => True
  | .gate a b => a.gate < aig.decls.size ∧ b.gate < aig.decls.size

/-- The exact append-and-cache operation used on a Std cache miss. -/
def appendCached (aig : AIG (Fin K)) (d : AIG.Decl (Fin K)) (hd : Admissible aig d) :
    AIG (Fin K) where
  decls := aig.decls.push d
  cache := aig.cache.insert aig.decls d
  hdag := by
    intro i a b hi heq
    rw [Array.getElem_push] at heq
    split at heq
    · exact aig.hdag _ heq
    · have hiSucc : i < aig.decls.size+1 := by simpa using hi
      have hiEq : i = aig.decls.size := by omega
      subst i
      cases d with
      | false => contradiction
      | atom x => contradiction
      | gate x y =>
        cases heq
        exact hd
  hzero := by simpa using Nat.zero_lt_succ aig.decls.size
  hconst := by simp [Array.getElem_push, aig.hzero, aig.hconst]

@[simp] theorem appendCached_size (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (hd : Admissible aig d) : (appendCached aig d hd).decls.size = aig.decls.size + 1 := by
  simp [appendCached]

theorem cacheFlag_append_old (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (hd : Admissible aig d) (i : Fin aig.decls.size) :
    cacheFlag (appendCached aig d hd) ⟨i.val, by simpa using Nat.lt_succ_of_lt i.isLt⟩ =
      if aig.decls[i.val] = d then 0 else cacheFlag aig i := by
  simp only [cacheFlag, appendCached, Array.getElem_push_lt, AIG.Cache.insert,
    Std.HashMap.getElem?_insert,Array.getElem_push_lt i.isLt]
  by_cases heq : aig.decls[i.val] = d
  · simp [heq, show aig.decls.size ≠ i.val by omega,Array.getElem_push,i.isLt]
  · simp [heq,Ne.symm heq,Array.getElem_push,i.isLt]

theorem cacheFlag_append_last (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (hd : Admissible aig d) :
    cacheFlag (appendCached aig d hd) ⟨aig.decls.size, by simp⟩ = 1 := by
  simp [cacheFlag, appendCached, AIG.Cache.insert]

theorem insertionField_correct (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (hd : Admissible aig d) (h : Fits W aig)
    (hk : kind d ≤ W) (ha : first d ≤ W) (hb : second d ≤ W)
    (j : ℕ) (hj : j < 1 + 4 * (aig.decls.size + 1)) :
    insertionField (pair (request W aig d) (List.replicate j true)) =
      scalar (appendCached aig d hd) j := by
  have hCount := nodeCount_request aig d h
  have hQuery := query_request aig d hk ha hb
  simp only [insertionField, pairFst_pair, pairSnd_pair, List.length_replicate, hCount]
  by_cases hz : j = 0
  · subst j; simp [scalar, appendCached]
  · let i := (j - 1) / 4
    let c := (j - 1) % 4
    have hi : i < aig.decls.size + 1 := by dsimp [i]; omega
    have hc : c < 4 := Nat.mod_lt _ (by decide)
    have hDecompose : j = 1 + 4 * i + c := by dsimp [i, c]; omega
    have hi' : i < (appendCached aig d hd).decls.size := by simpa using hi
    have rhs := scalar_row (appendCached aig d hd) ⟨i, hi'⟩ ⟨c,hc⟩
    change scalar _ (1+4*i+c) = _ at rhs
    rw [← hDecompose] at rhs
    rw [rhs, if_neg hz]
    by_cases hLast : i = aig.decls.size
    · have hrow : (appendCached aig d hd).decls[i] = d := by
        change (aig.decls.push d)[i] = d
        simp [Array.getElem_push, hLast]
      have hflag : cacheFlag (appendCached aig d hd) ⟨i,hi'⟩ = 1 := by
        simpa only [hLast] using cacheFlag_append_last aig d hd
      change (if i=aig.decls.size then _ else _) = _
      rw [if_pos hLast]
      simp only [hQuery.1,hQuery.2.1,hQuery.2.2,hrow,hflag]
      rfl
    · have hiOld : i < aig.decls.size := by omega
      have hRow := row_request aig d h ⟨i, hiOld⟩
      have hMatch : Matches (request W aig d) i ↔ aig.decls[i] = d := by
        rw [Matches, hRow.1, hRow.2.1, hRow.2.2.1,
          hQuery.1, hQuery.2.1, hQuery.2.2]
        exact (decl_eq_iff _ _).symm
      have hOldIndex : j < 1 + 4 * aig.decls.size := by omega
      have old := scalar_row aig ⟨i, hiOld⟩ ⟨c, hc⟩
      change scalar _ (1+4*i+c) = _ at old
      rw [← hDecompose] at old
      have hFlag := cacheFlag_append_old aig d hd ⟨i, hiOld⟩
      have hrow : (appendCached aig d hd).decls[i]=aig.decls[i] := by
        exact Array.getElem_push_lt hiOld
      change (if i=aig.decls.size then _ else if c=3 ∧ Matches (request W aig d) i then 0 else _) = _
      rw [if_neg hLast,graph_request,slot_encode aig h j hOldIndex,old]
      simp only [hrow,hFlag,hMatch]
      by_cases h0 : c=0 <;> by_cases h1 : c=1 <;> by_cases h2 : c=2 <;>
        by_cases hm : aig.decls[i]=d <;> simp_all <;> omega

theorem insert_correct (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (hd : Admissible aig d) (h : Fits W aig)
    (hk : kind d ≤ W) (ha : first d ≤ W) (hb : second d ≤ W) :
    insert (request W aig d) = encode W (appendCached aig d hd) := by
  rw [insert, produce_eq]
  simp only [graph_request, UniformAIG.encode, UniformNatTable.width_encode,
    nodeCount_request aig d h]
  congr 1
  apply List.ext_getElem
  · simp [fields_length, appendCached_size]
  · intro j hj hj'
    simp only [List.getElem_map, List.getElem_range]
    rw [insertionField_correct aig d hd h hk ha hb j (by simpa using hj)]
    have hbound : j < 1+4*(appendCached aig d hd).decls.size := by simpa [fields_length] using hj
    exact (fields_getD (appendCached aig d hd) j hbound).symm.trans (List.getD_eq_getElem _ _ hj')

end FairDivision.Optimization.UniformAIG
