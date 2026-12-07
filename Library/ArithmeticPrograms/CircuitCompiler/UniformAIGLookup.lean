import ArithmeticPrograms.CircuitCompiler.UniformAIGScalar

/-! The finite table search returns exactly the actual Std cache reply,
even when the cache is incomplete or the declaration array has duplicates. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Std.Sat UniformNatTable

variable {K W : ℕ}

theorem hitIndex_request_none (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (h : Fits W aig) (hk : kind d ≤ W) (ha : first d ≤ W) (hb : second d ≤ W)
    (hCache : aig.cache.val[d]? = none) :
    hitIndex (request W aig d) = aig.decls.size := by
  unfold hitIndex
  rw [nodeCount_request aig d h]
  have hFalse : ∀ i ∈ List.range aig.decls.size,
      decide (Matches (request W aig d) i ∧ rowFlag (request W aig d) i = 1) = false := by
    intro i hi
    have hi' : i < aig.decls.size := List.mem_range.mp hi
    apply decide_eq_false
    intro hm
    have hh := (matching_flag_iff aig d h hk ha hb ⟨i, hi'⟩).mp hm
    simp [hCache] at hh
  simpa using List.findIdx_eq_length_of_false hFalse

theorem hitIndex_request_some (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (h : Fits W aig) (hk : kind d ≤ W) (ha : first d ≤ W) (hb : second d ≤ W)
    (j : ℕ) (hCache : aig.cache.val[d]? = some j) :
    hitIndex (request W aig d) = j := by
  have hj := AIG.Cache.get?_bounds aig.cache d hCache
  unfold hitIndex
  rw [nodeCount_request aig d h]
  apply (List.findIdx_eq (by simpa using hj)).mpr
  constructor
  · simpa only [List.getElem_range, decide_eq_true_eq] using
      (matching_flag_iff aig d h hk ha hb ⟨j, hj⟩).mpr hCache
  · intro i hij
    simp only [List.getElem_range]
    apply decide_eq_false
    intro hm
    have hh := (matching_flag_iff aig d h hk ha hb ⟨i, hij.trans hj⟩).mp hm
    have heq : i = j := by simpa [hCache] using hh.symm
    omega

theorem lookup_request (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (h : Fits W aig) (hk : kind d ≤ W) (ha : first d ≤ W) (hb : second d ≤ W) :
    lookup (request W aig d) = ((aig.cache.val[d]?).map (· + 1)).getD 0 := by
  cases hCache : aig.cache.val[d]? with
  | none => simp [lookup, hitIndex_request_none aig d h hk ha hb hCache,
      nodeCount_request aig d h, hCache]
  | some j =>
      have hj := AIG.Cache.get?_bounds aig.cache d hCache
      simp [lookup, hitIndex_request_some aig d h hk ha hb j hCache,
        nodeCount_request aig d h, hj, hCache]

end FairDivision.Optimization.UniformAIG
