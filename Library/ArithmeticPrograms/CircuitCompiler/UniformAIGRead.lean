import Mathlib.Data.List.GetD
import ArithmeticPrograms.CircuitCompiler.UniformAIGPolytime

/-! Exact finite-table interpretation of Std declaration arrays and caches.
No cache completeness or uniqueness assumption is used. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Complexity.Tactic.PolyTime Std.Sat UniformNatTable

variable {K W : ℕ}

@[simp] theorem fields_length (aig : AIG (Fin K)) :
    (fields aig).length = 1 + 4 * aig.decls.size := by simp [fields]

@[simp] theorem fields_getD (aig : AIG (Fin K)) (j : ℕ)
    (hj : j < 1 + 4 * aig.decls.size) : (fields aig).getD j 0 = scalar aig j := by
  simp [fields, List.getD_eq_getElem, hj]

theorem fits_scalar (aig : AIG (Fin K)) (h : Fits W aig) (j : ℕ)
    (hj : j < 1 + 4 * aig.decls.size) : scalar aig j ≤ W := by
  apply h
  simp only [fields, List.mem_ofFn]
  exact ⟨⟨j, hj⟩, rfl⟩

theorem fits_positive (aig : AIG (Fin K)) (h : Fits W aig) : 0 < W := by
  have h0 := fits_scalar aig h 0 (by omega)
  simp only [scalar, if_pos rfl] at h0
  exact aig.hzero.trans_le h0

theorem slot_encode (aig : AIG (Fin K)) (h : Fits W aig) (j : ℕ)
    (hj : j < 1 + 4 * aig.decls.size) :
    UniformNatTable.slot (encode W aig) j = scalar aig j := by
  rw [encode, UniformNatTable.slot_encode W (fields aig) j (by simpa using hj),
    fields_getD aig j hj, min_eq_left (fits_scalar aig h j hj)]

theorem scalar_row (aig : AIG (Fin K)) (i : Fin aig.decls.size) (c : Fin 4) :
    scalar aig (1 + 4 * i.val + c.val) =
      if c.val = 0 then kind aig.decls[i.val]
      else if c.val = 1 then first aig.decls[i.val]
      else if c.val = 2 then second aig.decls[i.val] else cacheFlag aig i := by
  have hdiv : (1 + 4 * i.val + c.val - 1) / 4 = i.val := by omega
  have hmod : (1 + 4 * i.val + c.val - 1) % 4 = c.val := by omega
  simp [scalar, show ¬1 + 4 * i.val + c.val = 0 by omega, hdiv, hmod, i.isLt]

@[simp] theorem graph_request (W : ℕ) (aig : AIG (Fin K)) (d : AIG.Decl (Fin K)) :
    graph (request W aig d) = encode W aig := by simp [graph, request]

@[simp] theorem args_request (W : ℕ) (aig : AIG (Fin K)) (d : AIG.Decl (Fin K)) :
    args (request W aig d) = UniformNatTable.encode W [kind d, first d, second d] := by
  simp [args, request]

theorem nodeCount_request (aig : AIG (Fin K)) (d : AIG.Decl (Fin K)) (h : Fits W aig) :
    nodeCount (request W aig d) = aig.decls.size := by
  rw [nodeCount, graph_request, slot_encode aig h 0 (by omega)]
  simp [scalar]

theorem query_request (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (hk : kind d ≤ W) (ha : first d ≤ W) (hb : second d ≤ W) :
    queryKind (request W aig d) = kind d ∧ queryFirst (request W aig d) = first d ∧
      querySecond (request W aig d) = second d := by
  simp [queryKind, queryFirst, querySecond, args_request, UniformNatTable.slot_encode,
    min_eq_left hk, min_eq_left ha, min_eq_left hb]

theorem row_request (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (h : Fits W aig) (i : Fin aig.decls.size) :
    rowKind (request W aig d) i.val = kind aig.decls[i.val] ∧
    rowFirst (request W aig d) i.val = first aig.decls[i.val] ∧
    rowSecond (request W aig d) i.val = second aig.decls[i.val] ∧
    rowFlag (request W aig d) i.val = cacheFlag aig i := by
  have hrow (c : Fin 4) := slot_encode aig h (1 + 4 * i.val + c.val) (by omega)
  have h0 := (hrow 0).trans (scalar_row aig i 0)
  have h1 := (hrow 1).trans (scalar_row aig i 1)
  have h2 := (hrow 2).trans (scalar_row aig i 2)
  have h3 := (hrow 3).trans (scalar_row aig i 3)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [rowKind,graph_request] using h0
  · convert h1 using 1 <;> simp [rowFirst,graph_request] <;> congr 1 <;> omega
  · convert h2 using 1 <;> simp [rowSecond,graph_request] <;> congr 1 <;> omega
  · convert h3 using 1 <;> simp [rowFlag,graph_request] <;> congr 1 <;> omega

theorem decl_eq_iff (a b : AIG.Decl (Fin K)) :
    a = b ↔ kind a = kind b ∧ first a = first b ∧ second a = second b := by
  have same {x y : AIG.Fanin} (h : x.val=y.val) : x=y := by
    cases x; cases y; congr
  constructor
  · intro h; subst b; exact ⟨rfl, rfl, rfl⟩
  · intro h
    cases a <;> cases b <;> simp only [kind, first, second] at h
    all_goals try omega
    · rfl
    · congr 1; exact Fin.ext h.2.1
    · congr 1
      · exact same h.2.1
      · exact same h.2.2

/-- A marked matching row is exactly the row named by the actual cache. -/
theorem matching_flag_iff (aig : AIG (Fin K)) (d : AIG.Decl (Fin K))
    (h : Fits W aig) (hk : kind d ≤ W) (ha : first d ≤ W) (hb : second d ≤ W)
    (i : Fin aig.decls.size) :
    (Matches (request W aig d) i.val ∧ rowFlag (request W aig d) i.val = 1) ↔
      aig.cache.val[d]? = some i.val := by
  have hr := row_request aig d h i
  have hq := query_request aig d hk ha hb
  rw [Matches, hr.1, hr.2.1, hr.2.2.1, hq.1, hq.2.1, hq.2.2, hr.2.2.2]
  constructor
  · rintro ⟨hd, hf⟩
    have heq := (decl_eq_iff aig.decls[i.val] d).mpr hd
    simpa [cacheFlag, heq] using hf
  · intro hcache
    have heq := AIG.Cache.get?_property aig.cache d hcache
    refine ⟨(decl_eq_iff _ _).mp heq, ?_⟩
    simp [cacheFlag, heq, hcache]

end FairDivision.Optimization.UniformAIG
