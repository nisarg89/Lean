import LiteralWords
import Mathlib.Data.List.Forall2

namespace Physical

def chunkOK (i j : K) (c : Fin 15) : Bool :=
  matchRowsBool i j ((roworder.drop (c.val * 8)).take 8)
    (((PairBound.certifiedRows i j).drop (c.val * 8)).take 8)

theorem matchCheck_of_chunks (i j : K)
    (hlen : (PairBound.certifiedRows i j).length = 113)
    (hchunks : ∀ c : Fin 15, chunkOK i j c = true) : matchCheck i j := by
  rw [matchCheck, List.forall₂_iff_get]
  have hrows : roworder.length = 113 := List.length_finRange
  refine ⟨hrows.trans hlen.symm, fun k hk hh => ?_⟩
  let c : Fin 15 := ⟨k / 8, by omega⟩
  have hindex : c.val * 8 + k % 8 = k := Nat.div_add_mod' k 8
  have hcheck := matchRows_of_bool i j _ _ (hchunks c)
  have hlt : k % 8 < 8 := Nat.mod_lt _ (by decide)
  have ha : k % 8 < ((roworder.drop (c.val * 8)).take 8).length := by
    simp only [List.length_take, List.length_drop, hrows]
    omega
  have hb : k % 8 < (((PairBound.certifiedRows i j).drop (c.val * 8)).take 8).length := by
    simp only [List.length_take, List.length_drop, hlen]
    omega
  have h := hcheck.get ha hb
  simp only [List.get_eq_getElem, List.getElem_take, List.getElem_drop, hindex] at h ⊢
  exact h

end Physical
