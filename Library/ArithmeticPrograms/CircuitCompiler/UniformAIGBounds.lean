import ArithmeticPrograms.CircuitCompiler.UniformAIGAndCorrectness

/-! Closed internal table-width bounds from the actual upstream AIG size.
Cache membership flags never exceed one; fanins point to earlier nodes. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Std.Sat UniformNatTable

variable {K W : ℕ}

theorem cacheFlag_le_one (aig : AIG (Fin K)) (i : Fin aig.decls.size) :
    cacheFlag aig i ≤ 1 := by unfold cacheFlag; split <;> omega

theorem fanin_lt_twice_size (aig : AIG (Fin K)) (r : AIG.Fanin)
    (hr : r.gate < aig.decls.size) : r.val < 2 * aig.decls.size := by
  rw [fanin_value]
  cases r.invert <;> simp <;> omega

theorem fits_of_size (aig : AIG (Fin K))
    (hK : K ≤ W) (hSize : 2 * (aig.decls.size + 1) ≤ W) : Fits W aig := by
  intro v hv
  simp only [fields, List.mem_ofFn] at hv
  obtain ⟨j, rfl⟩ := hv
  unfold scalar
  split
  · omega
  next hj =>
    split
    next hi =>
      let i : Fin aig.decls.size := ⟨(j.val - 1) / 4, hi⟩
      have hKind : kind aig.decls[i.val] ≤ W := by
        cases aig.decls[i.val] <;> simp [kind] <;> omega
      have hFirst : first aig.decls[i.val] ≤ W := by
        cases hd : aig.decls[i.val] with
        | false => simp [first]
        | atom a => exact a.isLt.le.trans hK
        | gate a b =>
            exact (fanin_lt_twice_size aig a ((aig.hdag i.isLt hd).1.trans i.isLt)).le.trans (by omega)
      have hSecond : second aig.decls[i.val] ≤ W := by
        cases hd : aig.decls[i.val] with
        | false | atom _ => simp [second]
        | gate a b =>
            exact (fanin_lt_twice_size aig b ((aig.hdag i.isLt hd).2.trans i.isLt)).le.trans (by omega)
      dsimp only
      split
      · exact hKind
      · split
        · exact hFirst
        · split
          · exact hSecond
          · exact (cacheFlag_le_one aig i).trans (by omega)
    next _ => exact Nat.zero_le W

/-- One fixed-width field per scalar yields a literal polynomial-size table. -/
theorem encoded_length (W : ℕ) (aig : AIG (Fin K)) :
    (encode W aig).length = 2 * W + 2 + W * (1 + 4 * aig.decls.size) := by
  simp [encode, UniformNatTable.encode, Complexity.pair_length,
    List.length_flatMap, UniformNatTable.field_length, fields_length]
  exact Nat.mul_comm _ _

end FairDivision.Optimization.UniformAIG
