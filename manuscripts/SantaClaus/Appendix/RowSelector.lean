import SantaClaus.Appendix.Cylinder

/-! The cumulative test used in the transducer implements the exact half-open
subintervals of the rational request row, including zero summands. -/
namespace SantaClaus
noncomputable section

-- uses: rowMultiplicity_eq
theorem firstRowIndex {m d j : ℕ} {B : Finset (Fin m)}
    (l : List (Finset (Fin m) × ℚ)) (hw : ∀ x ∈ l, 0 ≤ x.2 ∧ x.2.den ∣ d)
    (hb : pickBundle d l j = some B)
    (a : ℕ → ℚ) (ha : ∀ i (hi : i < l.length), a i = l[i].2) :
    ∃ i, ∃ hi : i < l.length, l[i].1 = B ∧
      (j : ℚ) < d * ∑ r ∈ Finset.range (i+1), a r ∧
      ∀ k < i, d * (∑ r ∈ Finset.range (k+1), a r) ≤ (j : ℚ) := by
  induction l generalizing j a with
  | nil => simp [pickBundle] at hb
  | cons x xs ih =>
    have hx := hw x (List.mem_cons_self ..)
    have he := rowMultiplicity_eq hx.1 hx.2
    have ha0 : a 0 = x.2 := ha 0 (by simp)
    rw [pickBundle] at hb
    split at hb
    · rename_i hj
      refine ⟨0,by simp,Option.some.inj hb,?_,by simp⟩
      simpa [ha0,← he] using (show (j : ℚ) < rowMultiplicity d x.2 by exact_mod_cast hj)
    · rename_i hj
      have hl := le_of_not_gt hj
      obtain ⟨i,hi,hb',hu,hlo⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) hb
        (fun r => a (r+1)) (fun r hr => ha (r+1) (by simpa using hr))
      rw [Nat.cast_sub hl] at hu
      refine ⟨i+1,by simpa using hi,hb',?_,?_⟩
      · rw [Finset.sum_range_succ',ha0,mul_add,← he]
        linarith
      · intro k hk
        cases k with
        | zero =>
          rw [Finset.sum_range_one,ha0,← he]
          exact_mod_cast hl
        | succ k =>
          have hn := hlo k (by omega)
          rw [Nat.cast_sub hl] at hn
          rw [Finset.sum_range_succ',ha0,mul_add,← he]
          linarith

-- uses: firstRowIndex rowDenominator_spec rowLabel_eq
theorem requestedIndex {I : Inst} (D : RequestLaw I) (u : Fin I.n) {j : ℕ}
    (hj : j < rowDenominator (D.rows u)) (a : ℕ → ℚ)
    (ha : ∀ i (hi : i < (D.rows u).length), a i = (D.rows u)[i].2) :
    let d := rowDenominator (D.rows u)
    ∃ i, ∃ hi : i < (D.rows u).length, (D.rows u)[i].1 = rowLabel D u j ∧
      (j : ℚ) < d * ∑ r ∈ Finset.range (i+1), a r ∧
      ∀ k < i, d * (∑ r ∈ Finset.range (k+1), a r) ≤ (j : ℚ) := by
  exact firstRowIndex (D.rows u)
    (fun x hx => ⟨D.pos u x hx,(rowDenominator_spec (D.rows u)).2.1 x hx⟩)
    (rowLabel_eq D u hj) a ha

end
end SantaClaus
