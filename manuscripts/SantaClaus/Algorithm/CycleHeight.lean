import SantaClaus.Algorithm.WalkAccess

/-! A single denominator suffices throughout the rounding loop. Bounding
the numerator by that denominator gives a polynomial bit bound. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer EF1FPO.V5RamSize
variable {s : ExchangeInput}

def cycleLimit (s : ExchangeInput) (b : ℕ) :=
  PermutationLoop.rowBound (rootSize s) (4 * (b * rootSize s) + 9)

theorem den_limit (f : RootEdge s → ℚ) :
    arcDen f ≤ (2 : ℤ)^((edgeWord f).length * rootSize s) := by
  have h (r : RootEdge s) : (ratBits (f r)).length ≤ (edgeWord f).length := by
    simpa only [edgeWord,Equiv.symm_apply_apply] using
      PermutationLoop.tab_entry (fun k => ratBits (f ((rootIndex s).symm k))) (rootIndex s r)
  have hp : (∏ r, (f r).den) ≤ ∏ _ : RootEdge s, (2 : ℕ)^(edgeWord f).length :=
    Finset.prod_le_prod fun r _ => ((Estimate.bits_height (f r)).mono (h r)).2
  rw [Finset.prod_const, Finset.card_univ, card_root, ← pow_mul] at hp
  unfold arcDen
  exact_mod_cast hp

theorem scaled_limit (f : RootEdge s → ℚ) (y : RootEdge s → ℤ)
    (hy : ∀ r, 0 ≤ y r ∧ y r ≤ arcDen f) :
    (edgeWord (scaled (arcDen f) y)).length ≤ cycleLimit s (edgeWord f).length := by
  let B := (edgeWord f).length * rootSize s
  have hnum (a : ℤ) (h : 0 ≤ a) (hu : a ≤ arcDen f) : a.natAbs ≤ 2^B := by
    have he : (a.natAbs : ℤ) ≤ (2 : ℤ)^B := by
      rw [Int.natAbs_of_nonneg h]
      exact hu.trans (den_limit f)
    exact_mod_cast he
  apply PermutationLoop.tab_bound
  intro k
  let r := (rootIndex s).symm k
  apply Estimate.bits_bound
  have hd := (arcDen_pos f).le
  have h := height_mkRat (hnum (y r) (hy r).1 (hy r).2) (hnum (arcDen f) hd le_rfl)
  rw [Rat.mkRat_eq_div, ← Int.cast_natCast,Int.natAbs_of_nonneg hd] at h
  exact h

theorem limit_read {α : Type} {e : α → Word} {d : α → ExchangeInput} {b : α → ℕ}
    (h : Writer.Source e d) (hb : N e b) : N e fun a => cycleLimit (d a) (b a) := by
  have n := edges h
  exact n.mul (((N.const 2).mul (((N.const 4).mul (hb.mul n)).add (N.const 9))).add
    (N.const 1))

end SantaClaus.RoundCode
