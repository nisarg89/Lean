import FairDivision.Computation.Optimization.Duality.NormalizedPriceEndpoints
import FairDivision.Computation.Optimization.Convexity.SignedInterlaceEndpoint

/-!
# Signed interlacing across short and long balanced bundles

After adding a private zero to each short bundle, all bundles have size
`r+1`. The signed prefix profiles stay unchanged, so the equal-size
endpoint theorem gives the optional-deletion comparison.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem signed_interlace_normalized_endpoint
    {α : Type*} [DecidableEq α]
    (r : ℕ) (u : α → ℝ) (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAsize : A.card = r ∨ A.card = r + 1)
    (hBsize : B.card = r ∨ B.card = r + 1)
    (hPos : ∀ k < r,
      finitePrefixBest u A (k + 2) - finitePrefixBest u A (k + 1) ≤
        finitePrefixBest u B (k + 1) - finitePrefixBest u B k)
    (hNeg : ∀ k < r,
      finitePrefixBest (fun x => -u x) B (k + 2) -
          finitePrefixBest (fun x => -u x) B (k + 1) ≤
        finitePrefixBest (fun x => -u x) A (k + 1) -
          finitePrefixBest (fun x => -u x) A k) :
    (∑ x ∈ A, u x) -
        (if A.card = r then max 0 (A.sup' hA u) else A.sup' hA u) ≤
      (∑ x ∈ B, u x) -
        (if B.card = r then min 0 (B.inf' hB u) else B.inf' hB u) := by
  let A' := normalizedPriceBundle r A
  let B' := normalizedPriceBundle r B
  let u' := optionPadPrice u
  have hAc : A'.card = r + 1 := normalizedPriceBundle_card r A hAsize
  have hBc : B'.card = r + 1 := normalizedPriceBundle_card r B hBsize
  have hAn : A'.Nonempty := Finset.card_pos.mp (by rw [hAc]; omega)
  have hBn : B'.Nonempty := Finset.card_pos.mp (by rw [hBc]; omega)
  have hP : ∀ k < A'.card - 1,
      finitePrefixBest u' A' (k + 2) - finitePrefixBest u' A' (k + 1) ≤
        finitePrefixBest u' B' (k + 1) - finitePrefixBest u' B' k := by
    intro k hk
    have hkr : k < r := by rw [hAc] at hk; omega
    simpa only [A', B', u', normalizedPriceBundle_prefix] using hPos k hkr
  have hN : ∀ k < A'.card - 1,
      finitePrefixBest (fun x => -u' x) B' (k + 2) -
          finitePrefixBest (fun x => -u' x) B' (k + 1) ≤
        finitePrefixBest (fun x => -u' x) A' (k + 1) -
          finitePrefixBest (fun x => -u' x) A' k := by
    intro k hk
    have hkr : k < r := by rw [hAc] at hk; omega
    simpa only [A', B', u', normalizedPriceBundle_neg_prefix] using hNeg k hkr
  have hEndpoint := sum_sub_sup_le_sum_sub_inf_of_signed_interlace
    u' A' B' hAn hBn (by rw [hAc, hBc]) hP hN
  rw [normalizedPriceBundle_sum r u A,
    normalizedPriceBundle_sum r u B,
    normalizedPriceBundle_sup r u A hA hAn,
    normalizedPriceBundle_inf r u B hB hBn] at hEndpoint
  exact hEndpoint

end FairDivision.Optimization
