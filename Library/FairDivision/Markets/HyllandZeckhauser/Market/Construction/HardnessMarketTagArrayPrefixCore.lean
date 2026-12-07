import Mathlib.Tactic

/-!
# Array invariant for the FE row-major valuation-tag producer

The graph-to-market program fills one preallocated array in row-major
order. This elementary invariant makes every earlier position agree with
the intended numeric descriptor product and leaves later positions
unconstrained. It is designed for the IMP+ array-store loop.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketTagArrayPrefix

/-- Positions strictly before the cursor already contain the target
row-major tag. -/
def PrefixFilled (target current : List ℕ) (i : ℕ) : Prop :=
  current.length = target.length ∧
  i ≤ target.length ∧
  ∀ (j : ℕ) (hj : j < i)
    (hc : j < current.length) (ht : j < target.length),
    current[j] = target[j]

theorem PrefixFilled.zero (target current : List ℕ)
    (hlen : current.length = target.length) :
    PrefixFilled target current 0 := by
  refine ⟨hlen, Nat.zero_le _, ?_⟩
  intro j hj
  omega

/-- Storing the correct next tag extends the completed prefix by one. -/
theorem PrefixFilled.step (target current : List ℕ)
    (i : ℕ) (hI : PrefixFilled target current i)
    (hi : i < target.length) :
    PrefixFilled target
      (current.set i target[i]) (i + 1) := by
  rcases hI with ⟨hlen, hle, hprefix⟩
  have hci : i < current.length := by omega
  refine ⟨by simpa using hlen, by omega, ?_⟩
  intro j hj hc ht
  by_cases hji : j = i
  · subst j
    simp [hci]
  · have hjold : j < i := by omega
    have hjc : j < current.length := by simpa using hc
    have hset :=
      List.getElem_set_of_ne
        (l := current) (i := i) (j := j)
        (Ne.symm hji) target[i] hc
    exact hset.trans (hprefix j hjold hjc ht)

/-- Once the cursor reaches the array length, every tag is exact. -/
theorem PrefixFilled.finish (target current : List ℕ)
    (hI : PrefixFilled target current target.length) :
    current = target := by
  rcases hI with ⟨hlen, _, hprefix⟩
  apply List.ext_getElem hlen
  intro j hc ht
  exact hprefix j ht hc ht

end MarketTagArrayPrefix
end FairDivision.FE.Hardness
