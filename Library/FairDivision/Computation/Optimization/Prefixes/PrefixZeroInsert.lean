import FairDivision.Computation.Optimization.Prefixes.PrefixPositive
import FairDivision.Computation.Optimization.Prefixes.PrefixImage

/-!
# Zero-valued padding of finite price profiles

Adding a private zero marker to a bundle leaves every positive or
negative prefix maximum unchanged.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem finitePrefixBest_insert_zero
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (z : α)
    (hz : u z = 0) (k : ℕ) :
    finitePrefixBest u (insert z X) k = finitePrefixBest u X k := by
  rw [finitePrefixBest_eq_filter_pos u (insert z X) k,
    finitePrefixBest_eq_filter_pos u X k]
  have hfilter : (insert z X).filter (fun x => 0 < u x) =
      X.filter (fun x => 0 < u x) := by
    ext x
    by_cases hxz : x = z
    · subst x
      simp [hz, Finset.mem_filter]
    · simp [hxz, Finset.mem_filter, Finset.mem_insert]
  rw [hfilter]

/-- A private `none` marker of value zero does not change prefix maxima. -/
theorem finitePrefixBest_option_pad
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest (fun x : Option α => x.elim 0 u)
      (insert none (X.image some)) k =
    finitePrefixBest u X k := by
  classical
  rw [finitePrefixBest_insert_zero _ _ none (by rfl)]
  have hinj : Set.InjOn (some : α → Option α) X := by
    intro a _ b _ h
    exact Option.some.inj h
  have h := finitePrefixBest_image_of_injOn
    (some : α → Option α) (fun x : Option α => x.elim 0 u) X hinj k
  simpa [Function.comp_def] using h.symm

end FairDivision.Optimization
