import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-!
# Indexing a pairing by class and color

A bijection from `Fin m × Bool` to a finite vertex type records `m`
two-element classes. Forgetting the Boolean coordinate gives a map
whose fibers all have cardinality two.
-/

set_option autoImplicit false

namespace FairDivision

/-- The pair class of a vertex under a chosen pair enumeration. -/
def pairClass {V : Type*} {m : ℕ}
    (e : Fin m × Bool ≃ V) (v : V) : Fin m :=
  (e.symm v).1

/-- Every class of a pair enumeration has exactly two vertices. -/
theorem pairClass_fiber_card {V : Type*} [Fintype V] {m : ℕ}
    (e : Fin m × Bool ≃ V) (i : Fin m) :
    ((Finset.univ : Finset V).filter
      (fun v => pairClass e v = i)).card = 2 := by
  classical
  have hfiber : ((Finset.univ : Finset V).filter
      (fun v => pairClass e v = i)) =
      (Finset.univ : Finset Bool).image (fun b => e (i, b)) := by
    ext v
    constructor
    · intro hv
      have hvi : (e.symm v).1 = i := by
        simpa [pairClass] using (Finset.mem_filter.mp hv).2
      apply Finset.mem_image.mpr
      refine ⟨(e.symm v).2, Finset.mem_univ _, ?_⟩
      have hpair : (i, (e.symm v).2) = e.symm v :=
        Prod.ext hvi.symm rfl
      rw [hpair]
      exact e.apply_symm_apply v
    · intro hv
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pairClass]⟩
  have hinj : Function.Injective (fun b : Bool => e (i, b)) := by
    intro b c h
    exact congrArg Prod.snd (e.injective h)
  rw [hfiber, Finset.card_image_of_injective _ hinj]
  simp

end FairDivision
