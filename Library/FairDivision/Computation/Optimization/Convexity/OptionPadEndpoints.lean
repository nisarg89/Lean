import FairDivision.Computation.Optimization.Prefixes.PrefixZeroInsert
import FairDivision.Computation.Optimization.Convexity.SignedInterlaceEndpoint

/-!
# Private zero padding for signed-price bundle comparisons

A short bundle acquires a private `none` marker with price zero. This gives
all compared bundles the same cardinality while preserving both signed
prefix profiles and their original total price.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

def optionPad {α : Type*} [DecidableEq α] (X : Finset α) : Finset (Option α) :=
  insert none (X.image some)

def optionPadPrice {α : Type*} (u : α → ℝ) : Option α → ℝ :=
  fun x => x.elim 0 u

theorem optionPad_card {α : Type*} [DecidableEq α]
    (X : Finset α) : (optionPad X).card = X.card + 1 := by
  have hinj : Set.InjOn (some : α → Option α) X := by
    intro a _ b _ h
    exact Option.some.inj h
  simp [optionPad, Finset.card_image_iff.mpr hinj]

theorem optionPad_sum {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) :
    (∑ x ∈ optionPad X, optionPadPrice u x) = ∑ x ∈ X, u x := by
  classical
  have hinj : Set.InjOn (some : α → Option α) X := by
    intro a _ b _ h
    exact Option.some.inj h
  simp [optionPad, optionPadPrice, Finset.sum_image hinj]

theorem optionPad_prefix {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest (optionPadPrice u) (optionPad X) k =
      finitePrefixBest u X k := by
  exact finitePrefixBest_option_pad u X k

theorem optionPad_neg_prefix {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest (fun x => -optionPadPrice u x) (optionPad X) k =
      finitePrefixBest (fun x => -u x) X k := by
  have hfun : (fun x : Option α => -optionPadPrice u x) =
      (fun x : Option α => x.elim 0 (fun a => -u a)) := by
    funext x
    cases x <;> simp [optionPadPrice]
  rw [hfun]
  exact finitePrefixBest_option_pad (fun x => -u x) X k

/-- The padded maximum is the larger of zero and the original maximum. -/
theorem optionPad_sup {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    (optionPad X).sup' (Finset.insert_nonempty none (X.image some))
      (optionPadPrice u) = max 0 (X.sup' hX u) := by
  change (insert none (X.image some)).sup' _ (optionPadPrice u) = _
  have himage : (X.image some).Nonempty := hX.image some
  rw [Finset.sup'_insert (H := himage)]
  rw [Finset.sup'_image himage]
  rfl

/-- The padded minimum is the smaller of zero and the original minimum. -/
theorem optionPad_inf {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    (optionPad X).inf' (Finset.insert_nonempty none (X.image some))
      (optionPadPrice u) = min 0 (X.inf' hX u) := by
  change (insert none (X.image some)).inf' _ (optionPadPrice u) = _
  have himage : (X.image some).Nonempty := hX.image some
  rw [Finset.inf'_insert (H := himage)]
  rw [Finset.inf'_image himage]
  rfl

end FairDivision.Optimization
