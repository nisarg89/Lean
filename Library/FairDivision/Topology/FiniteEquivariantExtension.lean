import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Cyclic extension of cake scores

Tietze extends all real coordinates at once. Averaging the evaluations on
simultaneously translated points and indices restores equivariance without
changing the scores on the closed invariant set.
-/

namespace FairDivision.Topology.FiniteEquivariantExtension

open scoped BigOperators

/-- Extend an equivariant vector of scores from a closed invariant subset of a
normal space. The source action is unbundled so it can be used directly with
cake-path realizations. In particular, the domain can be a compact metrizable
space and the closed subset can be the zero set of a continuous map. -/
theorem exists_equivariant_extension {p : ℕ} [NeZero p]
    {X I : Type*} [TopologicalSpace X] [NormalSpace X] {s : Set X}
    (act : ZMod p → X → X) (shift : ZMod p → I → I)
    (hAct : ∀ a b x, act (a + b) x = act a (act b x))
    (hShift : ∀ a b i, shift (a + b) i = shift a (shift b i))
    (hContinuous : ∀ a, Continuous (act a))
    (hs : IsClosed s) (hInvariant : ∀ a x, x ∈ s → act a x ∈ s)
    (scores : C(s, I → ℝ))
    (hScores : ∀ a (x : s) i,
      scores ⟨act a x, hInvariant a x x.property⟩ (shift a i) = scores x i) :
    ∃ extension : C(X, I → ℝ), extension.restrict s = scores ∧
      ∀ a x i, extension (act a x) (shift a i) = extension x i := by
  classical
  obtain ⟨raw, hRaw⟩ := scores.exists_restrict_eq hs
  let extension : C(X, I → ℝ) :=
    ⟨fun x i => (∑ a : ZMod p, raw (act a x) (shift a i)) / Fintype.card (ZMod p), by
      apply continuous_pi
      intro i
      apply Continuous.div_const
      exact continuous_finsetSum _ fun a _ =>
        (continuous_apply (shift a i)).comp (raw.continuous.comp (hContinuous a))⟩
  refine ⟨extension, ?_, ?_⟩
  · ext x i
    change (∑ a : ZMod p, raw (act a x) (shift a i)) / Fintype.card (ZMod p) = scores x i
    have hTerm (a : ZMod p) : raw (act a x) (shift a i) = scores x i := by
      exact (congrArg (fun f : C(s, I → ℝ) =>
        f ⟨act a x, hInvariant a x x.property⟩ (shift a i)) hRaw).trans (hScores a x i)
    have hCard : (Fintype.card (ZMod p) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_congr rfl (fun a _ => hTerm a), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (div_eq_iff hCard).2 (mul_comm _ _)
  · intro b x i
    change (∑ a : ZMod p, raw (act a (act b x)) (shift a (shift b i))) / _ =
      (∑ a : ZMod p, raw (act a x) (shift a i)) / _
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight b) _ _ fun a => by
      change raw (act a (act b x)) (shift a (shift b i)) =
        raw (act (a + b) x) (shift (a + b) i)
      rw [hAct, hShift]

/-- The cyclic shift on the `p` real coordinates indexed by `ZMod p`. -/
theorem exists_cyclic_extension {p : ℕ} [NeZero p]
    {X : Type*} [TopologicalSpace X] [NormalSpace X] {s : Set X}
    (act : ZMod p → X → X) (hAct : ∀ a b x, act (a + b) x = act a (act b x))
    (hContinuous : ∀ a, Continuous (act a))
    (hs : IsClosed s) (hInvariant : ∀ a x, x ∈ s → act a x ∈ s)
    (scores : C(s, ZMod p → ℝ))
    (hScores : ∀ a (x : s) i,
      scores ⟨act a x, hInvariant a x x.property⟩ (a + i) = scores x i) :
    ∃ extension : C(X, ZMod p → ℝ), extension.restrict s = scores ∧
      ∀ a x i, extension (act a x) (a + i) = extension x i :=
  exists_equivariant_extension act (· + ·) hAct add_assoc hContinuous hs hInvariant scores hScores


end FairDivision.Topology.FiniteEquivariantExtension
