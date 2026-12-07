import FairDivision.Finite.ExactFairness.SupportedTransportationBottleneck

/-!
# Facts about arcs of a simple positive transport path

These bridge a selected path arc to the finite support measure used in
the row-balancing induction.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- Every arc of a vertex-simple path has distinct endpoints. -/
theorem PathArc.ne_of_nodup {n : ℕ}
    {start a b : Fin n} {tail : List (Fin n)}
    (hArc : PathArc start tail a b) :
    (start :: tail).Nodup → a ≠ b := by
  induction hArc with
  | head =>
      intro hnodup
      have hnext := (List.nodup_cons.mp hnodup).1
      intro h
      exact hnext (by simp [h])
  | tail _ ih =>
      intro hnodup
      exact ih (List.nodup_cons.mp hnodup).2

/-- Each arc of a positive-entry path has strictly positive mass. -/
theorem PathArc.positive {n : ℕ}
    (K : Fin n → Fin n → ℝ)
    {start a b : Fin n} {tail : List (Fin n)}
    (hArc : PathArc start tail a b) :
    List.IsChain (PositiveArc K) (start :: tail) → 0 < K a b := by
  induction hArc with
  | head =>
      intro hchain
      exact (List.isChain_cons_cons.mp hchain).1
  | tail _ ih =>
      intro hchain
      exact ih (List.isChain_cons_cons.mp hchain).2

end FairDivision.Finite
