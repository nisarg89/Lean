import FairDivision.Finite.ExactFairness.SupportedTransportationPathMove

/-!
# Capacity of a finite positive-entry path

A nonempty positive-entry path has a positive minimum edge mass. That
minimum, together with the endpoint surplus and deficit, determines a
positive transfer amount in the row-balancing iteration.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- The least edge mass on a nonempty finite path. The empty path's
value is a harmless placeholder; theorems below assume nonempty tail. -/
def pathBottleneck {n : ℕ} (K : Fin n → Fin n → ℝ)
    (start : Fin n) : List (Fin n) → ℝ
  | [] => 0
  | [next] => K start next
  | next :: following :: rest =>
      min (K start next) (pathBottleneck K next (following :: rest))

/-- Every positive-entry finite path of at least one arc has positive
bottleneck capacity. -/
theorem pathBottleneck_pos {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start : Fin n)
    (tail : List (Fin n)) (hchain : List.IsChain (PositiveArc K)
      (start :: tail)) (hne : tail ≠ []) :
    0 < pathBottleneck K start tail := by
  induction tail generalizing start with
  | nil => contradiction
  | cons next rest ih =>
      have hstep : 0 < K start next :=
        (List.isChain_cons_cons.mp hchain).1
      cases rest with
      | nil => simpa [pathBottleneck] using hstep
      | cons following rest =>
          have htail : List.IsChain (PositiveArc K)
              (next :: following :: rest) :=
            (List.isChain_cons_cons.mp hchain).2
          have hother := ih next htail (by simp)
          simpa [pathBottleneck, lt_min_iff] using And.intro hstep hother

/-- The path bottleneck is no greater than every traversed entry. -/
theorem pathBottleneck_le_chain {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start : Fin n)
    (tail : List (Fin n)) (hne : tail ≠ []) :
    List.IsChain (fun i j => pathBottleneck K start tail ≤ K i j)
      (start :: tail) := by
  induction tail generalizing start with
  | nil => contradiction
  | cons next rest ih =>
      cases rest with
      | nil =>
          simp [pathBottleneck, List.isChain_cons_cons]
      | cons following rest =>
          have htail := ih next (by simp)
          apply List.isChain_cons_cons.mpr
          constructor
          · exact min_le_left _ _
          · exact htail.imp (fun _ _ h => (min_le_right _ _).trans h)

/-- The least capacity is attained by one directed path arc. -/
theorem pathBottleneck_attained {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start : Fin n)
    (tail : List (Fin n)) (hne : tail ≠ []) :
    ∃ a b : Fin n,
      PathArc start tail a b ∧ pathBottleneck K start tail = K a b := by
  induction tail generalizing start with
  | nil => contradiction
  | cons next rest ih =>
      cases rest with
      | nil =>
          exact ⟨start, next, PathArc.head, rfl⟩
      | cons following rest =>
          let b := pathBottleneck K next (following :: rest)
          by_cases h : K start next ≤ b
          · refine ⟨start, next, PathArc.head, ?_⟩
            simp [pathBottleneck, b, min_eq_left h]
          · obtain ⟨a, c, hArc, hEq⟩ :=
              ih next (by simp)
            refine ⟨a, c, PathArc.tail hArc, ?_⟩
            have hb : b ≤ K start next := le_of_lt (lt_of_not_ge h)
            simpa [pathBottleneck, b, min_eq_right hb] using hEq

/-- Endpoint surplus, endpoint deficit, and all path entries admit one
strictly positive common transfer amount. -/
theorem exists_positive_pathTransferAmount {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start : Fin n)
    (tail : List (Fin n))
    (hchain : List.IsChain (PositiveArc K) (start :: tail))
    (hne : tail ≠ []) (surplus deficit : ℝ)
    (hsurplus : 0 < surplus) (hdeficit : 0 < deficit) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ surplus ∧ δ ≤ deficit ∧
      List.IsChain (fun i j => δ ≤ K i j) (start :: tail) := by
  let b := pathBottleneck K start tail
  have hb : 0 < b := pathBottleneck_pos K start tail hchain hne
  let δ := min surplus (min deficit b)
  refine ⟨δ, ?_, ?_, ?_, ?_⟩
  · exact lt_min hsurplus (lt_min hdeficit hb)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · have hcap := pathBottleneck_le_chain K start tail hne
    apply hcap.imp
    intro i j hij
    exact ((min_le_right surplus (min deficit b)).trans
      (min_le_right deficit b)).trans hij


/-- The canonical positive transfer amount reaches one of the two
endpoint gaps or an actual path edge. This is the progress alternative
used by the finite balancing recursion. -/
theorem exists_critical_pathTransferAmount {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start : Fin n)
    (tail : List (Fin n))
    (hchain : List.IsChain (PositiveArc K) (start :: tail))
    (hne : tail ≠ []) (surplus deficit : ℝ)
    (hsurplus : 0 < surplus) (hdeficit : 0 < deficit) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ surplus ∧ δ ≤ deficit ∧
      List.IsChain (fun i j => δ ≤ K i j) (start :: tail) ∧
      (δ = surplus ∨ δ = deficit ∨
        ∃ a b : Fin n, PathArc start tail a b ∧ δ = K a b) := by
  let b := pathBottleneck K start tail
  have hb : 0 < b := pathBottleneck_pos K start tail hchain hne
  let δ := min surplus (min deficit b)
  have hcapacity : List.IsChain (fun i j => δ ≤ K i j)
      (start :: tail) := by
    have hchain' := pathBottleneck_le_chain K start tail hne
    apply hchain'.imp
    intro i j hij
    exact ((min_le_right surplus (min deficit b)).trans
      (min_le_right deficit b)).trans hij
  refine ⟨δ, lt_min hsurplus (lt_min hdeficit hb),
    min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), hcapacity, ?_⟩
  rcases le_total surplus (min deficit b) with hs | hs
  · exact Or.inl (by simp [δ, min_eq_left hs])
  rcases le_total deficit b with hd | hd
  · exact Or.inr (Or.inl (by simp [δ, min_eq_right hs, min_eq_left hd]))
  · obtain ⟨a, c, hArc, hEq⟩ := pathBottleneck_attained K start tail hne
    refine Or.inr (Or.inr ⟨a, c, hArc, ?_⟩)
    have hδb : δ = b := by
      change min surplus (min deficit b) = b
      rw [min_eq_right hs, min_eq_right hd]
    exact hδb.trans hEq

end FairDivision.Finite
