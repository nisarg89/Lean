import FairDivision.Finite.ExactFairness.SupportedTransportationSimplePath
import FairDivision.Finite.ExactFairness.SupportedTransportationSingleArc

/-!
# Simultaneous equal-mass transfers along a simple path

Each positive path edge is a removable off-diagonal matrix entry. Moving
the same amount along every edge changes only the first and last row
sums; every intermediate row loses and gains the same amount. The
proof processes the path backwards so a future edge's column is never
modified before its removal.
-/

set_option autoImplicit false

namespace FairDivision.Finite

private theorem moveToDiagonal_otherColumn {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j a b : Fin n) (δ : ℝ)
    (hb : b ≠ j) :
    moveToDiagonal K i j δ a b = K a b := by
  simp [moveToDiagonal, hb]

private theorem moveToDiagonal_rowMass_general {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j a : Fin n) (δ : ℝ) :
    rowMass (moveToDiagonal K i j δ) a =
      rowMass K a + (if a = j then δ else 0) -
        (if a = i then δ else 0) := by
  classical
  by_cases haj : a = j <;> by_cases hai : a = i <;>
    simp [rowMass, moveToDiagonal, haj, hai,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] <;>
    by_cases hji : j = i <;> simp_all

/-- Triangle inequality for entrywise distance between finite transport
matrices. -/
theorem matrixL1_triangle {n : ℕ}
    (X Y Z : Fin n → Fin n → ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, |X a b - Z a b|) ≤
      (∑ a : Fin n, ∑ b : Fin n, |X a b - Y a b|) +
      (∑ a : Fin n, ∑ b : Fin n, |Y a b - Z a b|) := by
  calc
    _ ≤ ∑ a : Fin n, ∑ b : Fin n,
        (|X a b - Y a b| + |Y a b - Z a b|) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      have h : X a b - Z a b =
          (X a b - Y a b) + (Y a b - Z a b) := by ring
      rw [h]
      exact abs_add_le _ _
    _ = (∑ a : Fin n, ∑ b : Fin n, |X a b - Y a b|) +
        (∑ a : Fin n, ∑ b : Fin n, |Y a b - Z a b|) := by
      simp only [Finset.sum_add_distrib]

/-- The directed arcs traversed by a finite row path. -/
inductive PathArc {n : ℕ} :
    Fin n → List (Fin n) → Fin n → Fin n → Prop
  | head {start next : Fin n} {rest : List (Fin n)} :
      PathArc start (next :: rest) start next
  | tail {start next a b : Fin n} {rest : List (Fin n)} :
      PathArc next rest a b → PathArc start (next :: rest) a b

/-- Every path arc's target occurs in the path tail. -/
theorem PathArc.target_mem_tail {n : ℕ}
    {start a b : Fin n} {tail : List (Fin n)}
    (h : PathArc start tail a b) : b ∈ tail := by
  induction h with
  | head => simp
  | tail _ ih => simp [ih]

/-- Move `δ` along every edge of a vertex-simple path while preserving
column supply and support. The row masses change only at the path's
endpoints, and the entrywise distance is bounded by twice the number
of arcs times `δ`. -/
theorem exists_moveAlongSimplePath {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (K : Fin n → Fin n → ℝ) (start sink : Fin n)
    (tail : List (Fin n)) (δ : ℝ)
    (hK : IsColumnStochastic K) (hSupport : SupportedOn E K)
    (hdiag : ∀ j, E j j)
    (hends : (start :: tail).getLast (List.cons_ne_nil _ _) = sink)
    (hnodup : (start :: tail).Nodup)
    (hδ : 0 ≤ δ)
    (hcap : List.IsChain (fun i j => δ ≤ K i j) (start :: tail)) :
    ∃ Z : Fin n → Fin n → ℝ,
      IsColumnStochastic Z ∧ SupportedOn E Z ∧
      (∀ a, rowMass Z a = rowMass K a +
        (if a = sink then δ else 0) -
        (if a = start then δ else 0)) ∧
      (∀ a b, b ∉ tail → Z a b = K a b) ∧
      (∀ a b, a ≠ b → Z a b ≤ K a b) ∧
      (∀ a b, PathArc start tail a b → Z a b = K a b - δ) ∧
      (∑ a : Fin n, ∑ b : Fin n, |Z a b - K a b|) ≤
        2 * tail.length * δ := by
  induction tail generalizing K start with
  | nil =>
      have hsink : sink = start := by simpa using hends.symm
      subst sink
      refine ⟨K, hK, hSupport, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        by_cases ha : a = start <;> simp [ha]
      · intro a b _
        rfl
      · intro a b _
        exact le_rfl
      · intro a b hArc
        cases hArc
      · simp
  | cons next rest ih =>
      have hstart : start ≠ next := by
        have hn := (List.nodup_cons.mp hnodup).1
        exact fun h => hn (by simp [h])
      have hrestnodup : (next :: rest).Nodup :=
        (List.nodup_cons.mp hnodup).2
      have hnextnotrest : next ∉ rest :=
        (List.nodup_cons.mp hrestnodup).1
      have hcapstep : δ ≤ K start next :=
        (List.isChain_cons_cons.mp hcap).1
      have hcaprest : List.IsChain (fun i j => δ ≤ K i j)
          (next :: rest) := (List.isChain_cons_cons.mp hcap).2
      have hendsrest :
          (next :: rest).getLast (List.cons_ne_nil _ _) = sink := by
        simpa using hends
      obtain ⟨Y, hY, hYsupport, hrowY, hfarY, hmonoY, harcY, hl1Y⟩ :=
        ih K next hK hSupport hendsrest
          hrestnodup hcaprest
      have hcapY : δ ≤ Y start next := by
        rw [hfarY start next hnextnotrest]
        exact hcapstep
      let Z := moveToDiagonal Y start next δ
      have hZ : IsColumnStochastic Z :=
        moveToDiagonal_columnStochastic Y start next δ hstart hY hδ hcapY
      have hZsupport : SupportedOn E Z :=
        moveToDiagonal_supported E Y start next δ hYsupport
          (hdiag next) hδ hcapY
      refine ⟨Z, hZ, hZsupport, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        rw [show Z = moveToDiagonal Y start next δ by rfl]
        rw [moveToDiagonal_rowMass_general, hrowY]
        by_cases hanext : a = next <;>
          by_cases hastart : a = start <;>
          simp [hanext, hastart]
      · intro a b hb
        have hbnext : b ≠ next := by
          intro h
          exact hb (by simp [h])
        have hbrest : b ∉ rest := by
          intro h
          exact hb (by simp [h])
        rw [show Z = moveToDiagonal Y start next δ by rfl]
        rw [moveToDiagonal_otherColumn Y start next a b δ hbnext]
        exact hfarY a b hbrest
      · intro a b hab
        have htarget : ¬(a = next ∧ b = next) := by
          intro h
          exact hab (h.1.trans h.2.symm)
        have hle : Z a b ≤ Y a b := by
          simp only [Z, moveToDiagonal, if_neg htarget, add_zero]
          exact sub_le_self _ (by split_ifs <;> linarith)
        exact hle.trans (hmonoY a b hab)
      · intro a b hArc
        cases hArc with
        | head =>
            have hentry := hfarY start next hnextnotrest
            simp [Z, moveToDiagonal, hstart, hentry]
        | tail hsub =>
            have hbrest : b ∈ rest := PathArc.target_mem_tail hsub
            have hbnext : b ≠ next := by
              intro h
              exact hnextnotrest (h ▸ hbrest)
            rw [show Z = moveToDiagonal Y start next δ by rfl]
            rw [moveToDiagonal_otherColumn Y start next a b δ hbnext]
            exact harcY a b hsub
      · have hstep := moveToDiagonal_l1_le Y start next δ hδ
        have htri := matrixL1_triangle Z Y K
        have htotal := htri.trans (add_le_add hstep hl1Y)
        simpa [Z, List.length_cons] using
          (show (∑ a : Fin n, ∑ b : Fin n, |Z a b - K a b|) ≤
            2 * (rest.length + 1) * δ by
              nlinarith [htotal])

end FairDivision.Finite
