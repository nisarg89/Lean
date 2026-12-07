import FairDivision.Finite.ExactFairness.SupportedTransportationPathMove

/-!
# Finite termination measure for supported row balancing

A path move only removes mass from off-diagonal entries. If its amount
is limited by an edge, that edge disappears; if it is limited by an
endpoint imbalance, one row becomes balanced. The sum of the two
finite support counts is the intended recursion measure.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- Positive off-diagonal entries in matching coordinates. -/
noncomputable def offDiagonalPositiveEntries {n : ℕ}
    (K : Fin n → Fin n → ℝ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun e => e.1 ≠ e.2 ∧ 0 < K e.1 e.2)

/-- Rows whose total mass differs from the unit target. -/
noncomputable def unbalancedRows {n : ℕ}
    (K : Fin n → Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => rowMass K i ≠ 1)

/-- Natural-number measure for the finite path-correction recursion. -/
noncomputable def transportMeasure {n : ℕ}
    (K : Fin n → Fin n → ℝ) : ℕ :=
  (offDiagonalPositiveEntries K).card + (unbalancedRows K).card

/-- Losing an off-diagonal positive entry strictly decreases the
transport measure if no imbalance is created. -/
theorem transportMeasure_lt_of_edge_drop {n : ℕ}
    (K Z : Fin n → Fin n → ℝ)
    (hedge : offDiagonalPositiveEntries Z ⊂
      offDiagonalPositiveEntries K)
    (hrow : unbalancedRows Z ⊆ unbalancedRows K) :
    transportMeasure Z < transportMeasure K := by
  have he := Finset.card_lt_card hedge
  have hr := Finset.card_le_card hrow
  dsimp [transportMeasure]
  omega

/-- Balancing an endpoint strictly decreases the transport measure
if no new off-diagonal entry is created. -/
theorem transportMeasure_lt_of_row_drop {n : ℕ}
    (K Z : Fin n → Fin n → ℝ)
    (hedge : offDiagonalPositiveEntries Z ⊆
      offDiagonalPositiveEntries K)
    (hrow : unbalancedRows Z ⊂ unbalancedRows K) :
    transportMeasure Z < transportMeasure K := by
  have he := Finset.card_le_card hedge
  have hr := Finset.card_lt_card hrow
  dsimp [transportMeasure]
  omega

/-- Pointwise off-diagonal monotonicity prevents any new positive
transfer edge. -/
theorem offDiagonalPositiveEntries_mono {n : ℕ}
    (K Z : Fin n → Fin n → ℝ)
    (hmono : ∀ i j, i ≠ j → Z i j ≤ K i j) :
    offDiagonalPositiveEntries Z ⊆ offDiagonalPositiveEntries K := by
  classical
  intro e he
  rcases e with ⟨i, j⟩
  have hij : i ≠ j ∧ 0 < Z i j := by
    simpa [offDiagonalPositiveEntries] using he
  simp [offDiagonalPositiveEntries, hij.1,
    lt_of_lt_of_le hij.2 (hmono i j hij.1)]

/-- If a positive off-diagonal entry is removed and no entry is
increased off diagonal, the positive-edge set shrinks properly. -/
theorem offDiagonalPositiveEntries_ssubset_of_zero {n : ℕ}
    (K Z : Fin n → Fin n → ℝ)
    (hmono : ∀ i j, i ≠ j → Z i j ≤ K i j)
    (a b : Fin n) (hab : a ≠ b)
    (hpos : 0 < K a b) (hzero : Z a b = 0) :
    offDiagonalPositiveEntries Z ⊂
      offDiagonalPositiveEntries K := by
  classical
  have hsubset := offDiagonalPositiveEntries_mono K Z hmono
  apply (Finset.ssubset_iff_of_subset hsubset).2
  refine ⟨(a, b), ?_, ?_⟩
  · simp [offDiagonalPositiveEntries, hab, hpos]
  · simp [offDiagonalPositiveEntries, hzero]

/-- A path move cannot make a previously balanced row unbalanced when
its two endpoints were unbalanced before the move. -/
theorem unbalancedRows_mono_of_path {n : ℕ}
    (K Z : Fin n → Fin n → ℝ) (start sink : Fin n) (δ : ℝ)
    (hstart : rowMass K start ≠ 1) (hsink : rowMass K sink ≠ 1)
    (hrow : ∀ a, rowMass Z a = rowMass K a +
      (if a = sink then δ else 0) -
      (if a = start then δ else 0)) :
    unbalancedRows Z ⊆ unbalancedRows K := by
  classical
  intro a ha
  by_contra hnot
  have hKa : rowMass K a = 1 := by
    simpa [unbalancedRows] using hnot
  have has : a ≠ start := by
    intro h
    exact hstart (by simpa [h] using hKa)
  have hat : a ≠ sink := by
    intro h
    exact hsink (by simpa [h] using hKa)
  have hZa : rowMass Z a = 1 := by
    simpa [has, hat, hKa] using hrow a
  have hZneq : rowMass Z a ≠ 1 := by
    simpa [unbalancedRows] using ha
  exact hZneq hZa

/-- Balancing a formerly unbalanced row makes the imbalance set
shrink properly whenever no other row becomes unbalanced. -/
theorem unbalancedRows_ssubset_of_balance {n : ℕ}
    (K Z : Fin n → Fin n → ℝ)
    (hmono : unbalancedRows Z ⊆ unbalancedRows K)
    (a : Fin n) (hKa : rowMass K a ≠ 1)
    (hZa : rowMass Z a = 1) :
    unbalancedRows Z ⊂ unbalancedRows K := by
  classical
  apply (Finset.ssubset_iff_of_subset hmono).2
  refine ⟨a, ?_, ?_⟩
  · simp [unbalancedRows, hKa]
  · simp [unbalancedRows, hZa]

/-- If the transfer amount equals the source surplus, the source row
is balanced afterward. -/
theorem start_not_unbalanced_of_full_transfer {n : ℕ}
    (K Z : Fin n → Fin n → ℝ) (start sink : Fin n) (δ : ℝ)
    (hneq : start ≠ sink)
    (hδ : δ = rowMass K start - 1)
    (hrow : ∀ a, rowMass Z a = rowMass K a +
      (if a = sink then δ else 0) -
      (if a = start then δ else 0)) :
    start ∉ unbalancedRows Z := by
  classical
  have hZ : rowMass Z start = 1 := by
    have h := hrow start
    simp [hneq, hδ] at h
    linarith
  simp [unbalancedRows, hZ]

/-- If the transfer amount equals the sink deficit, the sink row is
balanced afterward. -/
theorem sink_not_unbalanced_of_full_transfer {n : ℕ}
    (K Z : Fin n → Fin n → ℝ) (start sink : Fin n) (δ : ℝ)
    (hneq : start ≠ sink)
    (hδ : δ = 1 - rowMass K sink)
    (hrow : ∀ a, rowMass Z a = rowMass K a +
      (if a = sink then δ else 0) -
      (if a = start then δ else 0)) :
    sink ∉ unbalancedRows Z := by
  classical
  have hZ : rowMass Z sink = 1 := by
    have h := hrow sink
    simp [Ne.symm hneq, hδ] at h
    linarith
  simp [unbalancedRows, hZ]

end FairDivision.Finite
