import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerSource

/-!
# HighD-BiSperner witness bridge

DSZ §7.1 returns, for every coordinate, one negative and one positive
labeled vertex in a common grid cubelet. DFHM §3.1 uses a finite cluster of
grid vertices covering both signs in every coordinate. The forward bridge
below identifies the two mathematical answer relations at the witness level.

This file does **not** prove HighD-BiSperner PPAD-hard. That theorem needs
the succinct Brouwer source reduction (or a checked dimension-changing
reduction from End-of-Line), plus Boolean circuit and polynomial-cost
encodings. The full DSZ search relation also permits a boundary-violation
answer for arbitrary input circuits; `StrongSpernerLabel` promises proper
boundary values, so that branch is impossible for this interface.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {N M : ℕ}

/-- The proper-coloring branch of a DSZ HighD-BiSperner answer. The two
families of signed vertices lie in a single unit cubelet with lower corner
`lower`; coordinates are zero based, unlike the paper's `[M]` notation. -/
structure HighDBiSpernerCubeWitness (S : StrongSpernerLabel N M) where
  lower : Fin N → ℕ
  lower_valid : ∀ i, lower i + 1 < M
  negative : Fin N → Fin N → Fin M
  positive : Fin N → Fin N → Fin M
  negative_in_cube : ∀ i j,
    lower j ≤ (negative i j).val ∧ (negative i j).val ≤ lower j + 1
  positive_in_cube : ∀ i j,
    lower j ≤ (positive i j).val ∧ (positive i j).val ≤ lower j + 1
  negative_label : ∀ i, S.label (negative i) i = false
  positive_label : ∀ i, S.label (positive i) i = true

/-- Enumerate the two `N`-element sign-witness families by using Lean's
standard `Fin.addCases`; no sorting or fresh finite-index arithmetic is
needed. -/
def HighDBiSpernerCubeWitness.points (S : StrongSpernerLabel N M)
    (W : HighDBiSpernerCubeWitness S) :
    Fin (N + N) → Fin N → Fin M :=
  Fin.addCases W.negative W.positive

/-- A common cubelet directly supplies DFHM's unit-cluster condition. -/
theorem HighDBiSpernerCubeWitness.points_cluster
    (S : StrongSpernerLabel N M) (W : HighDBiSpernerCubeWitness S) :
    StrongSpernerLabel.IsCluster (W.points S) := by
  intro a b j
  have hinside (k : Fin (N + N)) :
      W.lower j ≤ (W.points S k j).val ∧
        (W.points S k j).val ≤ W.lower j + 1 := by
    refine Fin.addCases (motive := fun k =>
      W.lower j ≤ (W.points S k j).val ∧
        (W.points S k j).val ≤ W.lower j + 1) ?_ ?_ k
    · intro i
      simpa [HighDBiSpernerCubeWitness.points] using W.negative_in_cube i j
    · intro i
      simpa only [HighDBiSpernerCubeWitness.points, Fin.addCases_right]
        using W.positive_in_cube i j
  rcases hinside a with ⟨hal, hau⟩
  rcases hinside b with ⟨hbl, hbu⟩
  constructor <;> omega

/-- The two DSZ witness families cover both signs in DFHM's sense. -/
theorem HighDBiSpernerCubeWitness.points_cover
    (S : StrongSpernerLabel N M) (W : HighDBiSpernerCubeWitness S) :
    S.CoversSigns (W.points S) := by
  intro i sign
  cases sign with
  | false =>
      exact ⟨Fin.castAdd N i, by
        simpa [HighDBiSpernerCubeWitness.points] using W.negative_label i⟩
  | true =>
      exact ⟨Fin.natAdd N i, by
        simpa only [HighDBiSpernerCubeWitness.points, Fin.addCases_right]
          using W.positive_label i⟩

/-- The DSZ panchromatic cubelet answer is a StrongSperner answer with
`2N` entries. The downstream Pure-Circuit decoder can return a longer
collection; its own finite witness-extraction lemma already handles that. -/
theorem HighDBiSpernerCubeWitness.to_strongSolution
    (S : StrongSpernerLabel N M) (W : HighDBiSpernerCubeWitness S) :
    S.IsSolution (W.points S) :=
  ⟨W.points_cluster S, W.points_cover S⟩


/-- Once a common cubelet has been identified, the covering part of any
StrongSperner solution supplies exactly the two DSZ sign-witness families.
The remaining converse obligation is to extract `lower` from the unit
cluster; this theorem keeps that geometric step explicit. -/
noncomputable def HighDBiSpernerCubeWitness.of_strongSolution_inCube
    (S : StrongSpernerLabel N M) {K : ℕ}
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points)
    (lower : Fin N → ℕ) (hvalid : ∀ i, lower i + 1 < M)
    (hinside : ∀ k j,
      lower j ≤ (points k j).val ∧ (points k j).val ≤ lower j + 1) :
    HighDBiSpernerCubeWitness S where
  lower := lower
  lower_valid := hvalid
  negative := fun i => points (Classical.choose (hsolution.2 i false))
  positive := fun i => points (Classical.choose (hsolution.2 i true))
  negative_in_cube := fun i j =>
    hinside (Classical.choose (hsolution.2 i false)) j
  positive_in_cube := fun i j =>
    hinside (Classical.choose (hsolution.2 i true)) j
  negative_label := fun i => Classical.choose_spec (hsolution.2 i false)
  positive_label := fun i => Classical.choose_spec (hsolution.2 i true)


/-- A nonempty unit cluster of integer-grid points occupies one cubelet.
The coordinate minimum determines its lower corner, except that a
collection entirely on the upper boundary uses the last valid cubelet. -/
theorem StrongSpernerLabel.IsCluster.exists_common_cube
    {N M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K)
    (points : Fin K → Fin N → Fin M)
    (hcluster : StrongSpernerLabel.IsCluster points) :
    ∃ lower : Fin N → ℕ,
      (∀ i, lower i + 1 < M) ∧
      (∀ k j, lower j ≤ (points k j).val ∧
        (points k j).val ≤ lower j + 1) := by
  classical
  let coordinateValues (j : Fin N) : Finset ℕ :=
    Finset.univ.image (fun k : Fin K => (points k j).val)
  have values_nonempty (j : Fin N) : (coordinateValues j).Nonempty := by
    refine ⟨(points ⟨0, hK⟩ j).val, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, rfl⟩
  let lower (j : Fin N) :=
    min ((coordinateValues j).min' (values_nonempty j)) (M - 2)
  refine ⟨lower, ?_, ?_⟩
  · intro j
    have hbound : lower j ≤ M - 2 := Nat.min_le_right _ _
    omega
  · intro k j
    let minValue := (coordinateValues j).min' (values_nonempty j)
    have hk_mem : (points k j).val ∈ coordinateValues j := by
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hmin_le : minValue ≤ (points k j).val :=
      Finset.min'_le (coordinateValues j) _ hk_mem
    have hmin_mem : minValue ∈ coordinateValues j :=
      Finset.min'_mem (coordinateValues j) (values_nonempty j)
    obtain ⟨kmin, _, hkmin⟩ := Finset.mem_image.mp hmin_mem
    have hnear : (points k j).val ≤ minValue + 1 := by
      have h := (hcluster k kmin j).1
      rw [hkmin] at h
      exact h
    have hxlt : (points k j).val < M := (points k j).isLt
    constructor
    · have hlow : lower j ≤ minValue := Nat.min_le_left _ _
      omega
    · by_cases hm : minValue ≤ M - 2
      · have heq : lower j = minValue := Nat.min_eq_left hm
        omega
      · have hgt : M - 2 ≤ minValue := by omega
        have heq : lower j = M - 2 := Nat.min_eq_right hgt
        omega

/-- Every nonempty DFHM unit-cluster answer determines a DSZ panchromatic
cubelet answer. This purely mathematical decoding is distinct from a
polynomial-time word-level decoder. -/
noncomputable def HighDBiSpernerCubeWitness.of_strongSolution
    (S : StrongSpernerLabel N M) {K : ℕ} (hK : 0 < K)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points) :
    HighDBiSpernerCubeWitness S := by
  have hcube :=
    StrongSpernerLabel.IsCluster.exists_common_cube S.side_ge_two hK
      points hsolution.1
  let lower := Classical.choose hcube
  have hvalid : ∀ i, lower i + 1 < M := (Classical.choose_spec hcube).1
  have hinside : ∀ k j,
      lower j ≤ (points k j).val ∧
        (points k j).val ≤ lower j + 1 :=
    (Classical.choose_spec hcube).2
  exact HighDBiSpernerCubeWitness.of_strongSolution_inCube
    S points hsolution lower hvalid hinside

end FairDivision.FE.Hardness
