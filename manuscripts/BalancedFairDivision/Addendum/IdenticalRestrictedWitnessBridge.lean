import BalancedFairDivision.Addendum.IdenticalHeadlineAdjacentJ
import BalancedFairDivision.Addendum.RestrictedQueryUpperAssembly
import BalancedFairDivision.Recording.ActualDummyRemoval
import Mathlib.Order.ConditionallyCompleteLattice.Finset

set_option autoImplicit false

namespace FairDivision.BF.Addendum

open Recording
open BalancedFairDivision.Addendum.IdenticalHeadlineAdjacentJ (faithfulJ)

/-- A deletion is admissible when its real part, in the original order, has at most two intervals. -/
noncomputable def identicalDeletionAdmissible {m d : ℕ} (C : Set (Fin (m + d))) : Prop :=
  HasAtMostIntervals 2 (realPart (Set.toFinite C).toFinset)

/-- The admissible exact one-item deletions before removing the dummies. -/
def identicalDeletionCandidates {m d : ℕ} (B : Finset (Fin (m + d))) :
    Set (Set (Fin (m + d))) :=
  {C | ∃ e ∈ (B : Set (Fin (m + d))), C = (B : Set (Fin (m + d))) \ {e} ∧
    identicalDeletionAdmissible (m := m) (d := d) C}

/-- The manuscript's restricted deletion interval for an augmented bundle. -/
noncomputable def identicalRestrictedDeletionJ {m d : ℕ}
    (v : Finset (Fin m) → ℝ) (B : Finset (Fin (m + d))) : Set ℝ :=
  faithfulJ (fun C => v (realPart (Set.toFinite C).toFinset))
    (identicalDeletionAdmissible (m := m) (d := d)) (B : Set (Fin (m + d)))

private theorem finiteDeletion_sdiff {N : ℕ} (B : Finset (Fin N)) (e : Fin N) :
    (Set.toFinite ((B : Set (Fin N)) \ {e})).toFinset = B \ {e} := by
  apply Finset.coe_injective
  rw [Set.Finite.coe_toFinset, Finset.coe_sdiff, Finset.coe_singleton]

/-- A shared point of the nonempty restricted deletion intervals gives query-table witnesses.
The rank and dummy cap ensure that the residual witnesses have size `q - 1` or `q - 2`,
where `q = upperSize n m`; the proof never queries a residual of size `q - 3`. -/
theorem restrictedWitnessFeasible_common_of_augmented_deletion_intervals {n m d : ℕ}
    (A : Allocation n (m + d)) (v : Finset (Fin m) → ℝ) (t : ℝ)
    (hCount : m + d = n * upperSize n m) (hq : 0 < upperSize n m) (hd : d < n)
    (hSize : ∀ i : Fin n, (bundle A i).card = upperSize n m ∧
      (bundle A i ∩ dummyLabels m d).card ≤ 1)
    (hConnected : IsIntervalConnected 2 (actualRealAllocation A))
    (hNonempty : ∀ i : Fin n, (identicalDeletionCandidates (m := m) (d := d)
      (bundle A i)).Nonempty)
    (hCommon : ∀ i : Fin n, t ∈ identicalRestrictedDeletionJ v (bundle A i)) :
    RestrictedWitnessFeasible 2 1 (fun _ : Fin n => v) := by
  classical
  refine ⟨actualRealAllocation A,
    actualRealAllocation_balanced hCount (by omega) hq hd A hSize, hConnected, ?_⟩
  have hResidual (i : Fin n) (e : Fin (m + d)) (he : e ∈ bundle A i)
      (hIntervals : HasAtMostIntervals 2 (realPart (bundle A i \ {e}))) :
      CanDelete 1 (realPart ({e} : Finset (Fin (m + d))))
        (bundle (actualRealAllocation A) i) ∧
      realPart (bundle A i \ {e}) ∈ nonadaptiveWitnessQueries m (upperSize n m) := by
    refine ⟨⟨?_, realPart_card_le_one (by simp)⟩, ?_⟩
    · rw [bundle_actualRealAllocation]
      exact realPart_mono (Finset.singleton_subset_iff.mpr he)
    · rw [mem_nonadaptiveWitnessQueries]
      refine ⟨hIntervals, ?_⟩
      let B := bundle A i \ ({e} : Finset (Fin (m + d)))
      have hCard : B.card = upperSize n m - 1 := by
        rw [show B = bundle A i \ {e} from rfl,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he),
          (hSize i).1, Finset.card_singleton]
      have hCap : (B ∩ dummyLabels m d).card ≤ 1 := by
        apply le_trans (Finset.card_le_card _) (hSize i).2
        intro x hx
        obtain ⟨hxB, hxD⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨Finset.sdiff_subset hxB, hxD⟩
      have hReal := FairDivision.Finite.card_removeDummies_full_or_short B (dummyLabels m d)
        (upperSize n m - 1) hCard hCap
      rw [← card_realPart_eq_sdiff B] at hReal
      change (realPart B).card = upperSize n m - 1 ∨
        (realPart B).card = upperSize n m - 2 ∨ (realPart B).card = upperSize n m - 3
      rcases hReal with hFull | hShort
      · exact Or.inl hFull
      · exact Or.inr (Or.inl (by omega))
  let score : Set (Fin (m + d)) → ℝ := fun C => v (realPart (Set.toFinite C).toFinset)
  have hExtrema (i : Fin n) :
      (∃ lo ∈ identicalDeletionCandidates (m := m) (d := d) (bundle A i), score lo ≤ t) ∧
      (∃ hi ∈ identicalDeletionCandidates (m := m) (d := d) (bundle A i), t ≤ score hi) := by
    let candidates := identicalDeletionCandidates (m := m) (d := d) (bundle A i)
    have hImage : (score '' candidates).Nonempty := (hNonempty i).image score
    have hFinite : (score '' candidates).Finite := (Set.toFinite candidates).image score
    have ht : t ∈ Set.Icc (sInf (score '' candidates)) (sSup (score '' candidates)) := hCommon i
    obtain ⟨lo, hlo, hValLo⟩ := hImage.csInf_mem hFinite
    obtain ⟨hi, hhi, hValHi⟩ := hImage.csSup_mem hFinite
    refine ⟨⟨lo, hlo, ?_⟩, ⟨hi, hhi, ?_⟩⟩
    · rw [hValLo]
      exact ht.1
    · rw [hValHi]
      exact ht.2
  intro i j
  obtain ⟨hi, ⟨e, he, rfl, hIntervalsI⟩, hHigh⟩ := (hExtrema i).2
  obtain ⟨lo, ⟨f, hf, rfl, hIntervalsJ⟩, hLow⟩ := (hExtrema j).1
  unfold identicalDeletionAdmissible at hIntervalsI hIntervalsJ
  rw [finiteDeletion_sdiff] at hIntervalsI hIntervalsJ
  dsimp only [score] at hHigh hLow
  rw [finiteDeletion_sdiff] at hHigh hLow
  obtain ⟨hDelI, hQueryI⟩ := hResidual i e he hIntervalsI
  obtain ⟨hDelJ, hQueryJ⟩ := hResidual j f hf hIntervalsJ
  have hComm (k : Fin n) (z : Fin (m + d)) :
      bundle (actualRealAllocation A) k \ realPart ({z} : Finset (Fin (m + d))) =
        realPart (bundle A k \ {z}) := by
    rw [bundle_actualRealAllocation, realPart_sdiff]
  refine ⟨realPart {e}, realPart {f}, hDelI, hDelJ, ?_, ?_, ?_⟩
  · rwa [hComm]
  · rwa [hComm]
  · rw [hComm i e, hComm j f]
    exact hLow.trans hHigh


end FairDivision.BF.Addendum
