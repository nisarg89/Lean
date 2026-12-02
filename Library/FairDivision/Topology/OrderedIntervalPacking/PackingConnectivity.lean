import FairDivision.Topology.OrderedIntervalPacking.FixedMinimum
import FairDivision.Topology.FiniteOrderComplex.Restriction
import FairDivision.Topology.NerveConnectivity.NullHomotopyZero
import FairDivision.Topology.NerveConnectivity.OperationalOpenCoverGluing

/-! Connectivity of a fixed-credit packing complex by resolving doubled quotas. -/

set_option autoImplicit false

namespace FairDivision.Topology.OrderedIntervalPacking.PackingConnectivity

open FairDivision.Topology.OrderedIntervalPacking.Spec FairDivision.Topology.OrderedIntervalPacking.FixedMinimum
open FairDivision.Topology.FiniteOrderComplex FairDivision.Topology.NerveConnectivity
open scoped BigOperators

theorem packingComplex_noPairs (m k : ℕ) {columns : ℕ} (problem : PackingSpec columns)
    (hpairs : problem.pairs = ∅) (fits : totalMinimum problem ≤ m) :
    NullConnectedSet k (simplicialRealization (packingComplex m problem)) := by
  have stock : (∑ c, problem.minimum c) ≤ m := by simpa [totalMinimum, hpairs] using fits
  letI : Nonempty (FixedPacking m problem.minimum) :=
    fixedPacking_nonempty m _ stock
  have hcomplex :
      packingComplex m problem =
        constrainedComplex (fun x : OrderedColumns m columns =>
          ∀ c, problem.minimum c ≤ (x.val c).card) := by
    ext F
    simp [packingComplex, constrainedComplex, hpairs]
  rw [hcomplex]
  exact NullConnectedSpace.ofHomotopyEquiv
    (restrictedOrderHomeomorph (fun x : OrderedColumns m columns =>
      ∀ c, problem.minimum c ≤ (x.val c).card)).toHomotopyEquiv
    (fixedPacking_nullConnected m k _ stock)

private theorem prefix_sup {V : Type*} (C : ℕ → PreAbstractSimplicialComplex V) (a : ℕ) :
    (⨆ i : Fin (a + 1), C i) = C a ⊔ (⨆ i : Fin a, C i) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact le_sup_of_le_right (le_iSup (fun j : Fin a => C j) j)
    · exact le_sup_left
  · apply sup_le
    · exact le_iSup (fun i : Fin (a + 1) => C i) (Fin.last a)
    · apply iSup_le
      intro i
      exact le_iSup (fun i : Fin (a + 1) => C i) i.castSucc

/-- A packing problem fits as soon as its budget fits. Each extra item of
slack permits one more degree of connectivity in the split gluing. -/
private theorem packingProperties (m : ℕ) {columns : ℕ} (problem : PackingSpec columns)
    (fits : totalMinimum problem ≤ m) :
    Nonempty (simplicialRealization (packingComplex m problem)) ∧
    ∀ k, totalMinimum problem + k + 1 ≤ m →
      NullConnectedSet k (simplicialRealization (packingComplex m problem)) := by
  classical
  have aux (fuel : ℕ) (P : PackingSpec columns) (count : P.pairs.card ≤ fuel)
      (stock : totalMinimum P ≤ m) :
      Nonempty (simplicialRealization (packingComplex m P)) ∧
      ∀ k, totalMinimum P + k + 1 ≤ m →
        NullConnectedSet k (simplicialRealization (packingComplex m P)) := by
    induction fuel generalizing P with
    | zero =>
      have empty : P.pairs = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨(packingComplex_noPairs m 0 P empty stock).1,
        fun k _ => packingComplex_noPairs m k P empty stock⟩
    | succ fuel ih =>
      by_cases empty : P.pairs = ∅
      · exact ⟨(packingComplex_noPairs m 0 P empty stock).1,
          fun k _ => packingComplex_noPairs m k P empty stock⟩
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      let split (a : ℕ) := resolvePair P p hp a (P.quota p - a)
      let C (a : ℕ) := packingComplex m (split a)
      have fewer (a b : ℕ) : (resolvePair P p hp a b).pairs.card ≤ fuel := by
        change (P.pairs.erase p).card ≤ fuel
        rw [Finset.card_erase_of_mem hp]
        omega
      have split_total {a : ℕ} (ha : a ≤ P.quota p) :
          totalMinimum (split a) = totalMinimum P := by
        have identity := resolve_minimum_total P p hp a (P.quota p - a)
        change totalMinimum (split a) + P.quota p = _ at identity
        omega
      have cover :
          packingComplex m P = ⨆ a : Fin (P.quota p + 1), C a :=
        packingComplex_resolve_cover m P p hp
      have segment {a : ℕ} (ha : a ≤ P.quota p) :=
        ih (split a) (fewer a (P.quota p - a)) ((split_total ha).trans_le stock)
      constructor
      · obtain ⟨x⟩ := (segment (Nat.zero_le _)).1
        refine ⟨⟨x.val, simplicialRealization_mono ?_ x.property⟩⟩
        rw [cover]
        exact le_iSup (fun a : Fin (P.quota p + 1) => C a) 0
      · intro k budget
        have piece {a : ℕ} (ha : a ≤ P.quota p) :
            NullConnectedSet k (simplicialRealization (C a)) :=
          (segment ha).2 k (by rw [split_total ha]; exact budget)
        have prefix_connected (a : ℕ) (ha : a ≤ P.quota p) :
            NullConnectedSet k (simplicialRealization (⨆ i : Fin (a+1), C i)) := by
          induction a with
          | zero =>
            rw [prefix_sup]
            simpa using piece ha
          | succ a hprev =>
            rw [prefix_sup]
            let overlap := resolvePair P p hp (a+1) (P.quota p - (a+1) + 1)
            have intersection :
                C (a+1) ⊓ (⨆ i : Fin (a+1), C i) = packingComplex m overlap :=
              packingComplex_prefix_overlap m P p hp (by omega) ha
            have overlap_total : totalMinimum overlap = totalMinimum P + 1 := by
              have identity := resolve_minimum_total P p hp (a+1) (P.quota p - (a+1) + 1)
              change totalMinimum overlap + P.quota p = _ at identity
              omega
            have overlap_properties :=
              ih overlap (fewer (a+1) (P.quota p - (a+1) + 1)) (by rw [overlap_total]; omega)
            have old := hprev (by omega)
            have new := piece ha
            by_cases zero : k = 0
            · subst k
              rw [simplicialRealization_sup, nullConnectedSet_zero_iff_isPathConnected]
              apply IsPathConnected.union
                ((nullConnectedSet_zero_iff_isPathConnected _).mp new)
                ((nullConnectedSet_zero_iff_isPathConnected _).mp old)
              rw [← simplicialRealization_inf, intersection]
              obtain ⟨point⟩ := overlap_properties.1
              exact ⟨point.val, point.property⟩
            · apply operationalBinaryGluing_of_openCover k (by omega) _ _ new old
              rw [intersection]
              exact overlap_properties.2 (k - 1) (by rw [overlap_total]; omega)
        rw [cover]
        exact prefix_connected _ le_rfl
  exact aux problem.pairs.card problem le_rfl fits

theorem packingComplex_nonempty (m : ℕ) {columns : ℕ} (problem : PackingSpec columns)
    (fits : totalMinimum problem ≤ m) :
    Nonempty (simplicialRealization (packingComplex m problem)) :=
  (packingProperties m problem fits).1

theorem packingComplex_nullConnected (m k : ℕ) {columns : ℕ} (problem : PackingSpec columns)
    (fits : totalMinimum problem + k + 1 ≤ m) :
    NullConnectedSet k (simplicialRealization (packingComplex m problem)) :=
  (packingProperties m problem (by omega)).2 k fits

end FairDivision.Topology.OrderedIntervalPacking.PackingConnectivity
