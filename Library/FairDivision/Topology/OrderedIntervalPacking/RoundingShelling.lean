import FairDivision.Topology.OrderedIntervalPacking.CreditShelling
import FairDivision.Topology.NerveConnectivity.OperationalFiniteCover
import FairDivision.Topology.FiniteSimplexSupport

/-! Gluing the maximal-credit subcomplexes in colex order. -/

set_option autoImplicit false

namespace FairDivision.Topology.OrderedIntervalPacking.RoundingShelling

open FairDivision.Finite.OrderedRounding FairDivision.Topology.FiniteOrderComplex FairDivision.Topology.OrderedIntervalPacking.CreditShelling
open FairDivision.Topology FairDivision.Topology.NerveConnectivity

private theorem mem_iSup_iff {I V : Type*} (C : I → PreAbstractSimplicialComplex V)
    (F : Finset V) : F ∈ (⨆ i, C i) ↔ ∃ i, F ∈ C i := by
  change F ∈ (⋃ K ∈ Set.range C, K.faces) ↔ ∃ i, F ∈ (C i).faces
  simp

theorem ordered_rounding_connected_of_lower {n m columns short dummy : ℕ}
    (hn : 2 ≤ n) (hd : dummy < n) (label : Fin columns → Fin n)
    (lower : ∀ T : Finset (Fin n), T.card ≤ dummy →
      NullConnectedSet (n - dummy + T.card - 1)
        (simplicialRealization (lowerCreditComplex (m := m) (short := short)
          (dummy := dummy) label T))) :
    NullConnectedSpace (n - 1) (OrderPoint (OrderedRounding m short dummy label)) := by
  classical
  let R := OrderedRounding m short dummy label
  let C := lowerCreditComplex (m := m) (short := short) (dummy := dummy) label
  let MaxCredit := {T : Colex (Finset (Fin n)) // (ofColex T).card = dummy}
  letI : Fintype (Colex (Finset (Fin n))) := inferInstanceAs (Fintype (Finset (Fin n)))
  letI : Fintype MaxCredit := Fintype.ofFinite _
  let stock (T : MaxCredit) : Finset (Fin n) := ofColex T.val
  obtain ⟨start, _, hstart⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hd.le)
  letI : Nonempty MaxCredit := ⟨⟨toColex start, hstart⟩⟩
  let fac (T : MaxCredit) := C (stock T)
  let earlier (T : MaxCredit) := (⨆ U : {U : MaxCredit // U < T}, fac U.val)
  let through (T : MaxCredit) := (⨆ U : {U : MaxCredit // U ≤ T}, fac U.val)
  have through_eq (T : MaxCredit) : through T = fac T ⊔ earlier T := by
    apply le_antisymm
    · apply iSup_le
      rintro ⟨U, hU⟩
      rcases lt_or_eq_of_le hU with less | rfl
      · exact le_sup_of_le_right (le_iSup (fun U : {U : MaxCredit // U < T} => fac U.val) ⟨U, less⟩)
      · exact le_sup_left
    · apply sup_le
      · exact le_iSup (fun U : {U : MaxCredit // U ≤ T} => fac U.val) ⟨T, le_rfl⟩
      · apply iSup_le
        rintro ⟨U, hU⟩
        exact le_iSup (fun U : {U : MaxCredit // U ≤ T} => fac U.val) ⟨U, hU.le⟩
  have earlier_le (T : MaxCredit) :
      NullConnectedSet (n - 1) (simplicialRealization (through T)) := by
    apply wellFounded_lt.induction T
    intro T ih
    have cardT : (stock T).card = dummy := T.property
    have full : NullConnectedSet (n-1) (simplicialRealization (fac T)) := by
      have size : n - dummy + (stock T).card - 1 = n - 1 := by omega
      exact size ▸ lower (stock T) cardT.le
    let previous := (Finset.univ : Finset MaxCredit).filter (fun U => U < T)
    by_cases previous_nonempty : previous.Nonempty
    · let P := previous.max' previous_nonempty
      have hP_mem : P ∈ (Finset.univ : Finset MaxCredit).filter (fun U => U < T) :=
        Finset.max'_mem previous previous_nonempty
      have hP : P < T := (Finset.mem_filter.mp hP_mem).2
      have previous_eq : earlier T = through P := by
        apply le_antisymm
        · apply iSup_le
          rintro ⟨U, hU⟩
          have below : U ≤ P := Finset.le_max' previous U
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
          exact le_iSup (fun U : {U : MaxCredit // U ≤ P} => fac U.val) ⟨U, below⟩
        · apply iSup_le
          rintro ⟨U, hU⟩
          exact le_iSup (fun U : {U : MaxCredit // U < T} => fac U.val) ⟨U, hU.trans_lt hP⟩
      have old : NullConnectedSet (n-1) (simplicialRealization (earlier T)) :=
        previous_eq.symm ▸ ih P hP
      let ridgeSet := (stock T).filter (fun a =>
        ∃ U : MaxCredit, U < T ∧ stock U ∩ stock T = (stock T).erase a)
      let Ridge := {a : Fin n // a ∈ ridgeSet}
      letI : Fintype Ridge := Fintype.ofFinite _
      let restriction (a : Ridge) := C ((stock T).erase a.val)
      have ridge_basis (U : MaxCredit) (hU : U < T) :
          ∃ a : Ridge, stock U ∩ stock T ⊆ (stock T).erase a.val := by
        have same : (stock U).card = (stock T).card := U.property.trans T.property.symm
        obtain ⟨a, ha, V, hVcard, earlierV, equal, included⟩ :=
          earlier_credit_ridge same (show toColex (stock U) < toColex (stock T) from hU)
        let V' : MaxCredit := ⟨toColex V, hVcard.trans cardT⟩
        exact ⟨⟨a, Finset.mem_filter.mpr ⟨ha, ⟨V', earlierV, equal⟩⟩⟩, included⟩
      letI : Nonempty Ridge := ⟨(ridge_basis P hP).choose⟩
      have overlap :
          fac T ⊓ earlier T = ⨆ a : Ridge, restriction a := by
        ext F
        change (F ∈ fac T ∧ F ∈ earlier T) ↔ F ∈ (⨆ a : Ridge, restriction a)
        rw [show earlier T = ⨆ U : {U : MaxCredit // U < T}, fac U.val from rfl]
        rw [mem_iSup_iff, mem_iSup_iff]
        constructor
        · rintro ⟨hT, ⟨⟨U, hU⟩, hFU⟩⟩
          obtain ⟨a, included⟩ := ridge_basis U hU
          refine ⟨a, lowerCreditComplex_mono label included ?_⟩
          rw [← lowerCreditComplex_inter]
          exact ⟨hFU, hT⟩
        · rintro ⟨a, hF⟩
          have exists_earlier := (Finset.mem_filter.mp a.property).2
          obtain ⟨U, hU, equal⟩ := exists_earlier
          have both : F ∈ C (stock U) ⊓ C (stock T) := by
            rwa [lowerCreditComplex_inter, equal]
          exact ⟨both.2, ⟨⟨U, hU⟩, both.1⟩⟩
      have goodCover : OperationalNerveHypotheses (n-2) restriction := by
        constructor
        · obtain ⟨point⟩ := (lower ∅ (by simp)).1
          exact ⟨point.val, fun a => simplicialRealization_mono
            (lowerCreditComplex_mono label (Finset.empty_subset _)) point.property⟩
        · intro J hJ bound
          let removed : Finset (Fin n) := J.map ⟨Subtype.val, Subtype.val_injective⟩
          have removed_subset : removed ⊆ stock T := by
            intro s hs
            obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hs
            exact (Finset.mem_filter.mp a.property).1
          have intersection : coverIntersection (fun a => simplicialRealization (restriction a)) J =
              simplicialRealization (C (stock T \ removed)) := by
            ext w
            simp only [coverIntersection, Set.mem_iInter]
            constructor
            · intro hall
              obtain ⟨a₀, ha₀⟩ := hJ
              refine ⟨(hall a₀ ha₀).1, fun x hx s hs => ?_⟩
              refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp ((hall a₀ ha₀).2 x hx hs)).2, ?_⟩
              intro hm
              obtain ⟨a, ha, equal⟩ := Finset.mem_map.mp hm
              exact (Finset.mem_erase.mp ((hall a ha).2 x hx hs)).1 equal.symm
            · intro h a ha
              refine ⟨h.1, fun x hx s hs => ?_⟩
              obtain ⟨inside, absent⟩ := Finset.mem_sdiff.mp (h.2 x hx hs)
              exact Finset.mem_erase.mpr ⟨fun equal => absent
                (Finset.mem_map.mpr ⟨a, ha, equal.symm⟩), inside⟩
          have remaining_card := Finset.card_sdiff_add_card_eq_card removed_subset
          have removed_card : removed.card = J.card := Finset.card_map _
          have degree : n - dummy + (stock T \ removed).card - 1 = n - 2 + 1 - J.card := by
            omega
          rw [intersection, ← degree]
          exact lower _ (by omega)
      rw [through_eq]
      apply operationalBinaryGluing_of_openCover (n - 1) (by omega) _ _ full old
      rw [overlap, show n - 1 - 1 = n - 2 by omega]
      exact operationalFiniteCover (n-2) restriction goodCover
    · have none : earlier T = ⊥ := by
        apply bot_unique
        apply iSup_le
        rintro ⟨U, hU⟩
        exact (previous_nonempty ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩⟩).elim
      simpa only [through_eq, none, sup_bot_eq] using full
  let last := (Finset.univ : Finset MaxCredit).max' Finset.univ_nonempty
  have all : orderComplex R = through last := by
    rw [lowerCreditComplex_cover hd.le label]
    apply le_antisymm
    · apply iSup_le
      rintro ⟨S, hS⟩
      let U : MaxCredit := ⟨toColex S, hS⟩
      have leLast : U ≤ last := Finset.le_max' _ _ (Finset.mem_univ _)
      exact le_iSup (fun U : {U : MaxCredit // U ≤ last} => fac U.val) ⟨U, leLast⟩
    · apply iSup_le
      rintro ⟨U, _⟩
      exact le_iSup (fun S : {S : Finset (Fin n) // S.card = dummy} => C S.val)
        ⟨stock U, U.property⟩
  change NullConnectedSet (n - 1) (simplicialRealization (orderComplex R))
  rw [all]
  exact earlier_le last

end FairDivision.Topology.OrderedIntervalPacking.RoundingShelling
