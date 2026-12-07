import Algorithms.Complexity.Kuhn.WordPrograms.KuhnPointerSlots
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnOutgoingExact
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnNestedWordListLayout
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEdgeIrrefl

/-! Exact directed pointer agreement on the complete fixed-width word universe. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnPointerAgreement
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open UniformLaxProgramFP (child)
open SpernerKuhnOrientedAttemptTM2 (rawOutgoing rawOutgoing_filter rawOutgoing_length_le)
open CRNT.Analysis.SpernerN KuhnPointerPrograms

noncomputable def pointers (A : Attempt) (label : W → W) (hf : label ∈ FP) : FPWordPointerPair where
  ruler := fun frame => List.replicate (KuhnMeshFrame.width frame) true
  predecessor := fun frame w => incoming A label (pair frame w)
  successor := fun frame w => outgoing A label (pair frame w)
  rulerFP := KuhnMeshFrame.sizes.2.2.mem_FP
  predecessorFP := mem_FP_comp (mem_FP_pair Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP) (physical A hf).2
  successorFP := mem_FP_comp (mem_FP_pair Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP) (physical A hf).1
  predecessorLength := fun frame w => by simpa only [pairSnd_pair] using (lengths A label (pair frame w)).2
  successorLength := fun frame w => by simpa only [pairSnd_pair] using (lengths A label (pair frame w)).1

private theorem indexed {α : Type} (xs : List (Option α)) (t : α) :
    (∃ k < xs.length, xs[k]?.join = some t) ↔ t ∈ xs.filterMap id := by
  constructor
  · rintro ⟨k,hk,h⟩
    apply List.mem_filterMap.mpr
    refine ⟨xs[k], List.getElem_mem hk, ?_⟩
    simpa only [List.getElem?_eq_getElem hk, Option.join_some, id_eq] using h
  · intro h
    obtain ⟨o, ho, rfl⟩ := List.mem_filterMap.mp h
    obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp ho
    exact ⟨k, hk, by simp only [List.getElem?_eq_getElem hk, Option.join_some, eq]⟩

private theorem spellInject {d q : ℕ} :
    Function.Injective (kuhnRecursiveStateToList (n := d) (q := q)) := by
  intro a b h
  simpa only [kuhnRecursiveStateFromList?_encode, Option.some.injEq] using
    congrArg (kuhnRecursiveStateFromList? d q) h

private theorem rejected {d q : ℕ} (map : KuhnRecursiveState d q → Option (KuhnRecursiveState d q))
    (v : W) (len : v.length = kuhnNestedWordBits d q)
    (bad : kuhnRecursiveStateFromList? d q v = none) :
    liftKuhnRecursiveStateListMap map v = v := by
  have parser : kuhnRecursiveStateFromWord? (eolWordOfList v len) = none := by
    simpa [kuhnRecursiveStateFromList?, eolWordOfList?, len] using bad
  simp [liftKuhnRecursiveStateListMap, eolWordOfList?, len, liftKuhnRecursiveStateMap, parser, eolWordToList_ofList]

private theorem outgoing_on_state {d q : ℕ} (A : Attempt) (source : W)
    (top : SpernerColoring d q) (label : W → W)
    (reads : ∀ p : Pt d q, (label (pair source (block (List.ofFn p.1)))).length = (top.color p).val)
    (s : KuhnRecursiveState d q) :
    outgoing A label (pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList s)) =
      (kuhnNestedColoringFromTop top).successorListSpec (kuhnRecursiveStateToList s) := by
  let C := kuhnNestedColoringFromTop top
  let z := pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList s)
  have size : count z = d + 4 := by simp [count, z]
  have sound (k : ℕ) (hit : outgoingHit A label (child z k)) :
      ∃ t, KuhnNestedEdge C s t ∧ candidate A (child z k) = kuhnRecursiveStateToList t := by
    have check := KuhnPointerSlots.exact_outgoing A source top label reads s k
    have present := check.1.mp hit
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp present
    have within : k < (rawOutgoing C s).length := by
      by_contra h
      rw [getElem?_neg (rawOutgoing C s) k h] at ht
      cases ht
    have member := (indexed (rawOutgoing C s) t).mp ⟨k, within, ht⟩
    rw [rawOutgoing_filter] at member
    exact ⟨t, C.outgoingCandidates_sound s t member, check.2 t ht⟩
  have complete (t : KuhnRecursiveState d q) (edge : KuhnNestedEdge C s t) :
      ∃ k < count z, outgoingHit A label (child z k) := by
    have member := C.outgoingCandidates_complete edge
    rw [← rawOutgoing_filter] at member
    obtain ⟨k, hk, h⟩ := (indexed _ t).mpr member
    exact ⟨k, by rw [size]; exact hk.trans_le (rawOutgoing_length_le C s),
      (KuhnPointerSlots.exact_outgoing A source top label reads s k).1.mpr (by simp [C, h])⟩
  change scan A (outgoingHit A label) z = C.successorListSpec (kuhnRecursiveStateToList s)
  cases hs : C.successorState? s with
  | none =>
      have reject : ¬ ∃ k < count z, outgoingHit A label (child z k) := by
        rintro ⟨k, _, hit⟩
        obtain ⟨t, edge, _⟩ := sound k hit
        have eq := C.successorState?_eq_of_edge s t edge
        simp [hs] at eq
      rw [scan_default A _ _ reject, KuhnNestedColoring.successorListSpec,
        liftKuhnRecursiveStateListMap_failed _ _ hs]
      simp [z]
  | some t =>
      have edge := C.successorState?_sound s t hs
      rw [KuhnNestedColoring.successorListSpec_of_edge _ _ _ edge]
      apply scan_select A _ z (fun w => w = kuhnRecursiveStateToList t) (complete t edge)
      intro k _ hit
      obtain ⟨r, hr, h⟩ := sound k hit
      exact h.trans (congrArg kuhnRecursiveStateToList (KuhnNestedEdge.successor_unique C s r t hr edge))

private theorem incoming_on_state {d q : ℕ} (A : Attempt) (source : W)
    (top : SpernerColoring d q) (label : W → W)
    (reads : ∀ p : Pt d q, (label (pair source (block (List.ofFn p.1)))).length = (top.color p).val)
    (s : KuhnRecursiveState d q) :
    incoming A label (pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList s)) =
      (kuhnNestedColoringFromTop top).predecessorListSpec (kuhnRecursiveStateToList s) := by
  let C := kuhnNestedColoringFromTop top
  let z := pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList s)
  have size : count z = d + 4 := by simp [count, z]
  have rawSpell (k : ℕ) :
      let reply := (kuhnRawLocalCandidates s)[k]?.join
      (successful A (child z k) ↔ reply.isSome) ∧
        ∀ t, reply = some t → candidate A (child z k) = kuhnRecursiveStateToList t := by
    simpa only [kuhnRecursiveStateFromList?_encode, Option.bind_some] using
      KuhnPointerSlots.unpack A source (kuhnRecursiveStateToList s) (kuhnRecursiveStateToList_length s) k
  have sound (k : ℕ) (hit : incomingHit A label (child z k)) :
      ∃ t, KuhnNestedEdge C t s ∧ candidate A (child z k) = kuhnRecursiveStateToList t := by
    obtain ⟨success, distinct, forward⟩ := hit
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((rawSpell k).1.mp success)
    have hc := (rawSpell k).2 t ht
    have spell : target A (child z k) = pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList t) := by
      simp only [target, child, pairFst_pair, z] at hc ⊢
      rw [hc]
    rw [spell, outgoing_on_state A source top label reads t] at forward
    have diff : kuhnRecursiveStateToList t ≠ kuhnRecursiveStateToList s := by
      change candidate A (child z k) ≠ pairSnd (pairFst (child z k)) at distinct
      rw [hc] at distinct
      simpa only [child, pairFst_pair, z, pairSnd_pair] using distinct
    have returns : C.successorListSpec (kuhnRecursiveStateToList t) = kuhnRecursiveStateToList s := by
      simpa only [child, pairFst_pair, z, pairSnd_pair] using forward
    cases hs : C.successorState? t with
    | none =>
        exact False.elim (diff ((liftKuhnRecursiveStateListMap_failed _ _ hs).symm.trans returns))
    | some r =>
        have eq := spellInject ((liftKuhnRecursiveStateListMap_success _ _ _ hs).symm.trans returns)
        subst r
        exact ⟨t, C.successorState?_sound t s hs, hc⟩
  have complete (t : KuhnRecursiveState d q) (edge : KuhnNestedEdge C t s) :
      ∃ k < count z, incomingHit A label (child z k) := by
    have member := edge.source_mem_localCandidates
    rw [← kuhnRawLocalCandidates_filter] at member
    obtain ⟨k, hk, h⟩ := (indexed _ t).mpr member
    have hc := (rawSpell k).2 t h
    have spell : target A (child z k) = pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList t) := by
      simp only [target, child, pairFst_pair, z] at hc ⊢
      rw [hc]
    refine ⟨k, by rw [size]; exact hk.trans_le (kuhnRawLocalCandidates_length_le s), ?_, ?_, ?_⟩
    · exact (rawSpell k).1.mpr (by simp [h])
    · change candidate A (child z k) ≠ pairSnd (pairFst (child z k))
      rw [hc]
      simpa only [child, pairFst_pair, z, pairSnd_pair] using
        (fun h => edge.ne (spellInject h) : kuhnRecursiveStateToList t ≠ kuhnRecursiveStateToList s)
    · rw [spell, outgoing_on_state A source top label reads t,
        KuhnNestedColoring.successorListSpec_of_edge _ _ _ edge]
      simp [z, child]
  change scan A (incomingHit A label) z = C.predecessorListSpec (kuhnRecursiveStateToList s)
  cases hs : C.predecessorState? s with
  | none =>
      have reject : ¬ ∃ k < count z, incomingHit A label (child z k) := by
        rintro ⟨k, _, hit⟩
        obtain ⟨t, edge, _⟩ := sound k hit
        have eq := C.predecessorState?_eq_of_edge t s edge
        simp [hs] at eq
      rw [scan_default A _ _ reject, KuhnNestedColoring.predecessorListSpec,
        liftKuhnRecursiveStateListMap_failed _ _ hs]
      simp [z]
  | some t =>
      have edge := C.predecessorState?_sound s t hs
      rw [KuhnNestedColoring.predecessorListSpec_of_edge _ _ _ edge]
      apply scan_select A _ z (fun w => w = kuhnRecursiveStateToList t) (complete t edge)
      intro k _ hit
      obtain ⟨r, hr, h⟩ := sound k hit
      exact h.trans (congrArg kuhnRecursiveStateToList (KuhnNestedEdge.predecessor_unique C s r t hr edge))

theorem agrees {d q : ℕ} (A : Attempt) (label : W → W) (hf : label ∈ FP)
    (source : W) (top : SpernerColoring d q)
    (reads : ∀ p : Pt d q, (label (pair source (block (List.ofFn p.1)))).length = (top.color p).val)
    (v : W) (width : v.length = kuhnNestedWordBits d q) :
    let P := pointers A label hf
    let frame := KuhnMeshFrame.pack source d q
    P.predecessor frame v = (kuhnNestedColoringFromTop top).predecessorListSpec v ∧
      P.successor frame v = (kuhnNestedColoringFromTop top).successorListSpec v := by
  dsimp only
  cases parsed : kuhnRecursiveStateFromList? d q v with
  | none =>
      let z := pair (KuhnMeshFrame.pack source d q) v
      have failed (k : ℕ) : ¬ successful A (child z k) := by
        exact fun success => by
          have invalid := (KuhnPointerSlots.unpack A source v width k).1.mp success
          simp [parsed] at invalid
      have fIn : ¬ ∃ k < count z, incomingHit A label (child z k) := by
        rintro ⟨k, _, hit⟩
        exact failed k hit.1
      have fOut : ¬ ∃ k < count z, outgoingHit A label (child z k) := by
        rintro ⟨k, _, hit⟩
        exact failed k hit.1
      refine ⟨?_, ?_⟩
      · change scan A (incomingHit A label) z = liftKuhnRecursiveStateListMap _ v
        rw [scan_default A _ _ fIn, rejected _ v width parsed]
        simp [z]
      · change scan A (outgoingHit A label) z = liftKuhnRecursiveStateListMap _ v
        rw [scan_default A _ _ fOut, rejected _ v width parsed]
        simp [z]
  | some s =>
      rw [← SpernerKuhnNestedWordListLayout.list_of_accepted v s parsed]
      exact ⟨incoming_on_state A source top label reads s, outgoing_on_state A source top label reads s⟩


end FairDivision.FE.MixedManna.KuhnPointerAgreement
