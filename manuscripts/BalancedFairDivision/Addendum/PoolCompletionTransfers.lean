import BalancedFairDivision.Addendum.Definitions
import BalancedFairDivision.Addendum.PoolCompletionArithmetic
import FairDivision.Finite.ProjectedAllocation

set_option autoImplicit false

namespace FairDivision.BF.Addendum.PoolCompletionTransfers

variable {n m : ℕ}

private theorem moved_bundles (A : Allocation n m) {Recipient : Type}
    (recipient donor : Recipient ↪ Fin n)
    (separate : ∀ receiver sender, recipient receiver ≠ donor sender)
    (removed : Recipient → Fin m) (owned : ∀ receiver, A (removed receiver) = donor receiver) :
    ∃ B : Allocation n m,
      (∀ receiver, B (removed receiver) = recipient receiver) ∧
      (∀ item, item ∉ Set.range removed → B item = A item) ∧
      (∀ receiver, bundle B (recipient receiver) =
        insert (removed receiver) (bundle A (recipient receiver))) ∧
      (∀ receiver, bundle B (donor receiver) =
        (bundle A (donor receiver)).erase (removed receiver)) ∧
      (∀ agent, agent ∉ Set.range recipient → agent ∉ Set.range donor →
        bundle B agent = bundle A agent) := by
  classical
  have unique : Function.Injective removed := by
    intro first second heq
    apply donor.injective
    rw [← owned first, ← owned second, heq]
  let B : Allocation n m := fun item =>
    if hit : ∃ receiver, removed receiver = item then recipient (Classical.choose hit)
    else A item
  have moved (receiver : Recipient) : B (removed receiver) = recipient receiver := by
    have hit : ∃ other, removed other = removed receiver := ⟨receiver, rfl⟩
    exact (dite_eq_left hit).trans (congrArg recipient (unique (Classical.choose_spec hit)))
  have stays (item : Fin m) (outside : item ∉ Set.range removed) : B item = A item := by
    exact dite_eq_right outside
  refine ⟨B, moved, stays, ?_, ?_, ?_⟩
  · intro receiver
    ext item
    simp only [Finset.mem_insert, bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hit : item ∈ Set.range removed
    · obtain ⟨other, rfl⟩ := hit
      rw [moved, owned, eq_comm (a := donor other)]
      simp [recipient.injective.eq_iff, unique.eq_iff, separate]
    · simp [stays item hit, show item ≠ removed receiver from fun heq => hit ⟨receiver, heq.symm⟩]
  · intro receiver
    ext item
    simp only [Finset.mem_erase, bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hit : item ∈ Set.range removed
    · obtain ⟨other, rfl⟩ := hit
      rw [moved, owned]
      simp [separate, donor.injective.eq_iff, unique.eq_iff]
    · simp [stays item hit, show item ≠ removed receiver from fun heq => hit ⟨receiver, heq.symm⟩]
  · intro agent notRecipient notDonor
    ext item
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hit : item ∈ Set.range removed
    · obtain ⟨receiver, rfl⟩ := hit
      rw [moved, owned]
      exact iff_of_false (fun heq => notRecipient ⟨receiver, heq⟩)
        (fun heq => notDonor ⟨receiver, heq⟩)
    · rw [stays item hit]

/-- Inserting one item adds at most one interval. -/
theorem insert_intervals {bound : ℕ} {items : Finset (Fin m)}
    (item : Fin m) (intervals : HasAtMostIntervals bound items) :
    HasAtMostIntervals (bound + 1) (insert item items) := by
  obtain ⟨parts, count, representation⟩ := intervals
  have singleton : itemInterval m item.val (item.val + 1) = {item} := by
    ext probe
    simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro bounds
      exact Fin.ext (by omega)
    · rintro rfl
      omega
  refine ⟨insert (item.val, item.val + 1) parts,
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right count 1), ?_⟩
  rw [Finset.biUnion_insert, singleton, Finset.singleton_union, ← representation]

private theorem erase_intervals {bound : ℕ} {items : Finset (Fin m)}
    (item : Fin m) (intervals : HasAtMostIntervals bound items) :
    HasAtMostIntervals (bound + 1) (items.erase item) := by
  classical
  obtain ⟨parts, count, representation⟩ := intervals
  by_cases present : item ∈ items
  · let covers (part : ℕ × ℕ) := item ∈ itemInterval m part.1 part.2
    let cut (part : ℕ × ℕ) := if covers part then (part.1, item.val) else part
    have bounds (probe : Fin m) (part : ℕ × ℕ) :
        probe ∈ itemInterval m part.1 part.2 ↔ part.1 ≤ probe.val ∧ probe.val < part.2 := by
      simp [itemInterval]
    have someCover : (parts.filter covers).Nonempty := by
      rw [representation, Finset.mem_biUnion] at present
      obtain ⟨part, inParts, covered⟩ := present
      exact ⟨part, Finset.mem_filter.mpr ⟨inParts, covered⟩⟩
    obtain ⟨last, lastMem, furthest⟩ := Finset.exists_max_image _ Prod.snd someCover
    obtain ⟨lastPart, lastCover⟩ := Finset.mem_filter.mp lastMem
    let tail : ℕ × ℕ := (item.val + 1, last.2)
    refine ⟨insert tail (parts.image cut),
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans count) 1), ?_⟩
    ext probe
    simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_insert]
    constructor
    · rintro ⟨different, original⟩
      rw [representation, Finset.mem_biUnion] at original
      obtain ⟨part, inParts, original⟩ := original
      by_cases covered : covers part
      · by_cases before : probe.val < item.val
        · refine ⟨cut part, Or.inr (Finset.mem_image_of_mem cut inParts), ?_⟩
          rw [bounds, show cut part = (part.1, item.val) from ite_eq_left covered]
          exact ⟨((bounds _ _).mp original).1, before⟩
        · refine ⟨tail, Or.inl rfl, (bounds _ _).mpr ⟨?_, ?_⟩⟩
          · have unequal : probe.val ≠ item.val := fun same => different (Fin.ext same)
            change item.val + 1 ≤ probe.val
            omega
          · exact lt_of_lt_of_le ((bounds _ _).mp original).2
              (furthest part (Finset.mem_filter.mpr ⟨inParts, covered⟩))
      · refine ⟨cut part, Or.inr (Finset.mem_image_of_mem cut inParts), ?_⟩
        simpa only [cut, ite_eq_right covered] using original
    · rintro ⟨part, isTail | inImage, member⟩
      · subst part
        have after : item.val + 1 ≤ probe.val := ((bounds _ tail).mp member).1
        refine ⟨fun same => by subst probe; omega, ?_⟩
        rw [representation, Finset.mem_biUnion]
        exact ⟨last, lastPart, (bounds _ _).mpr
          ⟨(le_trans ((bounds item last).mp lastCover).1 (by omega)),
            ((bounds _ tail).mp member).2⟩⟩
      · obtain ⟨original, inParts, rfl⟩ := Finset.mem_image.mp inImage
        by_cases covered : covers original
        · have cutBounds := (bounds probe (cut original)).mp member
          rw [show cut original = (original.1, item.val) from ite_eq_left covered] at cutBounds
          have before : probe.val < item.val := cutBounds.2
          refine ⟨fun same => by subst probe; omega, ?_⟩
          rw [representation, Finset.mem_biUnion]
          exact ⟨original, inParts, (bounds _ _).mpr
            ⟨cutBounds.1, before.trans ((bounds item original).mp covered).2⟩⟩
        · have originalMem : probe ∈ itemInterval m original.1 original.2 := by
            simpa only [cut, ite_eq_right covered] using member
          refine ⟨?_, ?_⟩
          · intro same
            apply covered
            change item ∈ itemInterval m original.1 original.2
            rwa [← same]
          · rw [representation, Finset.mem_biUnion]
            exact ⟨original, inParts, originalMem⟩
  · exact ⟨parts, count.trans (Nat.le_succ _),
      (Finset.erase_eq_of_notMem present).trans representation⟩

def CompatibleDeletion {Recipient : Type} (recipient donor : Recipient → Fin n)
    (removed : Recipient → Fin m) (agent : Fin n) (deletion : Finset (Fin m)) : Prop :=
  (∀ receiver, recipient receiver = agent → deletion = ∅) ∧
  (∀ receiver, donor receiver = agent → deletion = {removed receiver})

theorem exists_transfer_preserving_evidence (A : Allocation n m) {Recipient : Type}
    (recipient donor : Recipient ↪ Fin n)
    (separate : ∀ receiver sender, recipient receiver ≠ donor sender)
    (removed : Recipient → Fin m) (owned : ∀ receiver, A (removed receiver) = donor receiver)
    (intervals : IsIntervalConnected 2 A) :
    ∃ B : Allocation n m,
      (∀ receiver, B (removed receiver) = recipient receiver) ∧
      (∀ item, item ∉ Set.range removed → B item = A item) ∧
      (∀ receiver, bundle B (recipient receiver) =
        insert (removed receiver) (bundle A (recipient receiver))) ∧
      (∀ receiver, bundle B (donor receiver) =
        (bundle A (donor receiver)).erase (removed receiver)) ∧
      (∀ agent, agent ∉ Set.range recipient → agent ∉ Set.range donor →
        bundle B agent = bundle A agent) ∧
      IsIntervalConnected 3 B ∧
      ∀ agent deletion, CanDelete 1 deletion (bundle A agent) →
        CompatibleDeletion recipient donor removed agent deletion →
        ∃ newDeletion, CanDelete 1 newDeletion (bundle B agent) ∧
          bundle B agent \ newDeletion = bundle A agent \ deletion := by
  classical
  obtain ⟨B, moved, stays, received, donated, unchanged⟩ :=
    moved_bundles A recipient donor separate removed owned
  refine ⟨B, moved, stays, received, donated, unchanged, ?_, ?_⟩
  · intro agent
    by_cases receiving : agent ∈ Set.range recipient
    · obtain ⟨receiver, rfl⟩ := receiving
      rw [received]
      exact insert_intervals _ (intervals _)
    · by_cases donating : agent ∈ Set.range donor
      · obtain ⟨receiver, rfl⟩ := donating
        rw [donated]
        exact erase_intervals _ (intervals _)
      · rw [unchanged agent receiving donating]
        obtain ⟨parts, count, representation⟩ := intervals agent
        exact ⟨parts, count.trans (by decide), representation⟩
  · intro agent deletion valid compatible
    by_cases receiving : agent ∈ Set.range recipient
    · obtain ⟨receiver, rfl⟩ := receiving
      have absent : removed receiver ∉ bundle A (recipient receiver) := by
        simpa [bundle, owned] using (separate receiver receiver).symm
      refine ⟨{removed receiver}, ?_, ?_⟩
      · simp [CanDelete, received]
      · rw [received, compatible.1 receiver rfl, Finset.sdiff_empty,
          Finset.sdiff_singleton_eq_erase, Finset.erase_insert absent]
    · by_cases donating : agent ∈ Set.range donor
      · obtain ⟨receiver, rfl⟩ := donating
        refine ⟨∅, by simp [CanDelete], ?_⟩
        rw [donated, compatible.2 receiver rfl, Finset.sdiff_empty, Finset.sdiff_singleton_eq_erase]
      · rw [unchanged agent receiving donating]
        exact ⟨deletion, valid, rfl⟩

/-- Sizes `q-1` and `q` give balance when `m = n*q-d` and `d < n`. -/
theorem balanced_of_completed_sizes (B : Allocation n m) {q d : ℕ}
    (hq : 2 ≤ q) (hd : d < n) (stock : m = n * q - d)
    (sizes : ∀ agent, (bundle B agent).card = q - 1 ∨ (bundle B agent).card = q) :
    IsBalanced B := by
  have hn : 0 < n := by omega
  by_cases zero : d = 0
  · have floor : m / n = q := by
      rw [stock, zero, Nat.sub_zero, Nat.mul_div_cancel_left q hn]
    intro agent
    left
    rw [floor]
    by_contra notFull
    have short := (sizes agent).resolve_right notFull
    have upper (other : Fin n) : (bundle B other).card ≤ q := by
      rcases sizes other with lower | full <;> omega
    have strict : (∑ other : Fin n, (bundle B other).card) < (∑ _other : Fin n, q) :=
      Finset.sum_lt_sum (fun other _ => upper other)
        ⟨agent, Finset.mem_univ _, by omega⟩
    simp only [sum_bundle_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at strict
    have total : m = n * q := by simpa only [zero, Nat.sub_zero] using stock
    exact (Nat.lt_irrefl (n * q)) (total ▸ strict)
  · have remPos : 0 < n - d := Nat.sub_pos_of_lt hd
    have remSmall : n - d < n := Nat.sub_lt hn (Nat.pos_of_ne_zero zero)
    have quota : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    have mulQuota : n * q = n * (q - 1) + n := by
      calc
        n * q = n * (q - 1 + 1) := by rw [quota]
        _ = n * (q - 1) + n := by simp [Nat.mul_add]
    have decomp : m = n * (q - 1) + (n - d) := by omega
    have floor : m / n = q - 1 := by
      rw [decomp, Nat.mul_add_div hn (q - 1) (n - d)]
      simp [Nat.div_eq_of_lt remSmall]
    have remainder : m % n = n - d := by
      rw [decomp, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt remSmall
    have ceiling : upperSize n m = q := by
      simp [upperSize, floor, remainder, Nat.ne_of_gt remPos, quota]
    intro agent
    rw [floor, ceiling]
    exact sizes agent

abbrev PoolRecipient (A : Allocation n m) (q : ℕ) :=
  {agent : Fin n // (bundle A agent).card = q - 2}

abbrev PoolDonor (A : Allocation n m) (q : ℕ) :=
  {agent : Fin n // (bundle A agent).card = q}

theorem exists_balanced_transfer (A : Allocation n m) {q d : ℕ}
    (hq : 2 ≤ q) (hd : d < n) (stock : m = n * q - d)
    (sizes : ∀ agent, (bundle A agent).card = q - 2 ∨
      (bundle A agent).card = q - 1 ∨ (bundle A agent).card = q)
    (intervals : IsIntervalConnected 2 A)
    (allowed : Finset (Fin m) → Prop) (v : Fin n → Finset (Fin m) → ℝ)
    (certificates : ∀ matching : PoolRecipient A q ↪ PoolDonor A q,
      ∃ removed : PoolRecipient A q → Fin m,
        (∀ receiver, A (removed receiver) = (matching receiver).val) ∧
        ∀ agent other, ∃ ownDel otherDel,
          CanDelete 1 ownDel (bundle A agent) ∧ CanDelete 1 otherDel (bundle A other) ∧
          CompatibleDeletion Subtype.val (fun receiver => (matching receiver).val)
            removed agent ownDel ∧
          CompatibleDeletion Subtype.val (fun receiver => (matching receiver).val)
            removed other otherDel ∧
          allowed (bundle A agent \ ownDel) ∧ allowed (bundle A other \ otherDel) ∧
          v agent (bundle A other \ otherDel) ≤ v agent (bundle A agent \ ownDel)) :
    ∃ (matching : PoolRecipient A q ↪ PoolDonor A q) (removed : PoolRecipient A q → Fin m)
      (B : Allocation n m),
      IsBalanced B ∧ IsIntervalConnected 3 B ∧ IsEFkkWithWitnesses 1 allowed v B ∧
      Function.Injective removed ∧
      (∀ receiver, A (removed receiver) = (matching receiver).val ∧
        B (removed receiver) = receiver.val) ∧
      (∀ item, item ∉ Set.range removed → B item = A item) := by
  classical
  have sumStock : (∑ agent : Fin n, (bundle A agent).card) = Fintype.card (Fin n) * q - d := by
    simpa only [sum_bundle_card, Fintype.card_fin] using stock
  obtain ⟨matching, completed, balancedSizes, _, increase, decrease, sameSize⟩ :=
    PoolCompletionArithmetic.exists_balanced_completion hq (by simpa using hd) sizes sumStock
  obtain ⟨removed, owned, witnesses⟩ := certificates matching
  let recipient : PoolRecipient A q ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let donor : PoolRecipient A q ↪ Fin n := matching.trans ⟨Subtype.val, Subtype.val_injective⟩
  have separate (receiver sender : PoolRecipient A q) : recipient receiver ≠ donor sender := by
    intro same
    have hRecipient := receiver.property
    have hDonor := (matching sender).property
    change receiver.val = (matching sender).val at same
    rw [same, hDonor] at hRecipient
    omega
  obtain ⟨B, moved, stays, received, donated, unchanged, three, preserve⟩ :=
    exists_transfer_preserving_evidence A recipient donor separate removed owned intervals
  have counts (agent : Fin n) : (bundle B agent).card = completed agent := by
    by_cases receiving : agent ∈ Set.range recipient
    · obtain ⟨receiver, rfl⟩ := receiving
      have absent : removed receiver ∉ bundle A (recipient receiver) := by
        intro member
        have originalOwner : A (removed receiver) = recipient receiver := by
          simpa only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] using member
        exact separate receiver receiver (originalOwner.symm.trans (owned receiver))
      rw [received, Finset.card_insert_of_notMem absent]
      exact (increase receiver).symm
    · by_cases donating : agent ∈ Set.range donor
      · obtain ⟨receiver, rfl⟩ := donating
        have present : removed receiver ∈ bundle A (donor receiver) := by
          simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
          exact owned receiver
        rw [donated, Finset.card_erase_of_mem present]
        have decreased := decrease receiver
        change completed (donor receiver) + 1 = (bundle A (donor receiver)).card at decreased
        omega
      · rw [unchanged agent receiving donating]
        exact (sameSize agent (fun equality => receiving ⟨⟨agent, equality⟩, rfl⟩) donating).symm
  refine ⟨matching, removed, B, balanced_of_completed_sizes B hq hd stock ?_, three, ?_,
    ?_, fun receiver => ⟨owned receiver, moved receiver⟩, stays⟩
  · intro agent
    rw [counts]
    exact balancedSizes agent
  · intro agent other
    obtain ⟨ownDel, otherDel, ownValid, otherValid, ownCompatible, otherCompatible,
      ownAllowed, otherAllowed, comparison⟩ := witnesses agent other
    obtain ⟨newOwn, newOwnValid, ownResidual⟩ := preserve agent ownDel ownValid ownCompatible
    obtain ⟨newOther, newOtherValid, otherResidual⟩ :=
      preserve other otherDel otherValid otherCompatible
    exact ⟨newOwn, newOther, newOwnValid, newOtherValid,
      ownResidual.symm ▸ ownAllowed, otherResidual.symm ▸ otherAllowed,
      by simpa only [ownResidual, otherResidual] using comparison⟩
  · intro first second same
    apply donor.injective
    exact (owned first).symm.trans ((congrArg A same).trans (owned second))


end FairDivision.BF.Addendum.PoolCompletionTransfers
