import SantaClaus.Gap.Charges

/-! Equality constraints between consecutive groups using each variable. All variable
occurrences inside a group refer to the same local assignment. -/
noncomputable section
namespace SantaClaus
open scoped Classical

structure LocalChecks (V : Type) (t : ℕ) where
  support : Fin t → Finset V
  accept : Fin t → (V → Bool) → Prop
  locality : ∀ i a b, (∀ x ∈ support i, a x = b x) → (accept i a ↔ accept i b)

variable {V : Type} {t : ℕ} (F : LocalChecks V t)

def LocalChecks.sat : Prop := ∃ a, ∀ i, F.accept i a

def LocalChecks.expand (i : Fin t) (a : F.support i → Bool) (x : V) : Bool :=
  if h : x ∈ F.support i then a ⟨x,h⟩ else false

abbrev LocalChecks.Choice (i : Fin t) :=
  {a : F.support i → Bool // F.accept i (F.expand i a)}

/-- The occurrence groups for each variable form a path in index order. -/
def LocalChecks.adjacent (x : V) (i j : Fin t) : Prop :=
  i ≠ j ∧ ∀ k, x ∈ F.support k → ¬(i < k ∧ k < j ∨ j < k ∧ k < i)

abbrev LocalChecks.Port (i : Fin t) :=
  {p : F.support i × Fin t // p.1.val ∈ F.support p.2 ∧ F.adjacent p.1.val i p.2}

def LocalChecks.reversePort (i : Fin t) (p : F.Port i) : F.Port p.val.2 :=
  ⟨(⟨p.val.1.val, p.property.1⟩, i), p.val.1.property, p.property.2.1.symm,
    fun k hk h => p.property.2.2 k hk h.symm⟩

def LocalChecks.consistent (a : ∀ i, F.Choice i) : Prop :=
  ∀ i (p : F.Port i), (a i).val p.val.1 =
    (a p.val.2).val (F.reversePort i p).val.1

-- uses:
theorem LocalChecks.choice_bound (i : Fin t) :
    Fintype.card (F.Choice i) ≤ 2 ^ (F.support i).card := by
  apply le_trans (Fintype.card_subtype_le _)
  simp

-- uses:
theorem LocalChecks.port_bound (i : Fin t) :
    Fintype.card (F.Port i) ≤ 2 * (F.support i).card := by
  let f : F.Port i → (F.support i × Bool) := fun p =>
    (p.val.1, decide (i < p.val.2))
  have hf : Function.Injective f := by
    rintro ⟨⟨x,j⟩, hj, hj'⟩ ⟨⟨y,k⟩, hk, hk'⟩ h
    simp only [f, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hside⟩ := h
    change x.val ∈ F.support j at hj
    change x.val ∈ F.support k at hk
    change F.adjacent x.val i j at hj'
    change F.adjacent x.val i k at hk'
    have hx := hj'.2 k hk
    have hy := hk'.2 j hj
    have hjne := hj'.1
    have hkne := hk'.1
    have he : j = k := by omega
    subst k
    rfl
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective f hf

-- uses:
theorem LocalChecks.agree (a : ∀ i, F.Choice i) (ha : F.consistent a)
    (x : V) (i j : Fin t) (hi : x ∈ F.support i) (hj : x ∈ F.support j) :
    (a i).val ⟨x,hi⟩ = (a j).val ⟨x,hj⟩ := by
  have fwd (d : ℕ) (i j : Fin t) (hi : x ∈ F.support i) (hj : x ∈ F.support j)
      (hle : i ≤ j) (hd : j.val - i.val = d) :
      (a i).val ⟨x,hi⟩ = (a j).val ⟨x,hj⟩ := by
    induction d using Nat.strong_induction_on generalizing i j with
    | h d ih =>
      by_cases he : i = j
      · subst j
        rfl
      by_cases hm : ∃ k, x ∈ F.support k ∧ i < k ∧ k < j
      · obtain ⟨k, hk, hik, hkj⟩ := hm
        exact (ih (k.val - i.val) (by omega) i k hi hk hik.le rfl).trans
          (ih (j.val - k.val) (by omega) k j hk hj hkj.le rfl)
      have hlink : F.adjacent x i j := by
        refine ⟨he, fun k hk h => ?_⟩
        rcases h with h | h
        · exact hm ⟨k, hk, h⟩
        · omega
      exact ha i ⟨(⟨x,hi⟩, j), hj, hlink⟩
  rcases le_total i j with h | h
  · exact fwd _ i j hi hj h rfl
  · exact (fwd _ j i hj hi h rfl).symm

-- uses:
theorem LocalChecks.of_sat (h : F.sat) : ∃ a, F.consistent a := by
  obtain ⟨a, ha⟩ := h
  have hh (i : Fin t) : F.accept i (F.expand i (fun x => a x.val)) :=
    (F.locality i a _ (fun x hx => by simp [expand, hx])).mp (ha i)
  exact ⟨fun i => ⟨fun x => a x.val, hh i⟩, fun _ _ => rfl⟩

-- uses: LocalChecks.agree LocalChecks.of_sat
theorem LocalChecks.sat_iff : F.sat ↔ ∃ a, F.consistent a := by
  refine ⟨F.of_sat, ?_⟩
  rintro ⟨a, ha⟩
  let b : V → Bool := fun x =>
    if h : ∃ i, x ∈ F.support i then (a h.choose).val ⟨x,h.choose_spec⟩ else false
  refine ⟨b, fun i => (F.locality i b (F.expand i (a i).val) ?_).mpr (a i).property⟩
  intro x hx
  have h : ∃ j, x ∈ F.support j := ⟨i,hx⟩
  simp only [b, h, expand, hx, ↓reduceDIte]
  exact F.agree a ha x h.choose i h.choose_spec hx

variable (choices : ∀ i, F.Choice i ≃ Fin (Fintype.card (F.Choice i)))
    (ports : ∀ i, F.Port i ≃ Fin (Fintype.card (F.Port i)))

def LocalChecks.gap (H : ℕ) : GapSource where
  K := t
  H := H
  d := 3
  width i := Fintype.card (F.Port i)
  count i := Fintype.card (F.Choice i)
  entry i j z := ((choices i).symm j).val ((ports i).symm z).val.1
  mate z :=
    let p := (ports z.1).symm z.2
    ⟨p.val.2, ports p.val.2 (F.reversePort z.1 p)⟩

-- uses:
theorem LocalChecks.reversePort_reverse (i : Fin t) (p : F.Port i) :
    F.reversePort p.val.2 (F.reversePort i p) = p := by
  rfl

-- uses:
theorem LocalChecks.gap_mate (H : ℕ) (j : Fin t) (w : F.Port j) :
    (F.gap choices ports H).mate ⟨j, ports j w⟩ =
      ⟨w.val.2, ports w.val.2 (F.reversePort j w)⟩ := by
  let f : F.Port j → (Σ i, Fin (Fintype.card (F.Port i))) :=
    fun p => ⟨p.val.2, ports p.val.2 (F.reversePort j p)⟩
  exact congrArg f ((ports j).symm_apply_apply w)

-- uses: LocalChecks.gap_mate LocalChecks.reversePort_reverse LocalChecks.port_bound LocalChecks.choice_bound
theorem LocalChecks.valid {H : ℕ} (ht : 1 ≤ t) (hH : 1 ≤ H)
    (hsize : ∀ i, 2 * (F.support i).card ≤ H)
    (hchoice : ∀ i, Nonempty (F.Choice i)) :
    GapValid (F.gap choices ports H) := by
  refine ⟨ht, hH, ?_, Or.inl ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro i
    have hi := hsize i
    refine ⟨Fintype.card_pos_iff.mpr (hchoice i), ?_⟩
    exact (F.choice_bound i).trans (Nat.pow_le_pow_right (by decide) (show (F.support i).card ≤ H by omega))
  · exact fun i => (F.port_bound i).trans (hsize i)
  · rintro ⟨i,z⟩
    change Fin (Fintype.card (F.Port i)) at z
    obtain ⟨p, rfl⟩ := (ports i).surjective z
    have hm := F.gap_mate choices ports H
    exact (congrArg (F.gap choices ports H).mate (hm i p)).trans (hm _ _)
  · rintro ⟨i,z⟩
    exact ((ports i).symm z).property.2.1.symm

-- uses: LocalChecks.gap_mate LocalChecks.sat_iff
theorem LocalChecks.gapYes_iff (H : ℕ) :
    gapYes (F.gap choices ports H) ↔ F.sat := by
  have hm := F.gap_mate choices ports H
  have he (j : Fin t) (a : F.Choice j) (w : F.Port j) :
      (F.gap choices ports H).entry j (choices j a) (ports j w) = a.val w.val.1 := by
    change ((choices j).symm (choices j a)).val ((ports j).symm (ports j w)).val.1 = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [F.sat_iff]
  constructor
  · rintro ⟨b, hb⟩
    simp only [show (F.gap choices ports H).d = 3 from rfl, ↓reduceIte] at hb
    refine ⟨fun i => (choices i).symm (b i), ?_⟩
    intro i p
    have h := hb ⟨i,ports i p⟩
    rw [hm] at h
    have hentry (j : Fin t) (w : F.Port j) :
        (F.gap choices ports H).entry j (b j) (ports j w) =
          ((choices j).symm (b j)).val w.val.1 := by
      change ((choices j).symm (b j)).val ((ports j).symm (ports j w)).val.1 = _
      rw [Equiv.symm_apply_apply]
    exact (hentry i p).symm.trans (h.trans (hentry _ _))
  · rintro ⟨a, ha⟩
    refine ⟨fun i => choices i (a i), ?_⟩
    simp only [show (F.gap choices ports H).d = 3 from rfl, ↓reduceIte]
    rintro ⟨i,z⟩
    change Fin (Fintype.card (F.Port i)) at z
    obtain ⟨p, rfl⟩ := (ports i).surjective z
    erw [hm i p]
    exact (he i (a i) p).trans ((ha i p).trans
      (he p.val.2 (a p.val.2) (F.reversePort i p)).symm)

end SantaClaus
