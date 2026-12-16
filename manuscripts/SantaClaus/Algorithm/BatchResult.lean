import SantaClaus.Algorithm.BatchBig
import SantaClaus.Algorithm.BatchSmall

/-! Classify the recipients of a rounded fractional assignment and recover
the two disjoint allocations. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Augment

variable {s : ExchangeInput} (a : ExchangeBatch s) {B : Alloc s.I} {t : ℕ}

def retainRows {I : Inst} (H : Finset (Fin I.n)) (A : Alloc I) : Alloc I :=
  fun g => if ∃ i ∈ H, A g = some i then A g else none

theorem retained {I : Inst} {H : Finset (Fin I.n)} {A : Alloc I} {g : Fin I.m} {i : Fin I.n} :
    retainRows H A g = some i ↔ i ∈ H ∧ A g = some i := by
  constructor
  · intro h
    unfold retainRows at h
    split at h
    · next hp =>
      obtain ⟨j,hj,he⟩ := hp
      obtain rfl := Option.some.inj (he.symm.trans h)
      exact ⟨hj,h⟩
    · contradiction
  · rintro ⟨hi,hg⟩
    exact (ite_eq_left (show ∃ j ∈ H, A g = some j from ⟨i,hi,hg⟩)).trans hg

theorem retained_owners {I : Inst} (H : Finset (Fin I.n)) (A : Alloc I) :
    Owners (retainRows H A) = H ∩ Owners A := by
  ext i
  simp only [Finset.mem_inter,Augment.mem,retained,exists_and_left]

theorem retained_util {I : Inst} {H : Finset (Fin I.n)} (A : Alloc I) (i : Fin I.n) (hi : i ∈ H) :
    util I (retainRows H A) i = util I A i := by
  simp only [util,retained,hi,true_and]

theorem batch_cap_pos (s : ExchangeInput) : 0 < 1 / loss s := by
  exact one_div_pos.mpr (by linarith [loss_lower s])

def ExchangeBatch.slots (h : Round s B t) (ho : 1 ≤ opt s.I) : SlotInput where
  I := s.I
  x := a.fraction B t
  feasible := a.fraction_valid h
  T := 1 / loss s
  nonneg := (batch_cap_pos s).le
  positive := by
    by_contra! h
    rw [(Capped.empty_goods s.I (Nat.eq_zero_of_le_zero h)).1] at ho
    norm_num at ho

def ExchangeBatch.smallSet (B : Alloc s.I) := a.X ∪ Owners B

def Pick (h : Round s B t) (ho : 1 ≤ opt s.I) (A : Alloc s.I) : Prop :=
  ∃ p : Mix s.I, MixedOutcomes (a.slots h ho) p ∧ (∃ z, (z,A) ∈ p) ∧
    ∀ u ∈ p, optionalCount s.I (s.R \ a.X) u.2 ≤ optionalCount s.I (s.R \ a.X) A

variable {a : ExchangeBatch s} {A : Alloc s.I} {h : Round s B t} {ho : 1 ≤ opt s.I}

theorem Pick.small (p : Pick a h ho A) (i : Agent s) (hi : i ∈ a.smallSet B) :
    roundFloor s.I.n s.h (t+1) ≤ util s.I A i := by
  obtain ⟨q,hq,⟨z,hz⟩,_⟩ := p
  have hh := hq.small i (a.small_good h hi) (z,A) hz
  refine le_trans ?_ hh
  rcases Finset.mem_union.mp hi with hx|hb
  · exact a.new_row h i hx
  · exact a.old_row h i hb

theorem Pick.big_slots (p : Pick a h ho A) (i : Agent s) (hi : i ∉ a.smallSet B) :
    slotCount s.I A i ≤ 1 ∧ (i ∈ Owners s.M → slotCount s.I A i = 1) := by
  obtain ⟨q,hq,⟨z,hz⟩,_⟩ := p
  have hn : i ∉ a.X := fun hx => hi (Finset.mem_union.mpr (Or.inl hx))
  have he : (∑ g, a.fraction B t i g) =
      (if i ∈ a.P.map Prod.fst then 1/2 else 0) + if i ∈ Owners s.M then 1 else 0 := by
    simp only [a.for_big hi]
    exact a.raw_row t i hn
  have hn' (ho' : i ∈ Owners s.M) : i ∉ a.P.map Prod.fst := by
    obtain ⟨g,hg⟩ := (Augment.mem _ _).mp ho'
    exact fun hs => s.unmatched _ (a.main_start hs) g hg
  have h₁ : (∑ g, a.fraction B t i g) ≤ 1 := by
    rw [he]
    by_cases hm : i ∈ Owners s.M
    · simp [hm,hn' hm]
    · split <;> norm_num [hm]
  have hh := hq.big i (fun g hg => a.raw_big t i hn g
    (lt_of_lt_of_eq hg (a.for_big hi t g))) h₁ (z,A) hz
  refine ⟨hh.1, fun hm => hh.2 ?_⟩
  change (∑ g, a.fraction B t i g) = 1
  rw [he,ite_eq_left hm,ite_eq_right (hn' hm),zero_add]

theorem Pick.big (p : Pick a h ho A) (i : Agent s) (g : Good s)
    (hg : retainRows (a.smallSet B)ᶜ A g = some i) :
    1 / loss s ≤ s.I.v i g := by
  obtain ⟨hi,ha⟩ := retained.mp hg
  obtain ⟨q,hq,⟨z,hz⟩,_⟩ := p
  have hn := Finset.mem_compl.mp hi
  apply a.raw_big t i (fun hx => hn (Finset.mem_union.mpr (Or.inl hx))) g
  rw [←a.for_big hn]
  exact hq.support hz i g ha

theorem Pick.single (p : Pick a h ho A) (i : Agent s) (g k : Good s)
    (hg : retainRows (a.smallSet B)ᶜ A g = some i)
    (hk : retainRows (a.smallSet B)ᶜ A k = some i) : g = k := by
  obtain ⟨hi,ha⟩ := retained.mp hg
  have hc := (p.big_slots i (Finset.mem_compl.mp hi)).1
  have hp : 0 < slotCount s.I A i :=
    Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have hu := slotCount_one.mp (show slotCount s.I A i = 1 by omega)
  exact hu.unique ha (retained.mp hk).2

theorem Pick.low (p : Pick a h ho A) (i : Agent s) (g : Good s)
    (hg : retainRows (a.smallSet B) A g = some i) :
    s.I.v i g < 1 / loss s := by
  obtain ⟨hi,ha⟩ := retained.mp hg
  obtain ⟨q,hq,⟨z,hz⟩,_⟩ := p
  exact a.small_good h hi g (hq.support hz i g ha)

end SantaClaus
