import SantaClaus.Algorithm.BatchCapacity
import SantaClaus.Algorithm.BatchRows

/-! Outside the new small recipients, each previous big owner still has
one full slot and each initial start contributes half a slot. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Augment

variable {s : ExchangeInput} (a : ExchangeBatch s) {B : Alloc s.I} {t : ℕ}

theorem ExchangeBatch.main_start {i : Agent s} (hi : i ∈ a.P.map Prod.fst) :
    i ∈ s.R := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  exact a.initial.2.2.2 p hp

theorem ExchangeBatch.shift_row (t : ℕ) (i : Agent s) (h : i ∉ a.X) :
    (∑ g, a.shift t i g) =
      (if i ∈ a.P.map Prod.fst then 1/2 else 0) + ownerLoad s i (a.shift t) := by
  have he : ownerLoad s i (a.shift t) =
      (1/2) * ownerLoad s i a.main + exchangeScale s t * ownerLoad s i a.extra := by
    unfold ownerLoad shift
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    split <;> ring
  rw [he]
  unfold shift
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,a.main_row _ h,a.extra_row _ h]
  split <;> ring

theorem ExchangeBatch.raw_row (t : ℕ) (i : Agent s) (h : i ∉ a.X) :
    (∑ g, a.raw t i g) =
      (if i ∈ a.P.map Prod.fst then 1/2 else 0) + if i ∈ Owners s.M then 1 else 0 := by
  have hm : (∑ g, if s.M g = some i then (1 : ℚ) else 0) = if i ∈ Owners s.M then 1 else 0 := by
    by_cases ho : i ∈ Owners s.M
    · obtain ⟨g,hg⟩ := (Augment.mem s.M i).mp ho
      rw [ite_eq_left ho,Finset.sum_eq_single_of_mem g (Finset.mem_univ _),ite_eq_left hg]
      exact fun k _ hk => ite_eq_right fun hh => hk (s.single i k g hh hg)
    · have hn : ∀ g, s.M g ≠ some i := fun g h' => ho ((Augment.mem _ _).mpr ⟨g,h'⟩)
      simp [hn,ho]
  unfold raw
  rw [Finset.sum_add_distrib,a.shift_row t _ h,add_assoc,←hm]
  congr 1
  rw [ownerLoad,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold used
  split <;> ring

theorem ExchangeBatch.raw_big (t : ℕ) (i : Agent s) (h : i ∉ a.X)
    (g : Good s) (hp : 0 < a.raw t i g) :
    1 / loss s ≤ s.I.v i g := by
  by_contra! hn
  have hu : s.M g ≠ some i := fun hg => hn.not_ge (s.big i g hg)
  have hz : a.main i g = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,he⟩ := a.ends p hp
    exact le_antisymm (not_lt.mp fun h' => hn.not_ge (bigTrail.big (e := some j) he h'))
      (trailShares_nonneg _ _ _ _)
  have hz' : a.extra i g = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hs := (a.valid _ hp).2
    obtain ⟨e,hr,_⟩ := smallTrail.routed hs
    have hne : p.2.1 ≠ i := fun he => h (he ▸ hs.1)
    have hv := le_antisymm
      (not_lt.mp fun h' => hn.not_ge (hr.big (g := g) hne h')) (trailShares_nonneg _ _ _ _)
    rw [hv,mul_zero]
  simp [raw,shift,hz,hz',hu] at hp

theorem ExchangeBatch.old_notin (h : Round s B t) {i : Agent s} (hi : i ∈ Owners B) :
    i ∉ a.X := by
  intro hx
  rcases a.members i hx with hr|ho
  · exact h.clear hi (Finset.mem_union.mpr (Or.inr hr))
  · exact h.clear hi (Finset.mem_union.mpr (Or.inl ((Augment.mem _ _).mpr ho)))

theorem ExchangeBatch.old_zero (h : Round s B t) {i : Agent s} (hi : i ∈ Owners B)
    (g : Good s) : a.raw t i g = 0 := by
  have h₁ : i ∉ a.P.map Prod.fst :=
    fun hx => h.clear hi (Finset.mem_union.mpr (Or.inr (a.main_start hx)))
  have h₂ : i ∉ Owners s.M := fun hm => Finset.disjoint_left.mp h.separate hm hi
  have hz := a.raw_row t i (a.old_notin h hi)
  rw [ite_eq_right h₁,ite_eq_right h₂,add_zero] at hz
  have hl := Finset.single_le_sum (f := a.raw t i)
    (fun k _ => a.raw_nonneg t i k) (Finset.mem_univ g)
  exact le_antisymm (hl.trans hz.le) (a.raw_nonneg t i g)

theorem ExchangeBatch.small_good (h : Round s B t) {i : Agent s} (hi : i ∈ a.X ∪ Owners B)
    (g : Good s) (hp : 0 < a.fraction B t i g) : s.I.v i g < 1 / loss s := by
  by_cases hb : B g = some i
  · exact h.small _ _ hb
  by_contra! hn
  rw [fraction,ite_eq_right hb,add_zero] at hp
  rcases Finset.mem_union.mp hi with hx|ho
  · rw [ite_eq_left ⟨hx,hn⟩] at hp
    exact lt_irrefl _ hp
  · rw [a.old_zero h ho] at hp
    split at hp <;> exact lt_irrefl _ hp

theorem ExchangeBatch.for_big {i : Agent s} (hi : i ∉ a.X ∪ Owners B)
    (t : ℕ) (g : Good s) : a.fraction B t i g = a.raw t i g := by
  have hx : i ∉ a.X := fun h => hi (Finset.mem_union.mpr (Or.inl h))
  have hb : B g ≠ some i := fun h =>
    hi (Finset.mem_union.mpr (Or.inr ((Augment.mem _ _).mpr ⟨g,h⟩)))
  simp [fraction,hx,hb]

end SantaClaus
