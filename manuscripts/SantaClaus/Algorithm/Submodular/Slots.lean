import SantaClaus.Algorithm.Submodular.ExchangeSpec
import SantaClaus.Algorithm.OptionalWords
import SantaClaus.Algorithm.BatchProgress
import SantaClaus.Algorithm.BatchReader
import SantaClaus.Algorithm.RetainRows
import SantaClaus.Algorithm.ExchangeFields

/-! Exchange rounding with new supporting rows for every retained and incoming small bundle. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def roundFloor (s : SMExchangeInput) (t : ℕ) : ℚ :=
  sigma / (4 * (s.kappa : ℚ) * t) - (t : ℚ) * s.delta

theorem kappa_pos (s : SMExchangeInput) : (0 : ℚ) < s.kappa := by
  exact_mod_cast congestion_pos s.projection.I.n s.projection.h

theorem loss_pos_exchange (s : SMExchangeInput) :
    (0 : ℚ) < lossSC s.projection.I.n s.projection.h := by
  have hp : 1 ≤ 4 * roundsLog s.projection.I.n := by
    obtain ⟨hpos, hle⟩ := s.projection.depth
    omega
  have hl := loss_reserve s.projection.I.n s.projection.h 1 hp
  have hκ := congestion_pos s.projection.I.n s.projection.h
  exact_mod_cast (show 0 < lossSC s.projection.I.n s.projection.h from
    lt_of_lt_of_le (by positivity) hl)

theorem delta_pos (s : SMExchangeInput) : 0 < s.delta :=
  one_div_pos.mpr (loss_pos_exchange s)

-- uses: loss_reserve
theorem roundFloor_gt_bound (s : SMExchangeInput) (t : ℕ)
    (ht : 0 < t) (hmax : t ≤ 4 * roundsLog s.projection.I.n) :
    s.delta < roundFloor s t := by
  have hκ := kappa_pos s
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hG : (2 ^ 16 : ℚ) * (s.kappa : ℚ) * (t : ℚ) ^ 2 ≤
      lossSC s.projection.I.n s.projection.h := by
    exact_mod_cast loss_reserve s.projection.I.n s.projection.h t hmax
  have hG' := loss_pos_exchange s
  have hl : (t : ℚ) + 1 ≤ 2 * t := by linarith
  have hm := mul_le_mul_of_nonneg_right hl (show (0 : ℚ) ≤ 2048 * s.kappa * t by positivity)
  unfold roundFloor SMExchangeInput.delta sigma
  field_simp
  nlinarith only [hG, hm, show (0 : ℚ) < (s.kappa : ℚ) * (t : ℚ) ^ 2 by positivity]

def smallPathScale (s : SMExchangeInput) (t : ℕ) : ℚ :=
  1 / (2 * (s.kappa : ℚ) * (t + 1))

def retentionScale (t : ℕ) : ℚ := (t : ℚ) / (t + 1)

theorem smallPathScale_pos (s : SMExchangeInput) (t : ℕ) : 0 < smallPathScale s t := by
  have := kappa_pos s
  unfold smallPathScale
  positivity

theorem roundFloor_for_new (s : SMExchangeInput) (t : ℕ) :
    roundFloor s (t + 1) ≤ smallPathScale s t * (sigma / 2) - s.delta := by
  have hκ := kappa_pos s
  have hd := (delta_pos s).le
  have ht : (1 : ℚ) ≤ (t : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) t]
  have he : sigma / (4 * (s.kappa : ℚ) * (↑(t + 1 : ℕ) : ℚ)) =
      smallPathScale s t * (sigma / 2) := by
    unfold smallPathScale sigma
    rw [Nat.cast_succ]
    field_simp
    ring
  unfold roundFloor
  rw [he]
  apply sub_le_sub_left
  rw [Nat.cast_succ]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hd

theorem roundFloor_for_retention (s : SMExchangeInput) {t : ℕ} (ht : 0 < t) {v : ℚ}
    (hv : roundFloor s t ≤ v) :
    roundFloor s (t + 1) ≤ retentionScale t * v - s.delta := by
  have hκ := kappa_pos s
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hd := (delta_pos s).le
  have hs : 0 ≤ retentionScale t := by unfold retentionScale; positivity
  have hs' : retentionScale t ≤ 1 := by
    unfold retentionScale
    apply (div_le_one (by positivity)).mpr
    linarith
  refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left hv hs) _)
  have he : retentionScale t * (sigma / (4 * (s.kappa : ℚ) * t)) =
      sigma / (4 * (s.kappa : ℚ) * (↑(t + 1 : ℕ) : ℚ)) := by
    unfold retentionScale
    rw [Nat.cast_succ]
    field_simp
  unfold roundFloor
  rw [mul_sub, he]
  have hle : retentionScale t * ((t : ℚ) * s.delta) ≤ (t : ℚ) * s.delta :=
    mul_le_of_le_one_left (mul_nonneg ht'.le hd) hs'
  rw [Nat.cast_succ]
  linarith

theorem roundFloor_for_augmentation (s : SMExchangeInput) {t : ℕ} (ht : 0 < t) {v : ℚ}
    (hv : roundFloor s t ≤ v) :
    roundFloor s (t + 1) ≤ v - s.delta := by
  have hk := kappa_pos s
  have ht' : 0 < (t : ℚ) := by exact_mod_cast ht
  have hσ : 0 ≤ sigma := by norm_num [sigma]
  refine le_trans ?_ (sub_le_sub_right hv _)
  have hFraction : sigma / (4 * (s.kappa : ℚ) * (↑(t + 1 : ℕ) : ℚ)) ≤
      sigma / (4 * (s.kappa : ℚ) * t) := by
    rw [Nat.cast_succ]
    exact div_le_div_of_nonneg_left hσ (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  unfold roundFloor
  rw [Nat.cast_succ] at *
  linarith

def goodsOf {s : SMExchangeInput} (a : Alloc s.projection.I) (i : Agent s) : Finset (Good s) :=
  Finset.univ.filter (fun g => a g = some i)

structure RoundInput (s : SMExchangeInput) (old : Alloc s.projection.I) (t : ℕ) : Prop where
  outside : ∀ i g, old g = some i → s.projection.M g = none
  small : ∀ i g, old g = some i → g ∈ s.small i
  disjoint : Disjoint (Augment.Owners s.projection.M) (Augment.Owners old)
  uncovered : s.projection.R = (Augment.Owners s.projection.M ∪ Augment.Owners old)ᶜ
  value : ∀ i ∈ Augment.Owners old, 0 < t ∧ roundFloor s t ≤ s.valuation i (goodsOf old i)

structure RoundOutput (s : SMExchangeInput) (t : ℕ) where
  big : Alloc s.projection.I
  small : Alloc s.projection.I
  single : ∀ i g g', big g = some i → big g' = some i → g = g'
  bigVal : ∀ i g, big g = some i → s.delta ≤ s.projection.I.v i g
  outside : ∀ i g, small g = some i → big g = none
  smallVal : ∀ i g, small g = some i → g ∈ s.small i
  disjoint : Disjoint (Augment.Owners big) (Augment.Owners small)
  value : ∀ i ∈ Augment.Owners small, roundFloor s t ≤ s.valuation i (goodsOf small i)

def RoundOutput.uncovered {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s t) :
    Finset (Agent s) :=
  (Augment.Owners a.big ∪ Augment.Owners a.small)ᶜ

def RoundOutput.word {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s t) : Word :=
  pack [out s.projection.I a.big, out s.projection.I a.small, setBitsSC a.uncovered]

private theorem moves_eq_map {s : ExchangeInput} (Y : List (TrailSC s)) (i : Fin s.I.n)
    (g : Fin s.I.m) :
    Augment.moves s Y i g = (Y.map fun p => trailShares s p.1 p.2 i g).sum := by
  induction Y with
  | nil => rfl
  | cons p ps ih => simp [Augment.moves, ih]

private theorem moves_nonneg {s : ExchangeInput} (Y : List (TrailSC s)) (i : Fin s.I.n)
    (g : Fin s.I.m) : 0 ≤ Augment.moves s Y i g := by
  rw [moves_eq_map]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact trailShares_nonneg _ _ _ _

def shiftedShares {s : SMExchangeInput} (e : SMExchange s) (t : ℕ)
    (i : Agent s) (g : Good s) : ℚ :=
  (1 / 2 : ℚ) * Augment.moves s.projection e.initial i g +
    smallPathScale s t * Augment.moves s.projection e.paths i g

def usedShares {s : SMExchangeInput} (e : SMExchange s) (t : ℕ) (g : Good s) : ℚ :=
  ∑ i : Agent s, shiftedShares e t i g

def retainedShares {s : SMExchangeInput} (e : SMExchange s) (t : ℕ)
    (i : Agent s) (g : Good s) : ℚ :=
  shiftedShares e t i g +
    if s.projection.M g = some i then 1 - usedShares e t g else 0

def roundShares {s : SMExchangeInput} (e : SMExchange s) (old : Alloc s.projection.I) (t : ℕ)
    (i : Agent s) (g : Good s) : ℚ :=
  (if i ∈ e.active ∧ g ∉ s.small i then 0 else retainedShares e t i g) +
    if old g = some i then retentionScale t else 0

theorem shiftedShares_nonneg {s : SMExchangeInput} (e : SMExchange s) (t : ℕ)
    (i : Agent s) (g : Good s) : 0 ≤ shiftedShares e t i g :=
  add_nonneg (mul_nonneg (by norm_num) (moves_nonneg _ _ _))
    (mul_nonneg (smallPathScale_pos _ _).le (moves_nonneg _ _ _))

private theorem smallColumns {s : SMExchangeInput} (e : SMExchange s) (g : Good s) :
    (∑ i : Agent s, Augment.moves s.projection e.paths i g) = (trailLoad e.paths g : ℚ) := by
  simp_rw [moves_eq_map]
  rw [← SlotInput.sum_over_list]
  calc
    _ = (e.paths.map fun p => if g ∈ p.2 then (1 : ℚ) else 0).sum := by
      exact congrArg List.sum (List.map_congr_left fun p hp =>
        trailShares_column _ (e.paths_legal p hp).2.1 g)
    _ = _ := by
      generalize e.paths = paths
      induction paths with
      | nil => simp [trailLoad]
      | cons p ps ih =>
        by_cases hg : g ∈ p.2 <;> simp [hg, trailLoad] at ih ⊢ <;> linarith

-- uses: Augment.columns smallPathScale_pos
theorem usedShares_bound {s : SMExchangeInput} (e : SMExchange s) (t : ℕ) (g : Good s) :
    usedShares e t g ≤ 1 ∧
      (s.projection.M g = none → usedShares e t g + retentionScale t ≤ 1) := by
  have hκ := kappa_pos s
  have hsmall : smallPathScale s t *
      (∑ i : Agent s, Augment.moves s.projection e.paths i g) ≤ (1 / 2 : ℚ) / (t + 1) := by
    rw [smallColumns]
    have hload : (trailLoad e.paths g : ℚ) ≤ s.kappa := by exact_mod_cast e.good_capacity g
    refine (mul_le_mul_of_nonneg_left hload (smallPathScale_pos s t).le).trans ?_
    apply le_of_eq
    unfold smallPathScale
    field_simp
  have ht : (1 / 2 : ℚ) / (t + 1) ≤ 1 / 2 := div_le_self (by norm_num) (by simp)
  unfold usedShares shiftedShares
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Augment.columns e.initial_legal.2.2.1]
  constructor
  · split <;> linarith only [hsmall, ht]
  · intro hg
    have hmiss : g ∉ e.initial.flatMap Prod.snd := by
      intro he
      obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.mp he
      obtain ⟨i, _, hi⟩ := e.terminal p hp
      exact (bigTrail.routed (e := some i) hi).matched hgp hg
    rw [ite_eq_right hmiss, mul_zero, zero_add]
    refine (add_le_add_left hsmall _).trans ?_
    unfold retentionScale
    rw [← add_div, div_le_iff₀ (by positivity)]
    linarith

-- uses: shiftedShares_nonneg usedShares_bound
theorem retainedShares_nonneg {s : SMExchangeInput} (e : SMExchange s) (t : ℕ)
    (i : Agent s) (g : Good s) : 0 ≤ retainedShares e t i g := by
  apply add_nonneg (shiftedShares_nonneg e t i g)
  split
  · exact sub_nonneg.mpr (usedShares_bound e t g).1
  · exact le_rfl

-- uses: retainedShares_nonneg usedShares_bound
theorem roundShares_fractional {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (e : SMExchange s) (h : RoundInput s old t) : fractionalSC s.projection.I (roundShares e old t) := by
  constructor
  · intro i g
    unfold roundShares
    exact add_nonneg (by split; exact le_rfl; exact retainedShares_nonneg e t i g)
      (by split; unfold retentionScale; positivity; exact le_rfl)
  · intro g
    have hm (i : Agent s) (_ : i ∈ Finset.univ) : roundShares e old t i g ≤
        retainedShares e t i g + (if old g = some i then retentionScale t else 0) := by
      unfold roundShares
      apply add_le_add_left
      split
      · exact retainedShares_nonneg e t i g
      · exact le_rfl
    refine (Finset.sum_le_sum hm).trans ?_
    simp only [retainedShares, Finset.sum_add_distrib]
    cases hg : s.projection.M g with
    | none =>
      cases hb : old g with
      | none => simpa [hg, hb, usedShares] using (usedShares_bound e t g).1
      | some i => simpa [hg, hb, usedShares] using (usedShares_bound e t g).2 hg
    | some i =>
      have hb : old g = none := by
        cases he : old g with
        | none => rfl
        | some j => exact (Option.some_ne_none i (hg.symm.trans (h.outside j g he))).elim
      simp [hb, usedShares]

private theorem firstStart_in_uncovered {s : SMExchangeInput} (e : SMExchange s)
    {i : Agent s} (hi : i ∈ e.initial.map Prod.fst) : i ∈ s.projection.R := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
  exact e.initial_legal.2.2.2 p hp

private theorem previousOutside {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (h : RoundInput s old t) {i : Agent s} (hi : i ∈ Augment.Owners old) :
    i ∉ Augment.Owners s.projection.M ∪ s.projection.R := by
  rintro hm
  rcases Finset.mem_union.mp hm with hm | hr
  · exact (Finset.disjoint_left.mp h.disjoint hm hi).elim
  · rw [h.uncovered, Finset.mem_compl] at hr
    exact hr (Finset.mem_union.mpr (Or.inr hi))

private theorem initialMoves_row {s : SMExchangeInput} (e : SMExchange s) (i : Agent s)
    (hi : i ∉ e.active) :
    (∑ g, Augment.moves s.projection e.initial i g) =
      (if i ∈ e.initial.map Prod.fst then 1 else 0) +
        SantaClaus.ownerLoad s.projection i (Augment.moves s.projection e.initial) := by
  have hm := sum_trail_row e.initial (fun _ => 1) (fun p => trailShares s.projection p.1 p.2) i
    (fun p => if p.1 = i then 1 else 0) (fun p hp => by
      obtain ⟨j, hj, he⟩ := e.terminal p hp
      have hnd : p.2.Nodup := (List.nodup_flatMap.mp e.initial_legal.2.2.1).1 p hp
      exact trail_row (bigTrail.routed (e := some j) he) hnd
        (fun heq => hi ((Option.some.inj heq) ▸ e.endpoints_subset hj)))
  have hhit (l : List (Agent s)) (hd : l.Nodup) :
      (l.map fun k => if k = i then (1 : ℚ) else 0).sum = if i ∈ l then 1 else 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.mp hd
      rw [List.map_cons, List.sum_cons, ih hl]
      by_cases he : j = i
      · subst j
        simp [hj]
      · simp [he, Ne.symm he]
  have hh := hhit _ e.initial_legal.2.1
  rw [List.map_map] at hh
  simp only [Function.comp_def] at hh
  have hEq : Augment.moves s.projection e.initial =
      fun k g => (e.initial.map fun p => trailShares s.projection p.1 p.2 k g).sum :=
    funext fun k => funext fun g => moves_eq_map _ k g
  simpa only [hEq, one_mul, hh] using hm

private theorem smallMoves_row {s : SMExchangeInput} (e : SMExchange s) (i : Agent s)
    (hi : i ∉ e.active) :
    (∑ g, Augment.moves s.projection e.paths i g) =
      SantaClaus.ownerLoad s.projection i (Augment.moves s.projection e.paths) := by
  have hm := sum_trail_row e.paths (fun _ => 1) (fun p => trailShares s.projection p.1 p.2) i
    (fun _ => 0) (fun p hp => by
      have hs := e.paths_legal p hp
      obtain ⟨k, hk, he⟩ := smallTrail.routed hs
      have hh := trail_row (j := i) hk hs.2.1 (fun heq => hi (he i heq))
      rw [ite_eq_right (fun heq : p.1 = i => hi (heq ▸ hs.1))] at hh
      exact hh)
  have hEq : Augment.moves s.projection e.paths =
      fun k g => (e.paths.map fun p => trailShares s.projection p.1 p.2 k g).sum :=
    funext fun k => funext fun g => moves_eq_map _ k g
  simpa [hEq] using hm

private theorem shiftedShares_row {s : SMExchangeInput} (e : SMExchange s) (t : ℕ)
    (i : Agent s) (hi : i ∉ e.active) :
    (∑ g, shiftedShares e t i g) = (if i ∈ e.initial.map Prod.fst then 1 / 2 else 0) +
      SantaClaus.ownerLoad s.projection i (shiftedShares e t) := by
  have he : SantaClaus.ownerLoad s.projection i (shiftedShares e t) =
      (1 / 2) * SantaClaus.ownerLoad s.projection i (Augment.moves s.projection e.initial) +
        smallPathScale s t * SantaClaus.ownerLoad s.projection i (Augment.moves s.projection e.paths) := by
    unfold SantaClaus.ownerLoad shiftedShares
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    split <;> ring
  rw [he]
  unfold shiftedShares
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    initialMoves_row e i hi, smallMoves_row e i hi]
  split <;> ring

-- uses: sum_trail_row
theorem retainedShares_row {s : SMExchangeInput} (e : SMExchange s) (t : ℕ)
    (i : Agent s) (hi : i ∉ e.active) :
    (∑ g, retainedShares e t i g) =
      (if i ∈ e.initial.map Prod.fst then 1 / 2 else 0) +
        if i ∈ Augment.Owners s.projection.M then 1 else 0 := by
  have hm : (∑ g, if s.projection.M g = some i then (1 : ℚ) else 0) =
      if i ∈ Augment.Owners s.projection.M then 1 else 0 := by
    by_cases ho : i ∈ Augment.Owners s.projection.M
    · obtain ⟨g, hg⟩ := (Augment.mem _ _).mp ho
      rw [ite_eq_left ho, Finset.sum_eq_single_of_mem g (Finset.mem_univ _), ite_eq_left hg]
      exact fun k _ hk => ite_eq_right (fun hh => hk (s.projection.single i k g hh hg))
    · have hn (g : Good s) : s.projection.M g ≠ some i :=
        fun hg => ho ((Augment.mem _ _).mpr ⟨g, hg⟩)
      simp [hn, ho]
  unfold retainedShares
  rw [Finset.sum_add_distrib, shiftedShares_row e t i hi, add_assoc, ← hm]
  congr 1
  rw [SantaClaus.ownerLoad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold usedShares
  split <;> ring

-- uses: smallTrail.routed routed.big
theorem retainedShares_big {s : SMExchangeInput} (e : SMExchange s) (t : ℕ)
    (i : Agent s) (hi : i ∉ e.active) (g : Good s) (hg : 0 < retainedShares e t i g) :
    s.delta ≤ s.projection.I.v i g := by
  by_contra! hn
  have hm : s.projection.M g ≠ some i := fun hm => hn.not_ge (s.projection.big i g hm)
  have hz : Augment.moves s.projection e.initial i g = 0 := by
    rw [moves_eq_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := e.terminal p hp
    exact le_antisymm (not_lt.mp (fun hp' => hn.not_ge (bigTrail.big (e := some j) hj hp')))
      (trailShares_nonneg _ _ _ _)
  have hs : Augment.moves s.projection e.paths i g = 0 := by
    rw [moves_eq_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hps := e.paths_legal p hp
    obtain ⟨j, hr, _⟩ := smallTrail.routed hps
    have hne : p.1 ≠ i := fun he => hi (he ▸ hps.1)
    exact le_antisymm (not_lt.mp (fun hp' => hn.not_ge (hr.big (g := g) hne hp')))
      (trailShares_nonneg _ _ _ _)
  simp [retainedShares, shiftedShares, hm, hz, hs] at hg

def roundRecipients {s : SMExchangeInput} (e : SMExchange s) (old : Alloc s.projection.I) :
    Finset (Agent s) := e.active ∪ Augment.Owners old

def roundAnchor {s : SMExchangeInput} (e : SMExchange s) (old : Alloc s.projection.I)
    (i : Agent s) : Finset (Good s) :=
  if i ∈ e.active then trailFirstGoods e.paths i else goodsOf old i

def roundSupportOrder {s : SMExchangeInput} (e : SMExchange s) (old : Alloc s.projection.I)
    (i : Agent s) : List (Good s) :=
  (List.finRange s.projection.I.m).filter (fun g => g ∈ roundAnchor e old i)

theorem roundSupportOrder_nodup {s : SMExchangeInput} (e : SMExchange s)
    (old : Alloc s.projection.I) (i : Agent s) : (roundSupportOrder e old i).Nodup :=
  (List.nodup_finRange _).filter _

theorem roundSupportOrder_toFinset {s : SMExchangeInput} (e : SMExchange s)
    (old : Alloc s.projection.I) (i : Agent s) :
    (roundSupportOrder e old i).toFinset = roundAnchor e old i := by
  ext g
  simp [roundSupportOrder]

def roundValue {s : SMExchangeInput} (e : SMExchange s) (old : Alloc s.projection.I)
    (i : Agent s) (g : Good s) : ℚ :=
  if i ∈ roundRecipients e old then (s.valuation i).supportWeights (roundSupportOrder e old i) g
  else s.projection.I.v i g

theorem roundValue_nonneg {s : SMExchangeInput} (e : SMExchange s) (old : Alloc s.projection.I)
    (i : Agent s) (g : Good s) : 0 ≤ roundValue e old i g := by
  unfold roundValue
  split
  · exact (s.valuation i).supportWeights_nonneg _ _
  · exact s.projection.I.nonneg _ _

abbrev roundInstance {s : SMExchangeInput} (e : SMExchange s) (old : Alloc s.projection.I) : Inst where
  n := s.projection.I.n
  m := s.projection.I.m
  hn := s.projection.I.hn
  v := roundValue e old
  nonneg := roundValue_nonneg e old

private theorem exchangeGoods_pos {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (e : SMExchange s) (h : RoundInput s old t) : 0 < s.projection.I.m := by
  by_contra! hno
  have hn (g : Good s) : False := by
    have hg := g.isLt
    omega
  have ho (A : Alloc s.projection.I) : Augment.Owners A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨g, _⟩ := (Augment.mem _ _).mp hi
    exact hn g
  have hr : s.projection.R = Finset.univ := by rw [h.uncovered, ho, ho]; simp
  have he : e.initial ≠ [] := by
    intro hz
    have hlen := e.initial_legal.1
    rw [hz, hr, List.length_nil, Finset.card_univ, Fintype.card_fin] at hlen
    have htwo := s.projection.hn
    omega
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil e.initial he
  obtain ⟨i, hi, _⟩ := e.terminal p hp
  have hpos := e.path_value i (e.endpoints_subset hi)
  have hz : trailFirstGoods e.paths i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun g _ => hn g
  rw [hz] at hpos
  have hempty : s.valuation i ∅ = 0 := (s.valuation i).empty
  rw [hempty] at hpos
  norm_num [sigma] at hpos

def roundSlots {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (e : SMExchange s) (h : RoundInput s old t) : SlotInput where
  I := roundInstance e old
  x := roundShares e old t
  feasible := roundShares_fractional e h
  T := s.delta
  nonneg := (delta_pos s).le
  positive := exchangeGoods_pos e h

def roundOptional {s : SMExchangeInput} (e : SMExchange s) : Finset (Agent s) :=
  s.projection.R \ e.active

private theorem optional_outside {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (e : SMExchange s) (h : RoundInput s old t) {i : Agent s} (hi : i ∈ roundOptional e) :
    i ∉ roundRecipients e old := by
  obtain ⟨hr, hact⟩ := Finset.mem_sdiff.mp hi
  rintro hm
  rcases Finset.mem_union.mp hm with hnew | hold
  · exact hact hnew
  · exact previousOutside h hold (Finset.mem_union.mpr (Or.inr hr))

private theorem roundShares_for_big {s : SMExchangeInput} (e : SMExchange s)
    (old : Alloc s.projection.I) (t : ℕ) {i : Agent s}
    (hi : i ∉ roundRecipients e old) (g : Good s) :
    roundShares e old t i g = retainedShares e t i g := by
  have hact : i ∉ e.active := fun h => hi (Finset.mem_union.mpr (Or.inl h))
  have hb : old g ≠ some i := fun h =>
    hi (Finset.mem_union.mpr (Or.inr ((Augment.mem _ _).mpr ⟨g, h⟩)))
  simp [roundShares, hact, hb]

private theorem previousRetained_zero {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (e : SMExchange s) (h : RoundInput s old t) {i : Agent s} (hi : i ∈ Augment.Owners old)
    (g : Good s) : retainedShares e t i g = 0 := by
  have hOut := previousOutside h hi
  have hAct : i ∉ e.active := fun hx => hOut (e.eligible hx)
  have hStart : i ∉ e.initial.map Prod.fst :=
    fun hs => hOut (Finset.mem_union.mpr (Or.inr (firstStart_in_uncovered e hs)))
  have hMatch : i ∉ Augment.Owners s.projection.M := fun hm => hOut (Finset.mem_union.mpr (Or.inl hm))
  have hrow := retainedShares_row e t i hAct
  rw [ite_eq_right hStart, ite_eq_right hMatch, add_zero] at hrow
  have hle := Finset.single_le_sum (f := retainedShares e t i)
    (fun k _ => retainedShares_nonneg e t i k) (Finset.mem_univ g)
  exact le_antisymm (hle.trans hrow.le) (retainedShares_nonneg e t i g)

-- uses: retainedShares_row
theorem roundShares_small {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (e : SMExchange s) (h : RoundInput s old t) {i : Agent s}
    (hi : i ∈ roundRecipients e old) (g : Good s) (hg : 0 < roundShares e old t i g) :
    g ∈ s.small i := by
  by_cases hb : old g = some i
  · exact h.small i g hb
  by_contra hn
  rw [roundShares, ite_eq_right hb, add_zero] at hg
  rcases Finset.mem_union.mp hi with ha | ho
  · rw [ite_eq_left ⟨ha, hn⟩] at hg
    exact lt_irrefl _ hg
  · rw [previousRetained_zero e h ho] at hg
    split at hg <;> exact lt_irrefl _ hg

private theorem roundShares_incoming {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (e : SMExchange s) (i : Agent s) (g : Good s) (hg : g ∈ trailFirstGoods e.paths i) :
    smallPathScale s t ≤ roundShares e old t i g := by
  have hs := trailFirstGoods_subset e.paths e.paths_legal i hg
  obtain ⟨p, hp, hf⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hg)
  obtain ⟨hm, hi⟩ := List.mem_filter.mp hp
  have hpi := of_decide_eq_true hi
  have hfirst : 1 ≤ trailShares s.projection p.1 p.2 i g := by
    cases hps : p.2 with
    | nil => simp [hps] at hf
    | cons k ks =>
      have hk : k = g := by simpa [hps] using hf
      rw [hpi, hk]
      exact trailShares_first _ _ _
  have hmono (Y : List (Trail s)) (hy : p ∈ Y) :
      trailShares s.projection p.1 p.2 i g ≤ Augment.moves s.projection Y i g := by
    induction Y with
    | nil => exact (List.not_mem_nil hy).elim
    | cons q qs ih =>
      rw [Augment.moves]
      rcases List.mem_cons.mp hy with rfl | ht
      · exact le_add_of_nonneg_right (moves_nonneg _ _ _)
      · exact (ih ht).trans (le_add_of_nonneg_left (trailShares_nonneg _ _ _ _))
  have hle := hfirst.trans (hmono e.paths hm)
  have hmove := mul_le_mul_of_nonneg_left hle (smallPathScale_pos s t).le
  rw [mul_one] at hmove
  have hmain : 0 ≤ (1 / 2 : ℚ) * Augment.moves s.projection e.initial i g :=
    mul_nonneg (by norm_num) (moves_nonneg _ _ _)
  have hused := (usedShares_bound e t g).1
  unfold roundShares retainedShares shiftedShares
  rw [ite_eq_right (fun h => h.2 hs)]
  split <;> split <;> linarith [show 0 ≤ retentionScale t by unfold retentionScale; positivity]

private theorem roundShares_previous {s : SMExchangeInput} {e : SMExchange s}
    {old : Alloc s.projection.I} {t : ℕ} (i : Agent s) (g : Good s)
    (hg : old g = some i) : retentionScale t ≤ roundShares e old t i g := by
  rw [roundShares, ite_eq_left hg]
  split
  · simp
  · linarith [retainedShares_nonneg e t i g]

private theorem roundAnchor_row {s : SMExchangeInput} {e : SMExchange s}
    {old : Alloc s.projection.I} {t : ℕ} (i : Agent s)
    (hi : i ∈ roundRecipients e old) (c : ℚ)
    (hc : ∀ g ∈ roundAnchor e old i, c ≤ roundShares e old t i g) :
    c * s.valuation i (roundAnchor e old i) ≤
      ∑ g, roundShares e old t i g * roundValue e old i g := by
  let W := (s.valuation i).supportWeights (roundSupportOrder e old i)
  have hv : roundValue e old i = W := by ext g; simp [roundValue, hi, W]
  have hsum := (s.valuation i).sum_supportWeights_eq _ (roundSupportOrder_nodup e old i)
  rw [roundSupportOrder_toFinset] at hsum
  rw [← hsum, Finset.mul_sum, hv]
  refine (Finset.sum_le_sum (fun g hg =>
    mul_le_mul_of_nonneg_right (hc g hg) ((s.valuation i).supportWeights_nonneg _ _))).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro g _ hg
  have hn : g ∉ roundSupportOrder e old i := by
    intro h
    exact hg (roundSupportOrder_toFinset e old i ▸ List.mem_toFinset.mpr h)
  simp [SMValuation.supportWeights, hn]

theorem roundFloor_row {s : SMExchangeInput} {e : SMExchange s}
    {old : Alloc s.projection.I} {t : ℕ} (h : RoundInput s old t)
    (i : Agent s) (hi : i ∈ roundRecipients e old) :
    roundFloor s (t + 1) ≤ (∑ g, roundShares e old t i g * roundValue e old i g) - s.delta := by
  by_cases he : i ∈ e.active
  · refine (roundFloor_for_new s t).trans (sub_le_sub_right ?_ _)
    refine (mul_le_mul_of_nonneg_left (e.path_value i he) (smallPathScale_pos s t).le).trans ?_
    have hPointwise (g : Good s) (hg : g ∈ roundAnchor e old i) :
        smallPathScale s t ≤ roundShares e old t i g :=
      roundShares_incoming e i g (by simpa only [roundAnchor, ite_eq_left he] using hg)
    simpa only [roundAnchor, ite_eq_left he] using roundAnchor_row i hi _ hPointwise
  · have ho := (Finset.mem_union.mp hi).resolve_left he
    obtain ⟨ht, hv⟩ := h.value i ho
    refine (roundFloor_for_retention s ht hv).trans (sub_le_sub_right ?_ _)
    have hPointwise (g : Good s) (hg : g ∈ roundAnchor e old i) :
        retentionScale t ≤ roundShares e old t i g := by
      have hg' : g ∈ goodsOf old i := by simpa only [roundAnchor, ite_eq_right he] using hg
      exact roundShares_previous i g (Finset.mem_filter.mp hg').2
    simpa only [roundAnchor, ite_eq_right he] using roundAnchor_row i hi _ hPointwise

private theorem rounded_big_slots {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    {e : SMExchange s} {h : RoundInput s old t} {p : Mix (roundInstance e old)}
    (hp : MixedOutcomes (roundSlots e h) p) (v : ℚ × Alloc (roundInstance e old))
    (hv : v ∈ p) (i : Agent s) (hi : i ∉ roundRecipients e old) :
    slotCount (roundInstance e old) v.2 i ≤ 1 ∧
      (i ∈ Augment.Owners s.projection.M → slotCount (roundInstance e old) v.2 i = 1) := by
  have hAct : i ∉ e.active := fun h => hi (Finset.mem_union.mpr (Or.inl h))
  have hRow : (∑ g, roundShares e old t i g) =
      (if i ∈ e.initial.map Prod.fst then 1 / 2 else 0) +
        if i ∈ Augment.Owners s.projection.M then 1 else 0 := by
    simp only [roundShares_for_big e old t hi, retainedShares_row e t i hAct]
  have hNoStart (hm : i ∈ Augment.Owners s.projection.M) : i ∉ e.initial.map Prod.fst := by
    obtain ⟨g, hg⟩ := (Augment.mem _ _).mp hm
    exact fun hs => s.projection.unmatched i (firstStart_in_uncovered e hs) g hg
  have hrowLe : (∑ g, roundShares e old t i g) ≤ 1 := by
    rw [hRow]
    by_cases hm : i ∈ Augment.Owners s.projection.M
    · simp [hm, hNoStart hm]
    · split <;> norm_num [hm]
  have hbig (g : Good s) (hg : 0 < roundShares e old t i g) :
      s.delta ≤ (roundInstance e old).v i g := by
    change s.delta ≤ roundValue e old i g
    rw [roundValue, ite_eq_right hi]
    exact retainedShares_big e t i hAct g ((roundShares_for_big e old t hi g) ▸ hg)
  have hb := hp.big i hbig hrowLe v hv
  refine ⟨hb.1, fun hm => hb.2 ?_⟩
  change (∑ g, roundShares e old t i g) = 1
  rw [hRow, ite_eq_right (hNoStart hm), ite_eq_left hm, zero_add]

private theorem rounded_small_value {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    {e : SMExchange s} {h : RoundInput s old t} {p : Mix (roundInstance e old)}
    (hp : MixedOutcomes (roundSlots e h) p) (v : ℚ × Alloc (roundInstance e old))
    (hv : v ∈ p) (i : Agent s) (hi : i ∈ roundRecipients e old) :
    roundFloor s (t + 1) ≤ s.valuation i (goodsOf v.2 i) := by
  let W := (s.valuation i).supportWeights (roundSupportOrder e old i)
  have hsmall (g : Good s) (hg : 0 < roundShares e old t i g) :
      (roundInstance e old).v i g < s.delta := by
    have hsg := (Finset.mem_filter.mp (roundShares_small e h hi g hg)).2.2
    change roundValue e old i g < s.delta
    rw [roundValue, ite_eq_left hi]
    have hb := (s.valuation i).supportWeights_le_singleton (roundSupportOrder e old i) g
    exact hb.trans_lt ((s.singleton i g) ▸ hsg)
  have hf := hp.small i hsmall v hv
  have hR := (roundFloor_row h i hi).trans hf
  have he : util (roundInstance e old) v.2 i = ∑ g ∈ goodsOf v.2 i, W g := by
    change (∑ g : Good s, if v.2 g = some i then roundValue e old i g else 0) =
      ∑ g ∈ (Finset.univ.filter fun g : Good s => v.2 g = some i), W g
    rw [Finset.sum_filter]
    simp only [roundValue, hi, ite_true, W]
  change roundFloor s (t + 1) ≤ util (roundInstance e old) v.2 i at hR
  rw [he] at hR
  exact hR.trans ((s.valuation i).sum_supportWeights_le _ (roundSupportOrder_nodup e old i) _)

private theorem rounded_optional {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    {e : SMExchange s} {h : RoundInput s old t} {p : Mix (roundInstance e old)}
    (hp : MixedOutcomes (roundSlots e h) p) (v : ℚ × Alloc (roundInstance e old))
    (hv : v ∈ p)
    (hBest : ∀ u ∈ p, optionalCount (roundInstance e old) (roundOptional e) u.2 ≤
      optionalCount (roundInstance e old) (roundOptional e) v.2) :
    s.nu - (e.active ∩ s.projection.R).card ≤
      2 * ((Augment.Owners (retainRows (roundRecipients e old)ᶜ v.2) ∩ s.projection.R) \ e.active).card := by
  let starts := (e.initial.map Prod.fst).toFinset
  let O := roundOptional e
  have hs : starts ⊆ s.projection.R := fun i hi => firstStart_in_uncovered e (List.mem_toFinset.mp hi)
  have hos : starts \ e.active ⊆ O := fun _ hi => by
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hs ha, hb⟩
  have hcount : starts.card = s.nu := by
    unfold starts SMExchangeInput.nu
    rw [List.toFinset_card_of_nodup e.initial_legal.2.1, List.length_map, e.initial_legal.1]
  have hCut := Finset.card_sdiff_add_card_inter starts e.active
  have hInt : (starts ∩ e.active).card ≤ (e.active ∩ s.projection.R).card := by
    rw [Finset.inter_comm starts]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨ha, hs hb⟩
  have hRows (i : Agent s) (hi : i ∈ starts \ e.active) : (1 / 2 : ℚ) ≤ ∑ g, roundShares e old t i g := by
    obtain ⟨hstart, hact⟩ := Finset.mem_sdiff.mp hi
    simp only [roundShares_for_big e old t (optional_outside e h (hos hi)), retainedShares_row e t i hact,
      ite_eq_left (List.mem_toFinset.mp hstart)]
    split <;> norm_num
  have hMean : (((starts \ e.active).card : ℕ) : ℚ) * (1 / 2) ≤
      ∑ i ∈ O, ∑ g, roundShares e old t i g := by
    have ha := Finset.sum_le_sum hRows
    rw [Finset.sum_const, nsmul_eq_mul] at ha
    exact ha.trans (Finset.sum_le_sum_of_subset_of_nonneg hos fun i _ _ =>
      Finset.sum_nonneg fun g _ => (roundShares_fractional e h).1 i g)
  have hCert : (((starts \ e.active).card : ℕ) : ℚ) * (1 / 2) ≤
      (optionalCount (roundInstance e old) O v.2 : ℚ) :=
    hMean.trans (hp.best O v hBest)
  have hTwice : (starts \ e.active).card ≤ 2 * optionalCount (roundInstance e old) O v.2 := by
    exact_mod_cast (show (((starts \ e.active).card : ℕ) : ℚ) ≤
        2 * (optionalCount (roundInstance e old) O v.2 : ℚ) by linarith)
  have hCard : optionalCount (roundInstance e old) O v.2 ≤ (O ∩ Augment.Owners v.2).card := by
    have he : optionalCount (roundInstance e old) O v.2 =
        ∑ i ∈ O, slotCount (roundInstance e old) v.2 i := by
      rw [optionalCount, ← Finset.sum_filter]
      simp
    have hc : (O ∩ Augment.Owners v.2).card =
        ∑ i ∈ O, if i ∈ Augment.Owners v.2 then (1 : ℕ) else 0 := by
      rw [Finset.sum_boole]
      congr 1
    rw [he, hc]
    apply Finset.sum_le_sum
    intro i hi
    by_cases ho : i ∈ Augment.Owners v.2
    · rw [ite_eq_left ho]
      exact (rounded_big_slots hp v hv i (optional_outside e h hi)).1
    · have hz (g : Good s) : v.2 g ≠ some i := fun hg =>
        ho ((Augment.mem _ _).mpr ⟨g, hg⟩)
      simp [slotCount, hz]
  have hEq : (O ∩ Augment.Owners v.2) =
      (Augment.Owners (retainRows (roundRecipients e old)ᶜ v.2) ∩ s.projection.R) \ e.active := by
    ext i
    rw [retained_owners]
    constructor
    · rintro hi
      obtain ⟨ho, hv⟩ := Finset.mem_inter.mp hi
      obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp ho
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr (optional_outside e h ho), hv⟩, hr⟩, hn⟩
    · intro hi
      simp only [Finset.mem_inter, Finset.mem_sdiff, O, roundOptional] at hi ⊢
      exact ⟨⟨hi.1.2, hi.2⟩, hi.1.1.2⟩
  rw [hEq] at hCard
  omega

-- uses: MixedOutcomes.support rounded_big_slots rounded_small_value
def supportedRound_output {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    {e : SMExchange s} {h : RoundInput s old t} {p : Mix (roundInstance e old)}
    (hp : MixedOutcomes (roundSlots e h) p) (v : ℚ × Alloc (roundInstance e old)) (hv : v ∈ p) :
    RoundOutput s (t + 1) where
  big := retainRows (roundRecipients e old)ᶜ v.2
  small := retainRows (roundRecipients e old) v.2
  single := by
    intro i g g' hg hg'
    obtain ⟨hi, hvg⟩ := retained.mp hg
    have hAtMost := (rounded_big_slots hp v hv i (Finset.mem_compl.mp hi)).1
    have hAtLeast : 0 < slotCount (roundInstance e old) v.2 i :=
      Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvg⟩⟩
    have hExactly := slotCount_one.mp (show slotCount (roundInstance e old) v.2 i = 1 by omega)
    exact hExactly.unique hvg (retained.mp hg').2
  bigVal := by
    intro i g hg
    obtain ⟨hi, hvg⟩ := retained.mp hg
    have hOut := Finset.mem_compl.mp hi
    have hAct : i ∉ e.active := fun h => hOut (Finset.mem_union.mpr (Or.inl h))
    have hPos := hp.support hv i g hvg
    change 0 < roundShares e old t i g at hPos
    rw [roundShares_for_big e old t hOut] at hPos
    exact retainedShares_big e t i hAct g hPos
  outside := by
    intro i g hg
    obtain ⟨hi, hvg⟩ := retained.mp hg
    cases hBig : retainRows (roundRecipients e old)ᶜ v.2 g with
    | none => rfl
    | some j =>
      obtain ⟨hj, hvj⟩ := retained.mp hBig
      exact ((Finset.mem_compl.mp hj) ((Option.some.inj (hvg.symm.trans hvj)) ▸ hi)).elim
  smallVal := by
    intro i g hg
    obtain ⟨hi, hvg⟩ := retained.mp hg
    exact roundShares_small e h hi g (hp.support hv i g hvg)
  disjoint := by
    simp only [retained_owners]
    exact Finset.disjoint_left.mpr fun i hb hs =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hb).1) (Finset.mem_inter.mp hs).1
  value := by
    intro i hi
    rw [retained_owners, Finset.mem_inter] at hi
    have he : goodsOf (retainRows (roundRecipients e old) v.2) i = goodsOf v.2 i := by
      ext g
      simp [goodsOf, retained, hi.1]
    rw [he]
    exact rounded_small_value hp v hv i hi.1

-- uses: supportedRound_output
theorem supportedRound_coverage {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    {e : SMExchange s} {h : RoundInput s old t} {p : Mix (roundInstance e old)}
    (hp : MixedOutcomes (roundSlots e h) p) (v : ℚ × Alloc (roundInstance e old)) (hv : v ∈ p)
    (hBest : ∀ u ∈ p, optionalCount (roundInstance e old) (roundOptional e) u.2 ≤
      optionalCount (roundInstance e old) (roundOptional e) v.2)
    (ht : t + 1 ≤ 4 * roundsLog s.projection.I.n) :
    let a := supportedRound_output hp v hv
    Augment.Owners old ∪ e.active ⊆ Augment.Owners a.small ∧
    Augment.Owners s.projection.M \ e.active ⊆ Augment.Owners a.big ∧
    s.nu - (e.active ∩ s.projection.R).card ≤
      2 * ((Augment.Owners a.big ∩ s.projection.R) \ e.active).card := by
  dsimp only
  constructor
  · intro i hi
    have hRecipient : i ∈ roundRecipients e old := by simpa [roundRecipients, Finset.union_comm] using hi
    rw [supportedRound_output, retained_owners]
    apply Finset.mem_inter.mpr
    refine ⟨hRecipient, ?_⟩
    by_contra hn
    have he : goodsOf v.2 i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g hg
      exact hn ((Augment.mem _ _).mpr ⟨g, (Finset.mem_filter.mp hg).2⟩)
    have hPos := (delta_pos s).trans ((roundFloor_gt_bound s _ (Nat.succ_pos t) ht).trans_le
      (rounded_small_value hp v hv i hRecipient))
    rw [he] at hPos
    exact (lt_irrefl _) ((s.valuation i).empty ▸ hPos)
  · constructor
    · intro i hi
      obtain ⟨hm, hAct⟩ := Finset.mem_sdiff.mp hi
      have hRecipient : i ∉ roundRecipients e old := by
        intro hr
        rcases Finset.mem_union.mp hr with ha | ho
        · exact hAct ha
        · exact Finset.disjoint_left.mp h.disjoint hm ho
      have hSlot := (rounded_big_slots hp v hv i hRecipient).2 hm
      rw [supportedRound_output, retained_owners]
      exact Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hRecipient,
        (Augment.mem _ _).mpr (slotCount_one.mp hSlot).exists⟩
    · exact rounded_optional hp v hv hBest

namespace RoundReader

open ExchangeTree ExchangeTree.Writer

variable {α β : Type} {enc : α → Word} {s : α → SMExchangeInput}
    {old : ∀ a, Alloc (s a).projection.I} {t : α → ℕ}
    {e : ∀ a, SMExchange (s a)}

/-- Rounding uses the exchange request but does not enumerate flow histories. -/
abbrev RawSource (enc : α → Word) (d : α → ExchangeInput) : Prop :=
  W enc (fun a => exchangeBits (d a))

namespace RawSource

variable {d : α → ExchangeInput}

theorem valuationWord (h : RawSource enc d) : W enc (fun a => encode (d a).I) := by
  refine ((h.field (N.const 0)).field (N.const 0)).congr fun a => ?_
  simp [exchangeBits, request, fieldAt_pack]

theorem agents (h : RawSource enc d) : N enc (fun a => (d a).I.n) :=
  TrialWords.agents h.valuationWord

theorem goods (h : RawSource enc d) : N enc (fun a => (d a).I.m) :=
  TrialWords.goods h.valuationWord

theorem clock (h : RawSource enc d) : N enc (fun a => roundsLog (d a).I.n) := by
  have hu : Complexity.UnaryFn (fun w => roundsLog (exchangeN w)) := by
    simp only [roundsLog_eq]
    exact (Complexity.UnaryFn.const 2).clog ((Complexity.UnaryFn.const 2).mul exchangeN_fp)
  obtain ⟨f, hf, he⟩ := h
  exact ⟨_, hu.comp hf, fun a => by simp [he, exchangeN_exact]⟩

theorem congestion (h : RawSource enc d) : N enc (fun a => congestionSC (d a).I.n (d a).h) := by
  have ht : N enc (fun a => (d a).h) := by
    obtain ⟨f, hf, he⟩ := h
    exact ⟨_, exchangeH_fp.comp hf, fun a => by simp [he, exchangeH_exact]⟩
  exact (N.const 256).mul ((((N.const 2).mul h.clock).add ht).add (N.const 10))

theorem loss (h : RawSource enc d) : N enc (fun a => lossSC (d a).I.n (d a).h) := by
  have hu := unary_loss exchangeN_fp exchangeH_fp
    (fun w => by unfold exchangeH; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  obtain ⟨f, hf, he⟩ := h
  exact ⟨_, hu.comp hf, fun a => by simp [he, exchangeN_exact, exchangeH_exact]⟩

theorem value (h : RawSource enc d) {i : ∀ a, Fin (d a).I.n} {g : ∀ a, Fin (d a).I.m}
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val)) :
    Q enc (fun a => (d a).I.v (i a) (g a)) := by
  refine (((h.valuationWord.field (N.const 2)).field hi).field hg).congr fun a => ?_
  simp [encode, fieldAt_pack, fieldAt_tab]

theorem root (h : RawSource enc d) {i : ∀ a, Fin (d a).I.n}
    (hi : N enc (fun a => (i a).val)) : P enc (fun a => i a ∈ (d a).R) := by
  have hw : W enc (fun a => setBitsSC (d a).R) :=
    (h.field (N.const 2)).congr (fun a => by simp [exchangeBits, fieldAt_pack])
  exact BatchWords.member (d := d) hw hi

theorem matching (h : RawSource enc d) : W enc (fun a => out (d a).I (d a).M) :=
  (h.field (N.const 1)).congr (fun a => by simp [exchangeBits, fieldAt_pack])

theorem matched (h : RawSource enc d) {i : ∀ a, Fin (d a).I.n} {g : ∀ a, Fin (d a).I.m}
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val)) :
    P enc (fun a => (d a).M (g a) = some (i a)) :=
  Release.assigned h.agents h.matching hi hg

theorem complement (h : RawSource enc d) {H : ∀ a, Finset (Fin (d a).I.n)}
    (hh : W enc (fun a => setBitsSC (H a))) : W enc (fun a => setBitsSC (H a)ᶜ) := by
  let n := fun a => (d a).I.n
  have hm := BatchWords.member (d := fun z : Index n => d z.1) (H := fun z => H z.1)
    (i := fun z => z.2) (hh.pull Sigma.fst (ask_outer enc n)) (ask_inner enc n)
  refine W.table h.agents (fun a i => [decide (i ∈ (H a)ᶜ)]) ?_
  exact ForestWords.boolean (hm.not.congr fun _ => Finset.mem_compl.symm)

theorem mask (h : RawSource enc d) {H : ∀ a, Finset (Fin (d a).I.n)}
    {A : ∀ a, Alloc (d a).I}
    (hh : W enc (fun a => setBitsSC (H a))) (ha : W enc (fun a => out (d a).I (A a))) :
    W enc (fun a => out (d a).I (retainRows (H a) (A a))) := by
  let m := fun a => (d a).I.m
  let n := fun z : Index m => (d z.1).I.n
  let view := ask enc m
  have he := ask_outer enc m
  have hv := ask_outer view n
  have h' : RawSource view (fun z : Index m => d z.1) := W.pull h Sigma.fst he
  have ha' := ha.pull Sigma.fst he
  have hg := ask_inner enc m
  have hx := BatchWords.member (d := fun z : Index n => d z.1.1)
    (H := fun z => H z.1.1) (i := fun z => z.2)
    ((hh.pull Sigma.fst he).pull Sigma.fst hv) (ask_inner view n)
  have hy := Release.assigned (I := fun z : Index n => (d z.1.1).I)
    (M := fun z => A z.1.1) (i := fun z => z.2) (g := fun z => z.1.2)
    (h'.agents.pull Sigma.fst hv) (ha'.pull Sigma.fst hv)
    (ask_inner view n) (hg.pull Sigma.fst hv)
  have hKeep := RouteWords.test h'.agents (fun z i => i ∈ H z.1 ∧ A z.1 z.2 = some i) (hx.and hy)
  have hLabel := Release.label (I := fun z : Index m => (d z.1).I)
    (M := fun z => A z.1) (g := fun z => z.2) h'.agents ha' hg
  refine W.table h.goods (fun a g => natBits ((retainRows (H a) (A a) g).elim 0
    (fun i => i.val + 1))) ?_
  refine (hKeep.selectNat hLabel (N.const 0)).bits.congr fun z => ?_
  unfold retainRows
  split <;> rfl

variable {p : ∀ a, TrailSC (d a)}

theorem getGood (hs : RawSource enc d) (h : W enc (fun a => trailBits (d a) (p a)))
    (k : ∀ a, Fin (p a).2.length) (hk : N enc (fun a => (k a).val)) :
    N enc (fun a => ((p a).2.get (k a)).val) := by
  unfold trailBits at h
  have hw := BatchWords.atIndex (l := fun a => (p a).2) (code := fun _ g => natBits g.val)
    (Estimate.get_second h) k hk
  exact (hw.decode hs.goods).congr fun a => cappedNat_bits ((p a).2.get (k a)).isLt.le

theorem getPreceding (hs : RawSource enc d)
    (h : W enc (fun a => trailBits (d a) (p a)))
    (k : ∀ a, Fin (p a).2.length) (hk : N enc (fun a => (k a).val)) :
    N enc (fun a => preceding (d a) (p a).1 (p a).2 (k a)) := by
  have hg := hs.getGood h (fun a => previous (k a)) (hk.sub (N.const 1))
  have hOwner := Release.label (I := fun a => (d a).I) (M := fun a => (d a).M)
    (g := fun a => (p a).2.get (previous (k a))) hs.agents hs.matching hg
  unfold trailBits at h
  have hStart : N enc (fun a => (p a).1.val) :=
    ((Estimate.get_first h).decode hs.agents).congr fun a => cappedNat_bits (p a).1.isLt.le
  exact (hk.eq (N.const 0)).selectNat (hStart.add (N.const 1)) hOwner

set_option maxHeartbeats 850000 in
theorem getShare (hs : RawSource enc d) (h : W enc (fun a => trailBits (d a) (p a)))
    {i : ∀ a, Fin (d a).I.n} {g : ∀ a, Fin (d a).I.m}
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val))
    (hr : ∀ a, ∃ j, routed (d a) (p a).1 (p a).2 j) :
    Q enc (fun a => trailShares (d a) (p a).1 (p a).2 (i a) (g a)) := by
  let n := fun a => (p a).2.length
  have he := ask_outer enc n
  have hs' : RawSource (ask enc n) (fun z => d z.1) := W.pull hs Sigma.fst he
  have hp := h.pull Sigma.fst he
  have hLabel := hs'.getPreceding (p := fun z : Index n => p z.1) hp (fun z => z.2) (ask_inner enc n)
  have hGood := hs'.getGood (p := fun z : Index n => p z.1) hp (fun z => z.2) (ask_inner enc n)
  have h₁ := hLabel.eq ((hi.add (N.const 1)).pull Sigma.fst he)
  have h₂ := hGood.eq (hg.pull Sigma.fst he)
  have hRead : Q (ask enc n) (fun z => stepShare (d z.1) (p z.1).1 (p z.1).2
      (i z.1) (g z.1) z.2) := by
    refine ((h₁.and h₂).choose (Q.const 1) (Q.const 0)).congr fun z => ?_
    simp only [stepShare, Fin.val_inj]
  refine (Q.sum (n := n) (BatchWords.path_length (p := p) h)
    (fun a => stepShare (d a) (p a).1 (p a).2 (i a) (g a)) hRead).congr fun a => ?_
  obtain ⟨j, hj⟩ := hr a
  exact (hj.shares _ _).symm

end RawSource

structure Input (enc : α → Word) (s : α → SMExchangeInput)
    (old : ∀ a, Alloc (s a).projection.I) (t : α → ℕ) (e : ∀ a, SMExchange (s a)) : Prop where
  src : RawSource enc (fun a => (s a).projection)
  old : W enc (fun a => out (s a).projection.I (old a))
  time : N enc t
  exchange : W enc (fun a => (e a).word)

def inputWord (s : SMExchangeInput) (old : Alloc s.projection.I) (t : ℕ) (e : SMExchange s) :
    Word := pack [s.word, out s.projection.I old, natBits (t + 1), e.word]

theorem input_read (ht : ∀ a, t a + 1 ≤ 4 * roundsLog (s a).projection.I.n) :
    Input (fun a => inputWord (s a) (old a) (t a) (e a)) s old t e := by
  let w := fun a => inputWord (s a) (old a) (t a) (e a)
  have hw := W.self w
  have hs : W w (fun a => (s a).word) :=
    (hw.field (N.const 0)).congr (fun a => by simp [w, inputWord, fieldAt_pack])
  have hSrc : RawSource w (fun a => (s a).projection) :=
    (hs.field (N.const 0)).congr (fun a => by simp [SMExchangeInput.word, fieldAt_pack])
  have hOld : W w (fun a => out (s a).projection.I (old a)) :=
    (hw.field (N.const 1)).congr (fun a => by simp [w, inputWord, fieldAt_pack])
  have hTime : W w (fun a => natBits (t a + 1)) :=
    (hw.field (N.const 2)).congr (fun a => by simp [w, inputWord, fieldAt_pack])
  have hN : N w (fun a => t a + 1) :=
    (hTime.decode ((N.const 4).mul hSrc.clock)).congr (fun a => cappedNat_bits (ht a))
  have hExchange : W w (fun a => (e a).word) :=
    (hw.field (N.const 3)).congr (fun a => by simp [w, inputWord, fieldAt_pack])
  exact ⟨hSrc, hOld, (hN.sub (N.const 1)).congr (fun a => Nat.add_sub_cancel (t a) 1), hExchange⟩

theorem input_target_read :
    Q (fun a => inputWord (s a) (old a) (t a) (e a)) (fun a => (s a).target) := by
  let w := fun a => inputWord (s a) (old a) (t a) (e a)
  refine (((W.self w).field (N.const 0)).field (N.const 1)).congr fun a => ?_
  simp [w, inputWord, SMExchangeInput.word, fieldAt_pack]

theorem Input.pull (h : Input enc s old t e) {view : β → Word} (u : β → α)
    (hu : W view (fun b => enc (u b))) :
    Input view (fun b => s (u b)) (fun b => old (u b)) (fun b => t (u b)) (fun b => e (u b)) :=
  ⟨W.pull h.src u hu, h.old.pull u hu, h.time.pull u hu, h.exchange.pull u hu⟩

theorem Input.initialWord (h : Input enc s old t e) :
    W enc (fun a => pack ((e a).initial.map (trailBits (s a).projection))) :=
  (h.exchange.field (N.const 0)).congr (fun a => by simp [SMExchange.word, fieldAt_pack])

theorem Input.pathsWord (h : Input enc s old t e) :
    W enc (fun a => pack ((e a).paths.map (trailBits (s a).projection))) :=
  (h.exchange.field (N.const 3)).congr (fun a => by simp [SMExchange.word, fieldAt_pack])

theorem Input.activeWord (h : Input enc s old t e) :
    W enc (fun a => setBitsSC (e a).active) :=
  (h.exchange.field (N.const 2)).congr (fun a => by simp [SMExchange.word, fieldAt_pack])

variable {i : ∀ a, Agent (s a)} {g : ∀ a, Good (s a)}

theorem Input.active (h : Input enc s old t e) (hi : N enc (fun a => (i a).val)) :
    P enc (fun a => i a ∈ (e a).active) :=
  BatchWords.member (d := fun a => (s a).projection) h.activeWord hi

theorem Input.recipients (h : Input enc s old t e) :
    W enc (fun a => setBitsSC (roundRecipients (e a) (old a))) := by
  let n := fun a => (s a).projection.I.n
  have h' := h.pull Sigma.fst (ask_outer enc n)
  have hx := h'.active (i := fun z : Index n => z.2) (ask_inner enc n)
  have hb := Release.holds (I := fun z : Index n => (s z.1).projection.I)
    (M := fun z => old z.1) (i := fun z => z.2)
    h'.src.agents h'.src.goods h'.old (ask_inner enc n)
  refine W.table h.src.agents (fun a i => [decide (i ∈ roundRecipients (e a) (old a))]) ?_
  exact ForestWords.boolean ((hx.or hb).congr fun _ => Finset.mem_union.symm)

theorem Input.optional (h : Input enc s old t e) :
    W enc (fun a => setBitsSC (roundOptional (e a))) := by
  let n := fun a => (s a).projection.I.n
  have h' := h.pull Sigma.fst (ask_outer enc n)
  have hx := h'.active (i := fun z : Index n => z.2) (ask_inner enc n)
  have hr := h'.src.root (i := fun z : Index n => z.2) (ask_inner enc n)
  refine W.table h.src.agents (fun a i => [decide (i ∈ roundOptional (e a))]) ?_
  exact ForestWords.boolean ((hr.and hx.not).congr fun _ => Finset.mem_sdiff.symm)

set_option maxHeartbeats 900000 in
private theorem readMoves {d : α → ExchangeInput}
    {l : ∀ a, List (TrailSC (d a))} {i : ∀ a, Fin (d a).I.n} {g : ∀ a, Fin (d a).I.m}
    (hs : RawSource enc d)
    (hw : W enc (fun a => pack ((l a).map (trailBits (d a)))))
    (hl : ∀ a p, p ∈ l a → ∃ z, routed (d a) p.1 p.2 z)
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val)) :
    Q enc (fun a => Augment.moves (d a) (l a) (i a) (g a)) := by
  let n := fun a => (l a).length
  have he := ask_outer enc n
  have ht : RawSource (ask enc n) (fun z => d z.1) := W.pull hs Sigma.fst he
  have hx := BatchWords.atIndex (l := fun z : Index n => l z.1)
    (code := fun z => trailBits (d z.1)) (hw.pull Sigma.fst he)
    (fun z : Index n => z.2) (ask_inner enc n)
  have hq : Q enc (fun a => ((l a).map fun p => trailShares (d a) p.1 p.2 (i a) (g a)).sum) := by
    refine BatchWords.sum (l := l) (code := fun a => trailBits (d a))
      hw (fun a p => trailShares (d a) p.1 p.2 (i a) (g a)) ?_
    refine RawSource.getShare (d := fun z : Index n => d z.1)
      (p := fun z => (l z.1).get z.2) (i := fun z => i z.1) (g := fun z => g z.1)
      ht hx (hi.pull Sigma.fst he) (hg.pull Sigma.fst he) ?_
    exact fun z => hl z.1 _ (List.get_mem _ z.2)
  exact hq.congr (fun a => (moves_eq_map (l a) (i a) (g a)).symm)

theorem Input.shift (h : Input enc s old t e)
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val)) :
    Q enc (fun a => shiftedShares (e a) (t a) (i a) (g a)) := by
  have hp := readMoves (d := fun a => (s a).projection) h.src (l := fun a => (e a).initial) h.initialWord
    (fun a p hp => by
      obtain ⟨j, _, hbig⟩ := (e a).terminal p hp
      exact ⟨some j, bigTrail.routed hbig⟩) hi hg
  have hq := readMoves (d := fun a => (s a).projection) h.src (l := fun a => (e a).paths) h.pathsWord
    (fun a p hp => by
      obtain ⟨j, hr, _⟩ := smallTrail.routed ((e a).paths_legal p hp)
      exact ⟨j, hr⟩) hi hg
  have hκ := h.src.congestion
  have hscale : Q enc (fun a => smallPathScale (s a) (t a)) :=
    (Q.const 1).div (((Q.const 2).mul hκ.rat).mul (h.time.rat.add (Q.const 1)))
  exact ((Q.const (1 / 2)).mul hp).add (hscale.mul hq)

theorem Input.used (h : Input enc s old t e) (hg : N enc (fun a => (g a).val)) :
    Q enc (fun a => usedShares (e a) (t a) (g a)) := by
  let n := fun a => (s a).projection.I.n
  have ha := ask_outer enc n
  exact Q.sum h.src.agents (fun a i => shiftedShares (e a) (t a) i (g a))
    ((h.pull Sigma.fst ha).shift (i := fun z : Index n => z.2) (g := fun z => g z.1)
      (ask_inner enc n) (hg.pull Sigma.fst ha))

theorem Input.small (h : Input enc s old t e)
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val)) :
    P enc (fun a => g a ∈ (s a).small (i a)) :=
  (((Q.const 0).lt (h.src.value hi hg)).and
    ((h.src.value hi hg).lt ((Q.const 1).div h.src.loss.rat))).congr fun a => by
    simp [SMExchangeInput.small, SMExchangeInput.delta]

theorem Input.fraction (h : Input enc s old t e)
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val)) :
    Q enc (fun a => roundShares (e a) (old a) (t a) (i a) (g a)) := by
  have hRetained : Q enc (fun a => retainedShares (e a) (t a) (i a) (g a)) :=
    (h.shift hi hg).add ((h.src.matched hi hg).choose ((Q.const 1).sub (h.used hg)) (Q.const 0))
  have hDrop := (h.active hi).and (h.small hi hg).not
  have hOld := Release.assigned (I := fun a => (s a).projection.I)
    (M := old) (i := i) (g := g) h.src.agents h.old hi hg
  exact (hDrop.choose (Q.const 0) hRetained).add
    (hOld.choose (h.time.rat.div (h.time.rat.add (Q.const 1))) (Q.const 0))

theorem Input.matrix (h : Input enc s old t e) :
    W enc (fun a => sharesBits (roundInstance (e a) (old a)) (roundShares (e a) (old a) (t a))) := by
  let n := fun a => (s a).projection.I.n
  let m := fun z : Index n => (s z.1).projection.I.m
  have h₁ := h.pull Sigma.fst (ask_outer enc n)
  have he := ask_outer (ask enc n) m
  have h₂ := h₁.pull Sigma.fst he
  refine W.table h.src.agents
    (fun a i => tab fun g => ratBits (roundShares (e a) (old a) (t a) i g)) ?_
  refine W.table (n := m) h₁.src.goods
    (fun z g => ratBits (roundShares (e z.1) (old z.1) (t z.1) z.2 g)) ?_
  exact h₂.fraction (i := fun z : Index m => z.1.2) (g := fun z => z.2)
    ((ask_inner enc n).pull Sigma.fst he) (ask_inner _ m)

theorem Input.output (h : Input enc s old t e)
    (hr : ∀ a, RoundInput (s a) (old a) (t a))
    (hLimit : ∀ a, t a + 1 ≤ 4 * roundsLog (s a).projection.I.n)
    (hVal : W enc (fun a => encode (roundInstance (e a) (old a)))) :
    ∃ o : ∀ a, RoundOutput (s a) (t a + 1), W enc (fun a => (o a).word) ∧
      ∀ a, Augment.Owners (old a) ∪ (e a).active ⊆ Augment.Owners (o a).small ∧
        Augment.Owners (s a).projection.M \ (e a).active ⊆ Augment.Owners (o a).big ∧
        (s a).nu - ((e a).active ∩ (s a).projection.R).card ≤
          2 * ((Augment.Owners (o a).big ∩ (s a).projection.R) \ (e a).active).card := by
  have hd : Q enc (fun a => (s a).delta) :=
    (Q.const 1).div h.src.loss.rat
  have hSource : W enc (fun a => SlotWords.source (roundSlots (e a) (hr a))) :=
    ForestWords.append (ForestWords.framed hVal) (h.matrix.pair hd)
  obtain ⟨A, hA, hSpec⟩ := optional_slots
    (s := fun a => roundSlots (e a) (hr a)) (R := fun a => roundOptional (e a))
    (fun a => delta_pos (s a)) hSource h.optional
  choose p hp hNonempty hBest using hSpec
  choose q hq using hNonempty
  let o (a : α) := supportedRound_output (hp a) (q a, A a) (hq a)
  have hs := h.recipients
  have hc := h.src.complement hs
  have hBig := h.src.mask (A := A) hc hA
  have hSmall := h.src.mask (A := A) hs hA
  exact ⟨o, Release.pack_read h.src.agents h.src.goods hBig hSmall,
    fun a => supportedRound_coverage (hp a) (q a, A a) (hq a) (hBest a) (hLimit a)⟩

set_option maxHeartbeats 800000 in
theorem Input.incoming (h : Input enc s old t e)
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val)) :
    P enc (fun a => g a ∈ trailFirstGoods (e a).paths (i a)) := by
  let n := fun a => (e a).paths.length
  let p (z : Index n) := ((e z.1).paths.get z.2)
  have he := ask_outer enc n
  have h' := h.pull Sigma.fst he
  have hi' := hi.pull Sigma.fst he
  have hg' := hg.pull Sigma.fst he
  have hp : W (ask enc n) (fun z => trailBits (s z.1).projection (p z)) :=
    BatchWords.atIndex (l := fun z : Index n => (e z.1).paths)
      (code := fun z => trailBits (s z.1).projection) (h.pathsWord.pull Sigma.fst he)
      (fun z => z.2) (ask_inner enc n)
  have hf (z : Index n) : 0 < (p z).2.length := by
    obtain ⟨g, gs, hgs, _⟩ := ((e z.1).paths_legal (p z) (List.get_mem _ z.2)).2.2
    simp [hgs]
  have hStart : N (ask enc n) (fun z => (p z).1.val) := by
    unfold trailBits at hp
    exact ((Estimate.get_first hp).decode h'.src.agents).congr
      (fun z => cappedNat_bits (p z).1.isLt.le)
  have hGood := h'.src.getGood (p := p) hp (fun z => ⟨0, hf z⟩) (N.const 0)
  have hRead : P (ask enc n) (fun z => (p z).1 = i z.1 ∧ (p z).2.head? = some (g z.1)) := by
    refine ((hStart.eq hi').and (hGood.eq hg')).congr fun z => ?_
    have hh : (p z).2.head? = some ((p z).2.get ⟨0, hf z⟩) := by
      simp [List.head?_eq_getElem?, List.getElem?_eq_getElem (hf z), List.get_eq_getElem]
    rw [hh]
    simp only [Fin.val_inj, Option.some.injEq]
  refine (RouteWords.test (BatchWords.size h.pathsWord)
    (fun a k => ((e a).paths.get k).1 = i a ∧ ((e a).paths.get k).2.head? = some (g a)) hRead).congr ?_
  intro a
  constructor
  · rintro ⟨k, hk, hf⟩
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨_, List.mem_filter.mpr ⟨List.get_mem _ k, decide_eq_true hk⟩, hf⟩)
  · intro hg
    obtain ⟨p, hp, hf⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hg)
    obtain ⟨hp, hi⟩ := List.mem_filter.mp hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨j, of_decide_eq_true hi, hf⟩

theorem Input.anchor (h : Input enc s old t e)
    (hi : N enc (fun a => (i a).val)) (hg : N enc (fun a => (g a).val)) :
    P enc (fun a => g a ∈ roundAnchor (e a) (old a) (i a)) := by
  have hx := h.active hi
  have hNew := h.incoming hi hg
  have hOld := Release.assigned (I := fun a => (s a).projection.I)
    (M := old) h.src.agents h.old hi hg
  refine ((hx.and hNew).or (hx.not.and hOld)).congr fun a => ?_
  by_cases hA : i a ∈ (e a).active <;> simp [roundAnchor, hA, goodsOf]

private theorem pack_filterMap {γ : Type} {l : List γ} (p : γ → Prop) [DecidablePred p]
    (code : γ → Word) :
    pack ((l.filter p).map code) =
      (l.map fun x => if p x then frame (code x) else []).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hi : ((xs.filter p).map code).flatMap frame =
        (xs.map fun x => if p x then frame (code x) else []).flatten := ih
    by_cases hx : p x <;> simp [pack, hx, hi]

theorem Input.order (h : Input enc s old t e) (hi : N enc (fun a => (i a).val)) :
    W enc (fun a => orderWord (roundSupportOrder (e a) (old a) (i a))) := by
  let m := fun a => (s a).projection.I.m
  have he := ask_outer enc m
  have hx := (h.pull Sigma.fst he).anchor
    (i := fun z : Index m => i z.1) (g := fun z => z.2) (hi.pull Sigma.fst he) (ask_inner enc m)
  have hg := ForestWords.choice hx (ForestWords.framed (ask_inner enc m).bits)
    (ForestWords.empty (ask enc m))
  refine (ForestWords.gather h.src.goods
    (fun a g => if g ∈ roundAnchor (e a) (old a) (i a) then frame (natBits g.val) else []) hg).congr ?_
  intro a
  rw [List.ofFn_eq_map]
  exact (pack_filterMap _ _).symm

theorem Input.queryBatch (h : Input enc s old t e)
    (hT : Q enc (fun a => (s a).target)) :
    W enc (fun a => tab fun i : Agent (s a) =>
      pack [natBits (s a).projection.I.n, natBits (s a).projection.I.m, natBits i.val,
        ratBits (s a).target, orderWord (roundSupportOrder (e a) (old a) i)]) := by
  let n := fun a => (s a).projection.I.n
  have he := ask_outer enc n
  have h' := h.pull Sigma.fst he
  have hi := ask_inner enc n
  have hOrder := h'.order (i := fun z : Index n => z.2) hi
  refine W.table h.src.agents _ ?_
  exact ForestWords.append (ForestWords.framed h'.src.agents.bits) (ForestWords.append
    (ForestWords.framed h'.src.goods.bits) (ForestWords.append (ForestWords.framed hi.bits)
    ((hT.pull Sigma.fst he).pair hOrder)))

theorem Input.encode_roundInstance (h : Input enc s old t e)
    (hWeights : W enc (fun a => tab fun i : Agent (s a) => tab fun g : Good (s a) =>
      ratBits ((s a).valuation i |>.supportWeights (roundSupportOrder (e a) (old a) i) g))) :
    W enc (fun a => encode (roundInstance (e a) (old a))) := by
  let n := fun a => (s a).projection.I.n
  let m := fun z : Index n => (s z.1).projection.I.m
  have hn := ask_outer enc n
  have hm := ask_outer (ask enc n) m
  have h' := (h.pull Sigma.fst hn).pull Sigma.fst hm
  have hi := (ask_inner enc n).pull Sigma.fst hm
  have hg := ask_inner (ask enc n) m
  have hRecipients := (h.recipients.pull Sigma.fst hn).pull Sigma.fst hm
  have hp := BatchWords.member (d := fun z : Index m => (s z.1.1).projection)
    (H := fun z => roundRecipients (e z.1.1) (old z.1.1)) (i := fun z => z.1.2) hRecipients hi
  have hRead : Q (ask (ask enc n) m) (fun z =>
      (s z.1.1).valuation z.1.2 |>.supportWeights (roundSupportOrder (e z.1.1) (old z.1.1) z.1.2) z.2) := by
    refine ((((hWeights.pull Sigma.fst hn).pull Sigma.fst hm).field hi).field hg).congr ?_
    intro z
    simp only [fieldAt_tab]
  have hVal := hp.choose hRead (h'.src.value (i := fun z => z.1.2) (g := fun z => z.2) hi hg)
  have hRows : W enc (fun a => tab fun i : Agent (s a) => tab fun g : Good (s a) =>
      ratBits (roundValue (e a) (old a) i g)) := by
    refine W.table h.src.agents _ (W.table ((h.pull Sigma.fst hn).src.goods) _ ?_)
    exact hVal
  exact ForestWords.append (ForestWords.framed h.src.agents.bits) (h.src.goods.bits.pair hRows)

end RoundReader

private theorem framed_pair_length (u v : Word) : (pack [u, v]).length = 2 * u.length + 2 * v.length + 2 := by
  simp [pack, frame]
  omega

-- uses: OracleProgram.implementPure OracleProgram.retain OracleProgram.seq queryBatch
private theorem compileRoundBatch {X : Type} {T : Scale X} {input output : X → Word}
    {oracle : X → WordOracle} {packets answers : X → List Word}
    (hInput : T.Small (fun x => (input x).length))
    (hAnswers : T.Small (fun x => (pack (answers x)).length))
    (hPre : ExchangeTree.Writer.W input (fun x => pack [input x, pack (packets x)]))
    (hPost : ExchangeTree.Writer.W (fun x => pack [input x, pack (answers x)]) output)
    (hNonempty : ∀ x, packets x ≠ [])
    (hReplies : ∀ x, List.Forall₂ (fun p r => oracle x p = some r) (packets x) (answers x)) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ x,
      OracleRuns P (oracle x) (input x) (output x) (packets x).length
        ((C : ℝ) * T.bound x ^ d) := by
  obtain ⟨prep, hPrep, hPrepExact⟩ := hPre
  obtain ⟨finish, hFinish, hFinishExact⟩ := hPost
  obtain ⟨A, a, j, hA⟩ := OracleProgram.implementPure hPrep
  obtain ⟨B, b, k, hB⟩ := queryBatch
  obtain ⟨D, d, l, hD⟩ := OracleProgram.retain B
  obtain ⟨F, f, v, hF⟩ := OracleProgram.implementPure hFinish
  obtain ⟨G, g, u, hG⟩ := OracleProgram.seq A D
  obtain ⟨P, p, w, hP⟩ := OracleProgram.seq G F
  let prepTime (x : X) := (a : ℝ) * ((input x).length + 1) ^ j
  let batchTime (x : X) := (b : ℝ) * ((pack (packets x)).length + (pack (answers x)).length + 1) ^ k
  let queryTime (x : X) := (d : ℝ) * (batchTime x + (input x).length + (pack (packets x)).length + 1) ^ l
  let finishTime (x : X) := (f : ℝ) * ((pack [input x, pack (answers x)]).length + 1) ^ v
  let firstTime (x : X) := (g : ℝ) * (prepTime x + queryTime x + 1) ^ u
  let totalTime (x : X) := (p : ℝ) * (firstTime x + finishTime x + 1) ^ w
  have hPrepTime : T.Small prepTime := hInput.poly (fun _ => by positivity) a j
  have hPackets : T.Small (fun x => (pack (packets x)).length) :=
    (T.fp hInput hPrep hPrepExact).size.mono
      (fun x => by exact_mod_cast (Estimate.pair_length_le (input x) (pack (packets x))).2)
  have hBatchTime : T.Small batchTime := (hPackets.add hAnswers).poly (fun _ => by positivity) b k
  have hQueryTime : T.Small queryTime :=
    ((hBatchTime.add hInput).add hPackets).poly (fun _ => by dsimp [batchTime]; positivity) d l
  have hFinishInput : T.Small (fun x => (pack [input x, pack (answers x)]).length) := by
    have he := (((T.const 2).mul hInput (fun _ => by positivity) (fun _ => by positivity)).add
      ((T.const 2).mul hAnswers (fun _ => by positivity) (fun _ => by positivity))).add (T.const 2)
    refine he.mono fun x => ?_
    rw [framed_pair_length]
    push_cast
    exact le_rfl
  have hFinishTime : T.Small finishTime := hFinishInput.poly (fun _ => by positivity) f v
  have hFirstTime : T.Small firstTime :=
    (hPrepTime.add hQueryTime).poly (fun _ => by dsimp [prepTime, queryTime, batchTime]; positivity) g u
  have hTotalTime : T.Small totalTime :=
    (hFirstTime.add hFinishTime).poly
      (fun _ => by dsimp [firstTime, finishTime, prepTime, queryTime, batchTime]; positivity) p w
  obtain ⟨C, E, hTime⟩ := hTotalTime
  refine ⟨P, C, E, fun x => ?_⟩
  have hA' := hA (oracle x) (input x)
  rw [hPrepExact] at hA'
  have hB' := hB (oracle x) _ _ (hNonempty x) (hReplies x)
  have hD' := hD (oracle x) (input x) _ _ _ _ hB'
  have hF' := hF (oracle x) (pack [input x, pack (answers x)])
  rw [hFinishExact] at hF'
  have hG' := hG (oracle x) _ _ _ _ _ _ _ hA' hD'
  have hP' := hP (oracle x) _ _ _ _ _ _ _ hG' hF'
  rw [Nat.zero_add, Nat.add_zero] at hP'
  exact hP'.mono (hTime x)

private structure SupportedRoundTask where
  s : SMExchangeInput
  old : Alloc s.projection.I
  t : ℕ
  exchange : SMExchange s
  valid : RoundInput s old t
  rounds : t + 1 ≤ 4 * roundsLog s.projection.I.n

namespace SupportedRoundTask

def input (x : SupportedRoundTask) : Word :=
  RoundReader.inputWord x.s x.old x.t x.exchange

def order (x : SupportedRoundTask) (i : Agent x.s) : List (Good x.s) :=
  roundSupportOrder x.exchange x.old i

def baseAgent (x : SupportedRoundTask) : Agent x.s :=
  ⟨0, x.s.projection.I.hn⟩

def packetRow (x : SupportedRoundTask) (i : Agent x.s) : List Word :=
  List.ofFn (fun j : Fin (x.order i).length =>
    valuePacket i (((x.order i).take (j.val + 1)).toFinset))

def answerRow (x : SupportedRoundTask) (i : Agent x.s) : List Word :=
  List.ofFn (fun j : Fin (x.order i).length =>
    ratBits (x.s.rawInstance.v i (((x.order i).take (j.val + 1)).toFinset)))

def packets (x : SupportedRoundTask) : List Word :=
  valuePacket x.baseAgent (∅ : Finset (Good x.s)) :: (List.ofFn x.packetRow).flatten

def answers (x : SupportedRoundTask) : List Word :=
  ratBits (x.s.rawInstance.v x.baseAgent ∅) :: (List.ofFn x.answerRow).flatten

private theorem forall₂_map_same {α β γ : Type} {l : List α} {p : β → γ → Prop}
    {g : α → β} {h : α → γ} (H : ∀ x ∈ l, p (g x) (h x)) :
    List.Forall₂ p (l.map g) (l.map h) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih => exact .cons (H x (by simp)) (ih (fun y hy => H y (List.mem_cons_of_mem _ hy)))

theorem legal (x : SupportedRoundTask) :
    List.Forall₂ (fun p a => valueOracle x.s.rawInstance p = some a) x.packets x.answers := by
  unfold packets answers
  refine List.Forall₂.cons (valueOracle_reply x.s.rawInstance x.baseAgent ∅) ?_
  apply List.rel_flatten
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  apply forall₂_map_same
  intro i _
  rw [packetRow, answerRow, List.ofFn_eq_map, List.ofFn_eq_map]
  exact forall₂_map_same (fun j _ => valueOracle_reply _ _ _)

theorem count_le (x : SupportedRoundTask) :
    x.packets.length ≤ 2 * x.s.projection.I.n * x.s.projection.I.m := by
  have hm := exchangeGoods_pos x.exchange x.valid
  have hn := x.s.projection.I.hn
  have hv (i : Agent x.s) : (x.packetRow i).length ≤ x.s.projection.I.m := by
    simp only [packetRow, List.length_ofFn, order, roundSupportOrder]
    exact (List.length_filter_le _ _).trans List.length_finRange.le
  have hs : (∑ i, (x.packetRow i).length) ≤ x.s.projection.I.n * x.s.projection.I.m := by
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hv i)
  unfold packets
  rw [List.length_cons, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  have hnm : 1 ≤ x.s.projection.I.n * x.s.projection.I.m :=
    Nat.mul_pos x.s.projection.I.hn hm
  change (∑ i : Agent x.s, (x.packetRow i).length) + 1 ≤ _
  rw [Nat.mul_assoc]
  exact (Nat.add_le_add_right hs 1).trans (by omega)

private theorem pack_length_cap (l : List Word) (B : ℕ)
    (h : ∀ w ∈ l, w.length ≤ B) : (pack l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [pack]
  | cons w ws ih =>
    have hHead := h w (by simp)
    have hTail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    change (frame w ++ pack ws).length ≤ (ws.length + 1) * (2 * B + 1)
    simp only [List.length_append, frame, List.length_replicate, List.length_cons, Nat.add_mul]
    omega

theorem answers_length (x : SupportedRoundTask) :
    (pack x.answers).length ≤
      2 * x.s.projection.I.n * x.s.projection.I.m * (2 * x.s.bits + 1) := by
  refine (pack_length_cap x.answers x.s.bits (fun r hr => ?_)).trans ?_
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact x.s.bits_le _ _
    · obtain ⟨l, hl, hlr⟩ := List.mem_flatten.mp hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hlr
      exact x.s.bits_le _ _
  · rw [← x.legal.length_eq]
    exact Nat.mul_le_mul_right _ x.count_le

def scale : Scale SupportedRoundTask where
  bound x := (x.s.projection.I.n : ℝ) + x.s.projection.I.m + x.s.bits + x.input.length + 1
  one x := by
    linarith [Nat.cast_nonneg (α := ℝ) x.s.projection.I.n, Nat.cast_nonneg (α := ℝ) x.s.projection.I.m,
      Nat.cast_nonneg (α := ℝ) x.s.bits, Nat.cast_nonneg (α := ℝ) x.input.length]

theorem input_size : scale.Small (fun x => x.input.length) := by
  apply scale.self.mono
  intro x
  dsimp [scale]
  linarith [Nat.cast_nonneg (α := ℝ) x.s.projection.I.n, Nat.cast_nonneg (α := ℝ) x.s.projection.I.m,
    Nat.cast_nonneg (α := ℝ) x.s.bits]

theorem answer_size : scale.Small (fun x => (pack x.answers).length) := by
  refine ⟨6, 3, fun x => ?_⟩
  have hn : (x.s.projection.I.n : ℝ) ≤ scale.bound x := by
    dsimp [scale]
    linarith [Nat.cast_nonneg (α := ℝ) x.s.projection.I.m, Nat.cast_nonneg (α := ℝ) x.s.bits,
      Nat.cast_nonneg (α := ℝ) x.input.length]
  have hm : (x.s.projection.I.m : ℝ) ≤ scale.bound x := by
    dsimp [scale]
    linarith [Nat.cast_nonneg (α := ℝ) x.s.projection.I.n, Nat.cast_nonneg (α := ℝ) x.s.bits,
      Nat.cast_nonneg (α := ℝ) x.input.length]
  have hb : (x.s.bits : ℝ) + 1 ≤ scale.bound x := by
    dsimp [scale]
    linarith [Nat.cast_nonneg (α := ℝ) x.s.projection.I.n, Nat.cast_nonneg (α := ℝ) x.s.projection.I.m,
      Nat.cast_nonneg (α := ℝ) x.input.length]
  have hAns : ((pack x.answers).length : ℝ) ≤
      2 * (x.s.projection.I.n : ℝ) * x.s.projection.I.m * (2 * x.s.bits + 1) := by
    exact_mod_cast x.answers_length
  refine hAns.trans ?_
  have hB : (2 : ℝ) * x.s.bits + 1 ≤ 3 * scale.bound x := by linarith [scale.one x]
  have hz : 0 ≤ scale.bound x := zero_le_one.trans (scale.one x)
  calc
    _ ≤ 2 * scale.bound x * scale.bound x * (3 * scale.bound x) := by gcongr
    _ = _ := by norm_num; ring

end SupportedRoundTask

private theorem flatRow_field {n : ℕ} (row : Fin n → List Word) (dummy : Word)
    (i : Fin n) (j : Fin (row i).length) :
    fieldAt (pack (dummy :: (List.ofFn row).flatten))
      (1 + ((List.ofFn row).take i.val).flatten.length + j.val) = (row i).get j := by
  let rows := List.ofFn row
  have hi : i.val < rows.length := by simp [rows]
  have hAt : rows[i.val] = row i := by simp [rows]
  have he : rows.flatten = (rows.take i.val).flatten ++ row i ++ (rows.drop (i.val + 1)).flatten := by
    conv_lhs => rw [← List.take_append_drop i.val rows, List.drop_eq_getElem_cons hi]
    rw [List.flatten_append, List.flatten_cons, hAt, List.append_assoc]
  let k := (rows.take i.val).flatten.length
  have hj : k ≤ k + j.val := Nat.le_add_right _ _
  have hlt : k + j.val < rows.flatten.length := by
    rw [he]
    simp only [List.length_append]
    have hj := j.isLt
    dsimp [k]
    omega
  have hf : fieldAt (pack (dummy :: rows.flatten)) (1 + k + j.val) =
      fieldAt (pack rows.flatten) (k + j.val) := by
    rw [show 1 + k + j.val = (k + j.val) + 1 by omega]
    simp [fieldAt, Function.iterate_succ_apply, frameRest_pack]
  change fieldAt (pack (dummy :: rows.flatten)) (1 + k + j.val) = _
  rw [hf, fieldAt_pack _ _ hlt]
  simp only [he, List.append_assoc, List.getElem_append_right hj, List.get_eq_getElem]
  simp [k, List.getElem_append_left j.isLt]

private theorem flatPrefix_length {n : ℕ} (row : Fin n → List Word) (i : Fin n) :
    ((List.ofFn row).take i.val).flatten.length =
      ∑ j : Fin i.val, (row (Fin.castLE i.isLt.le j)).length := by
  rw [List.length_flatten, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp [List.getElem_take, List.getElem_ofFn]

namespace SupportedRoundTask

open Complexity ExchangeTree.Writer

private abbrev agents (x : SupportedRoundTask) := x.s.projection.I.n

private theorem reader {enc : SupportedRoundTask → Word} (h : W enc input) :
    RoundReader.Input enc (fun x => x.s) (fun x => x.old) (fun x => x.t) (fun x => x.exchange) :=
  (RoundReader.input_read (fun x : SupportedRoundTask => x.rounds)).pull id h

private def supportInput (x : SupportedRoundTask) (i : Agent x.s) : Word :=
  pack [List.replicate x.s.projection.I.m true,
    pack [natBits x.s.projection.I.n, natBits x.s.projection.I.m, natBits i.val,
      ratBits x.s.target, orderWord (x.order i)]]

private theorem padded_support_read {enc : SupportedRoundTask → Word} (h : W enc input) :
    W (ask enc agents) (fun z => z.1.supportInput z.2) := by
  let src := reader h
  have he := ask_outer enc agents
  have h' := src.pull Sigma.fst he
  have hSize := Estimate.unary h'.src.goods
  have hT := (RoundReader.input_target_read
    (s := fun x : SupportedRoundTask => x.s) (old := fun x => x.old)
    (t := fun x => x.t) (e := fun x => x.exchange)).pull id h
  have hStages := (src.queryBatch hT).pull Sigma.fst he
  refine (hSize.pair (hStages.field (ask_inner enc agents))).congr fun z => ?_
  simp [supportInput, fieldAt_tab, order]

-- uses: supportPackets_exact
private theorem packet_rows_read {make : Word → Word} (hMake : make ∈ FP)
    (hExact : ∀ (x : SupportedRoundTask) (i : Agent x.s), make (x.supportInput i) = pack (x.packetRow i)) :
    W (ask input agents) (fun z => pack (z.1.packetRow z.2)) := by
  have hin := padded_support_read (W.self input)
  refine (W.pull (show W (fun w : Word => w) make from
    ⟨make, hMake, fun _ => rfl⟩) _ hin).congr fun z => ?_
  exact hExact z.1 z.2

private theorem preparation {make : Word → Word} (hMake : make ∈ FP)
    (hExact : ∀ (x : SupportedRoundTask) (i : Agent x.s), make (x.supportInput i) = pack (x.packetRow i)) :
    W input (fun x => pack [x.input, pack x.packets]) := by
  let r := reader (W.self input)
  have hRaw := ForestWords.gather r.src.agents (fun x i => pack (x.packetRow i)) (packet_rows_read hMake hExact)
  have hPack : W input (fun x => pack (List.ofFn x.packetRow).flatten) := by
    refine hRaw.congr fun x => ?_
    change (List.ofFn (pack ∘ x.packetRow)).flatten = _
    rw [← List.map_ofFn]
    have he := ForestWords.pack_flatten (List.ofFn x.packetRow) id
    simpa using he.symm
  have hZero : W input (fun x => natBits x.baseAgent.val) := (N.const 0).bits
  have hMask : W input (fun x => List.ofFn (fun _ : Good x.s => false)) :=
    (ForestWords.gather r.src.goods (fun _ _ => [false])
      ⟨_, constFn_mem_FP [false], fun _ => rfl⟩).congr fun x => by
        simp [List.ofFn_eq_map]
  have hFirst : W input (fun x => valuePacket x.baseAgent (∅ : Finset (Good x.s))) := by
    refine (hZero.pair hMask).congr fun x => ?_
    simp [valuePacket]
  exact (W.self input).pair (ForestWords.append (ForestWords.framed hFirst) hPack)

private def received (x : SupportedRoundTask) : Word := pack [x.input, pack x.answers]

private theorem received_input : W received input :=
  ((W.self received).field (N.const 0)).congr (fun x => by simp [received, fieldAt_pack])

private theorem received_answers : W received (fun x => pack x.answers) :=
  ((W.self received).field (N.const 1)).congr (fun x => by simp [received, fieldAt_pack])

private theorem answer_rows_read :
    W (ask received agents) (fun z => pack (z.1.answerRow z.2)) := by
  let view := ask received agents
  let k (z : Index agents) := z.2.val
  let jCount (z : Index agents) := (z.1.order z.2).length
  have he := ask_outer received agents
  have hInput := (reader received_input).pull Sigma.fst he
  have hLen : N view jCount := by
    exact (hInput.order (i := fun z : Index agents => z.2) (ask_inner received agents)).size.congr
      (fun z => by simp [jCount, order])
  have hEarlier := ask_outer view k
  have hR := hInput.pull Sigma.fst hEarlier
  have hEarlierLen : N (ask view k) (fun z => (z.1.1.answerRow (Fin.castLE z.1.2.isLt.le z.2)).length) := by
    have h := (hR.order (i := fun z : Index k => Fin.castLE z.1.2.isLt.le z.2)
      (ask_inner view k)).size
    refine h.congr fun z => ?_
    simp [answerRow, order]
  have hOffset : N view (fun z => ((List.ofFn z.1.answerRow).take z.2.val).flatten.length) := by
    refine (N.sum (ask_inner received agents) (fun z j =>
      (z.1.answerRow (Fin.castLE z.2.isLt.le j)).length) hEarlierLen).congr fun z => ?_
    exact (flatPrefix_length z.1.answerRow z.2).symm
  have hPick := ask_outer view jCount
  have hAnswers := (received_answers.pull Sigma.fst he).pull Sigma.fst hPick
  have hIndex := ((N.const 1).add (hOffset.pull Sigma.fst hPick)).add (ask_inner view jCount)
  change W view (fun z => tab fun j : Fin (jCount z) =>
    ratBits (z.1.s.rawInstance.v z.2 (((z.1.order z.2).take (j.val + 1)).toFinset)))
  refine W.table hLen _ ((hAnswers.field hIndex).congr fun z => ?_)
  simpa [answers, answerRow, List.get_eq_getElem] using
    flatRow_field z.1.1.answerRow (ratBits (z.1.1.s.rawInstance.v z.1.1.baseAgent ∅))
      z.1.2 ⟨z.2.val, by simp [answerRow, jCount]⟩

-- uses: supportFinish_exact
private theorem weights_read {finish : Word → Word} (hFinish : finish ∈ FP)
    (hExact : ∀ (x : SupportedRoundTask) (i : Agent x.s), finish (pack [x.supportInput i, pack (x.answerRow i)]) =
      tab (fun g : Good x.s => ratBits ((x.s.valuation i).supportWeights (x.order i) g))) :
    W received (fun x => tab fun i : Agent x.s => tab fun g : Good x.s =>
      ratBits ((x.s.valuation i).supportWeights (x.order i) g)) := by
  let r := reader received_input
  have hs := padded_support_read received_input
  have harg := hs.pair answer_rows_read
  refine W.table r.src.agents _ ?_
  refine (W.pull (show W (fun w : Word => w) finish from
    ⟨finish, hFinish, fun _ => rfl⟩) _ harg).congr fun z => ?_
  exact hExact z.1 z.2

private theorem postprocessing {finish : Word → Word} (hFinish : finish ∈ FP)
    (hExact : ∀ (x : SupportedRoundTask) (i : Agent x.s), finish (pack [x.supportInput i, pack (x.answerRow i)]) =
      tab (fun g : Good x.s => ratBits ((x.s.valuation i).supportWeights (x.order i) g))) :
    ∃ o : ∀ x : SupportedRoundTask, RoundOutput x.s (x.t + 1),
      W received (fun x => (o x).word) ∧
      ∀ x, Augment.Owners x.old ∪ x.exchange.active ⊆ Augment.Owners (o x).small ∧
        Augment.Owners x.s.projection.M \ x.exchange.active ⊆ Augment.Owners (o x).big ∧
        x.s.nu - (x.exchange.active ∩ x.s.projection.R).card ≤
          2 * ((Augment.Owners (o x).big ∩ x.s.projection.R) \ x.exchange.active).card := by
  let r := reader received_input
  exact r.output (fun x => x.valid) (fun x => x.rounds) (r.encode_roundInstance (weights_read hFinish hExact))

end SupportedRoundTask

-- uses: queryBatch supportPackets_exact supportFinish_exact supportedRound_coverage
theorem supportedRound :
    ∃ (P : OracleProgram) (C d : ℕ),
      ∀ (s : SMExchangeInput) (old : Alloc s.projection.I) (t : ℕ) (e : SMExchange s),
      RoundInput s old t → t + 1 ≤ 4 * roundsLog s.projection.I.n →
      ∃ a : RoundOutput s (t + 1),
        Augment.Owners old ∪ e.active ⊆ Augment.Owners a.small ∧
        Augment.Owners s.projection.M \ e.active ⊆ Augment.Owners a.big ∧
        s.nu - (e.active ∩ s.projection.R).card ≤
          2 * ((Augment.Owners a.big ∩ s.projection.R) \ e.active).card ∧
        let w := pack [s.word, out s.projection.I old, natBits (t + 1), e.word]
        StageRuns P s.rawInstance w a.word (2 * s.projection.I.n * s.projection.I.m)
          (wordBudget C d s.projection.I.n s.projection.I.m s.bits w.length) := by
  have hPrep := SupportedRoundTask.preparation supportPackets_fp
    (fun x i => supportPackets_exact x.s.rawInstance i x.s.target (x.order i))
  obtain ⟨o, hPost, hCover⟩ :=
    SupportedRoundTask.postprocessing supportFinish_fp
      (fun x i => supportFinish_exact x.s.rawInstance i x.s.target (x.order i) x.s.target_pos)
  obtain ⟨P, C, d, hP⟩ := compileRoundBatch
    (oracle := fun x : SupportedRoundTask => valueOracle x.s.rawInstance)
    SupportedRoundTask.input_size SupportedRoundTask.answer_size hPrep hPost
    (fun x => by simp [SupportedRoundTask.packets]) SupportedRoundTask.legal
  refine ⟨P, C, d, fun s old t e h ht => ?_⟩
  let x : SupportedRoundTask := ⟨s, old, t, e, h, ht⟩
  obtain ⟨hSmall, hBig, hCount⟩ := hCover x
  exact ⟨o x, hSmall, hBig, hCount, x.packets.length, x.count_le, hP x⟩

end SantaClaus.Submodular
