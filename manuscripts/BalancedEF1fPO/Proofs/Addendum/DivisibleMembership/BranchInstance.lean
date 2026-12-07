import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.SquareUpdateWords
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.ClipBranch
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.MapModulus

/-! The assignment-map branches as one ordinary rational LP. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership.BranchInstance

open SquareUpdateWords
open Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding

abbrev variableCount (N : ℕ) := stateDimension N + N * N
abbrev regionCount (N : ℕ) := stateDimension N * 2 + (N * N) * 3

def forState {N : ℕ} (i : StateCoordinate N) : Fin (variableCount N) :=
  (stateCode N i).castAdd (N * N)

def forEnvy {N : ℕ} (i j : Fin N) : Fin (variableCount N) :=
  (finProdFinEquiv (i, j)).natAdd (stateDimension N)

def projection {n : ℕ} (j : Fin n) : RationalAffine n :=
  ⟨fun i => if i = j then 1 else 0, 0⟩

def plus {n : ℕ} (u v : RationalAffine n) : RationalAffine n :=
  ⟨fun i => u.coefficient i + v.coefficient i, u.constant + v.constant⟩

def minus {n : ℕ} (u v : RationalAffine n) : RationalAffine n := plus u v.neg

def scale {n : ℕ} (t : ℚ) (u : RationalAffine n) : RationalAffine n :=
  ⟨fun i => t * u.coefficient i, t * u.constant⟩

def sumForms {n k : ℕ} (u : Fin k → RationalAffine n) : RationalAffine n :=
  ⟨fun i => ∑ j, (u j).coefficient i, ∑ j, (u j).constant⟩

def alloc {N : ℕ} (i g : Fin N) : RationalAffine (variableCount N) := projection (forState (.inl (i,g)))
def row {N : ℕ} (i : Fin N) : RationalAffine (variableCount N) := projection (forState (.inr (.inl i)))
def col {N : ℕ} (g : Fin N) : RationalAffine (variableCount N) := projection (forState (.inr (.inr (.inl g))))
def weight {N : ℕ} (i : Fin N) : RationalAffine (variableCount N) := projection (forState (.inr (.inr (.inr i))))
def arc {N : ℕ} (i j : Fin N) : RationalAffine (variableCount N) := projection (forEnvy i j)

def envyRaw {N : ℕ} (v : Fin N → Fin N → ℚ) (i j : Fin N) :
    RationalAffine (variableCount N) :=
  sumForms (fun g => scale (v i g) (minus (alloc j g) (alloc i g)))

def raw {N : ℕ} (v : Fin N → Fin N → ℚ) (P : ℚ) :
    StateCoordinate N → RationalAffine (variableCount N)
  | .inl (i, g) =>
    (minus (minus (plus (alloc i g) (scale (v i g) (weight i))) (row i)) (col g)).shift (2 * P)
  | .inr (.inl i) => (plus (row i) (sumForms (alloc i))).shift (-1)
  | .inr (.inr (.inl g)) => (plus (col g) (sumForms (fun i => alloc i g))).shift (-1)
  | .inr (.inr (.inr i)) =>
    minus (plus (weight i) (sumForms (arc i))) (sumForms (fun j => arc j i))

def low {N : ℕ} (δ : ℚ) : StateCoordinate N → ℚ
  | .inr (.inr (.inr _)) => δ
  | _ => 0

def high {N : ℕ} (P : ℚ) : StateCoordinate N → ℚ
  | .inl _ => 2
  | .inr (.inr (.inr _)) => 1
  | _ => 2 * P

def shiftedState {N : ℕ} (a : PacketData N) : StateCoordinate N → ℚ
  | .inr (.inl i) => a.ξ i + a.P
  | .inr (.inr (.inl g)) => a.p g + a.P
  | i => a.coord i

def pack {N : ℕ} (a : PacketData N) : Fin (variableCount N) → ℚ :=
  Fin.addCases (shiftedState a ∘ (stateCode N).symm) (fun t =>
    let (i, j) := finProdFinEquiv.symm t
    max 0 ((∑ g, a.x j g * a.v i g) - ∑ g, a.x i g * a.v i g))

def chosen {N : ℕ} (a : PacketData N) (i : StateCoordinate N) : ClipBranch :=
  chooseClipBranch (low a.δ i) (high a.P i) ((raw a.v a.P i).eval (pack a))

def regionCode (N : ℕ) :
    ((Fin (stateDimension N) × Fin 2) ⊕ (Fin (N * N) × Fin 3)) ≃
      Fin (regionCount N) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def envyRows {N : ℕ} (a : PacketData N) (i j : Fin N) : Fin 3 → RationalAffine (variableCount N) :=
  let e := envyRaw a.v i j
  let isPositive := 0 ≤ e.eval (pack a)
  let sign := if isPositive then e.neg else e
  let equality := minus (arc i j) (if isPositive then e else .literal (variableCount N) 0)
  fun r => if r = 0 then sign else if r = 1 then equality else equality.neg

def region {N : ℕ} (a : PacketData N) (k : Fin (regionCount N)) : RationalAffine (variableCount N) :=
  match (regionCode N).symm k with
  | .inl (i, row) =>
    let j := (stateCode N).symm i
    branchRegion (chosen a j) (low a.δ j) (high a.P j) (raw a.v a.P j) row
  | .inr (edge, row) => envyRows a edge.divNat edge.modNat row

def residual {N : ℕ} (a : PacketData N)
    (i : Fin (stateDimension N)) : RationalAffine (variableCount N) :=
  let j := (stateCode N).symm i
  minus (projection (forState j)) (branchValue (chosen a j) (low a.δ j) (high a.P j) (raw a.v a.P j))

def program {N : ℕ} (a : PacketData N) := nearProgram (region a) (residual a)

noncomputable def unpack {N : ℕ} (P : ℝ) (u : Fin (variableCount N) → ℝ) : State N where
  allocation i g := u (forState (.inl (i,g)))
  rowPrice i := u (forState (.inr (.inl i))) - P
  columnPrice g := u (forState (.inr (.inr (.inl g)))) - P
  weight i := u (forState (.inr (.inr (.inr i))))

@[simp] private theorem eval_var {n : ℕ} (j : Fin n) (u : Fin n → ℝ) :
    (projection j).evalReal u = u j := by
  simp [projection, RationalAffine.evalReal, apply_ite, ite_mul]

@[simp] private theorem eval_add {n : ℕ} (f g : RationalAffine n) (u : Fin n → ℝ) :
    (plus f g).evalReal u = f.evalReal u + g.evalReal u := by
  simp only [plus, RationalAffine.evalReal, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

@[simp] private theorem eval_sub {n : ℕ} (f g : RationalAffine n) (u : Fin n → ℝ) :
    (minus f g).evalReal u = f.evalReal u - g.evalReal u := by
  simp [minus, sub_eq_add_neg]

@[simp] private theorem eval_scale {n : ℕ} (t : ℚ) (f : RationalAffine n) (u : Fin n → ℝ) :
    (scale t f).evalReal u = (t : ℝ) * f.evalReal u := by
  simp [scale, RationalAffine.evalReal, Finset.mul_sum, mul_add, mul_assoc]

@[simp] private theorem eval_sum {n k : ℕ} (f : Fin k → RationalAffine n) (u : Fin n → ℝ) :
    (sumForms f).evalReal u = ∑ i, (f i).evalReal u := by
  simp only [sumForms, RationalAffine.evalReal, Rat.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

private theorem eval_cast {n : ℕ} (f : RationalAffine n) (u : Fin n → ℚ) :
    (f.eval u : ℝ) = f.evalReal (realVector u) := by
  simp [RationalAffine.eval, RationalAffine.evalReal, realVector]

private def shiftPrice {N : ℕ} (P : ℝ) : StateCoordinate N → ℝ
  | .inr (.inl _) | .inr (.inr (.inl _)) => P
  | _ => 0

private theorem state_value {N : ℕ} (P : ℝ) (u : Fin (variableCount N) → ℝ)
    (j : StateCoordinate N) :
    u (forState j) = coordinateValue (unpack P u) j + shiftPrice P j := by
  rcases j with ⟨i,g⟩ | (i | (g | i)) <;> simp [coordinateValue, unpack, shiftPrice]

private theorem low_shift {N : ℕ} (δ P : ℚ) (j : StateCoordinate N) :
    (low δ j : ℝ) = coordinateLow δ P j + shiftPrice P j := by
  rcases j with ⟨i,g⟩ | (i | (g | i)) <;> simp [low, coordinateLow, shiftPrice]

private theorem high_shift {N : ℕ} (P : ℚ) (j : StateCoordinate N) :
    (high P j : ℝ) = coordinateHigh P j + shiftPrice P j := by
  rcases j with ⟨i,g⟩ | (i | (g | i)) <;> simp [high, coordinateHigh, shiftPrice, two_mul]

private theorem clip_shift (lo hi x t : ℝ) :
    clip (lo + t) (hi + t) (x + t) = clip lo hi x + t := by
  simp [clip, max_add_add_right, min_add_add_right]

private theorem low_le_high {N : ℕ} (a : PacketData N) (hδ : a.δ ≤ 1) (hP : 0 ≤ a.P)
    (j : StateCoordinate N) : low a.δ j ≤ high a.P j := by
  rcases j with ⟨i,g⟩ | (i | (g | i)) <;> simp [low, high, hδ, hP]

private theorem eval_envy {N : ℕ} (v : Fin N → Fin N → ℚ) (P : ℝ)
    (u : Fin (variableCount N) → ℝ) (i j : Fin N) :
    (envyRaw v i j).evalReal u = Hardness.crossValue (fun i g => (v i g : ℝ))
      (unpack P u).allocation i j -
        Hardness.crossValue (fun i g => (v i g : ℝ)) (unpack P u).allocation i i := by
  simp only [envyRaw, eval_sum, eval_scale, eval_sub, alloc, eval_var, unpack, Hardness.crossValue,
    mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem eval_clip_update {N : ℕ} (a : PacketData N) (u : Fin (variableCount N) → ℝ)
    (hArc : ∀ i j, u (forEnvy i j) =
      envyFlow (fun i g => (a.v i g : ℝ)) (unpack a.P u).allocation i j)
    (j : StateCoordinate N) :
    clip (low a.δ j : ℝ) (high a.P j : ℝ) ((raw a.v a.P j).evalReal u) =
      coordinateValue (update (fun i g => (a.v i g : ℝ)) a.δ a.P (unpack a.P u)) j
        + shiftPrice a.P j := by
  rw [low_shift a.δ a.P, high_shift]
  rcases j with ⟨i,g⟩ | (i | (g | i))
  · simp [coordinateLow, coordinateHigh, raw, alloc, row, col, weight,
      coordinateValue, update, unpack, shiftPrice]
    congr 1
    ring
  · simp only [coordinateLow, coordinateHigh, raw, eval_add, eval_sum, eval_var, row, alloc,
      RationalAffine.evalReal_shift, Rat.cast_neg, Rat.cast_one, coordinateValue, update,
      unpack, shiftPrice]
    rw [← clip_shift]
    congr 1
    ring
  · simp only [coordinateLow, coordinateHigh, raw, eval_add, eval_sum, eval_var, col, alloc,
      RationalAffine.evalReal_shift, Rat.cast_neg, Rat.cast_one, coordinateValue, update,
      unpack, shiftPrice]
    rw [← clip_shift]
    congr 1
    ring
  · simp [coordinateLow, coordinateHigh, raw, arc, weight, hArc, coordinateValue, update,
      envyUpdate, unpack, shiftPrice]

private theorem arc_of_region {N : ℕ} (a : PacketData N) (u : Fin (variableCount N) → ℝ)
    (hregion : ∀ i, (region a i).evalReal u ≤ 0) (i j : Fin N) :
    u (forEnvy i j) = envyFlow (fun i g => (a.v i g : ℝ)) (unpack a.P u).allocation i j := by
  let t : Fin (N * N) := finProdFinEquiv (i, j)
  have hd : t.divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
  have hm : t.modNat = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))
  have rows (r : Fin 3) : (envyRows a i j r).evalReal u ≤ 0 := by
    simpa [region, hd, hm] using hregion (regionCode N (.inr (t,r)))
  let e := envyRaw a.v i j
  have hval := eval_envy a.v (a.P : ℝ) u i j
  change e.evalReal u = _ at hval
  unfold envyFlow
  rw [← hval]
  have h0 := rows 0
  have h1 := rows 1
  have h2 := rows 2
  by_cases h : 0 ≤ e.eval (pack a)
  · have hs : 0 ≤ e.evalReal u := by
      simpa [envyRows, ← show e = envyRaw a.v i j from rfl, h, neg_nonpos] using h0
    rw [max_eq_right hs]
    simp [envyRows, ← show e = envyRaw a.v i j from rfl, h, arc] at h1 h2
    linarith
  · have hs : e.evalReal u ≤ 0 := by
      simpa [envyRows, ← show e = envyRaw a.v i j from rfl, h] using h0
    rw [max_eq_left hs]
    simp [envyRows, ← show e = envyRaw a.v i j from rfl, h, arc] at h1 h2
    linarith

theorem packed_branch_feasible {N : ℕ} (a : PacketData N) (hδ : 0 ≤ a.δ)
    (hbox : coordinatesInBox (a.δ : ℝ) (a.P : ℝ) a.toState)
    (η : ℚ) (hη : 0 ≤ η)
    (hclose : CoordinateClose (coordinateValue
      (update (fun i g => (a.v i g : ℝ)) (a.δ : ℝ) (a.P : ℝ) a.toState))
      (coordinateValue a.toState) η) :
    (∀ i, 0 ≤ pack a i) ∧ (∀ i, (region a i).eval (pack a) ≤ 0) ∧
      ∀ i, |(residual a i).eval (pack a)| ≤ η := by
  let u := realVector (pack a)
  have onState (j : StateCoordinate N) : u (forState j) = shiftedState a j := by
    simp [u, forState, pack, realVector]
  have onEnvy (i j : Fin N) :
      u (forEnvy i j) = envyFlow (fun i g => (a.v i g : ℝ)) a.toState.allocation i j := by
    have hd : (finProdFinEquiv (i,j)).divNat = i :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
    have hm : (finProdFinEquiv (i,j)).modNat = j :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))
    simp [u, realVector, forEnvy, pack, envyFlow, Hardness.crossValue, PacketData.toState, hd, hm]
  have hu : unpack a.P u = a.toState := by
    have h (t : State N) : stateOfCoordinates (coordinateValue t) = t := by cases t; rfl
    rw [← h (unpack a.P u), ← h a.toState]
    congr 1
    funext j
    have hj := onState j
    rcases j with ⟨i,g⟩ | (i | (g | i)) <;>
      simp [shiftedState, PacketData.coord, coordinateValue, unpack, PacketData.toState] at hj ⊢ <;> linarith
  have nonneg : ∀ k, 0 ≤ u k := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · obtain ⟨j, rfl⟩ := (stateCode N).surjective j
      change 0 ≤ u (forState j)
      rw [onState]
      have h := (hbox j).1
      rcases j with ⟨i,g⟩ | (i | (g | i)) <;>
        simp [coordinateLow, coordinateValue, PacketData.toState, shiftedState, PacketData.coord] at h ⊢
      all_goals
        have hδ' : (0 : ℝ) ≤ (a.δ : ℝ) := by exact_mod_cast hδ
        linarith
    · obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective j
      change 0 ≤ u (forEnvy i j)
      rw [onEnvy, envyFlow]
      exact le_max_left _ _
  have arcReal (i j : Fin N) :
      u (forEnvy i j) = envyFlow (fun i g => (a.v i g : ℝ)) (unpack a.P u).allocation i j := by
    rw [hu, onEnvy]
  have envy_reg (i j : Fin N) (r : Fin 3) : (envyRows a i j r).evalReal u ≤ 0 := by
    let e := envyRaw a.v i j
    have hE := eval_envy a.v a.P u i j
    have he : u (forEnvy i j) = max 0 (e.evalReal u) := by
      rw [arcReal, envyFlow, ← hE]
    have hcast : (e.eval (pack a) : ℝ) = e.evalReal u := eval_cast _ _
    by_cases hp : 0 ≤ e.eval (pack a)
    · have hp' : 0 ≤ e.evalReal u := by rw [← hcast]; exact_mod_cast hp
      have hA := he.trans (max_eq_right hp')
      fin_cases r <;> simp [envyRows, ← show e = envyRaw a.v i j from rfl, hp, arc, hA, hp']
    · have hp' : e.evalReal u ≤ 0 := by rw [← hcast]; exact_mod_cast (le_of_not_ge hp)
      have hA := he.trans (max_eq_left hp')
      fin_cases r <;> simp [envyRows, ← show e = envyRaw a.v i j from rfl, hp, arc, hA, hp']
  have clip_reg (j : StateCoordinate N) (r : Fin 2) :
      (branchRegion (chosen a j) (low a.δ j) (high a.P j) (raw a.v a.P j) r).evalReal u ≤ 0 := by
    rw [← eval_cast]
    exact_mod_cast chooseClipBranch_in_region (low a.δ j) (high a.P j) (raw a.v a.P j) (pack a) r
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h := nonneg i
    change (0 : ℝ) ≤ (pack a i : ℝ) at h
    exact_mod_cast h
  · have h : (region a i).evalReal u ≤ 0 := by
      obtain ⟨r, rfl⟩ := (regionCode N).surjective i
      rcases r with ⟨i,r⟩ | ⟨e,r⟩
      · simpa [region] using clip_reg ((stateCode N).symm i) r
      · simpa [region] using envy_reg e.divNat e.modNat r
    rw [← eval_cast] at h
    exact_mod_cast h
  · obtain ⟨j, rfl⟩ := (stateCode N).surjective i
    have hWidth : low a.δ j ≤ high a.P j := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [low_shift a.δ a.P j, high_shift a.P j]
      exact add_le_add_left ((hbox j).1.trans (hbox j).2) _
    have hy := branchValue_eq_clip (low a.δ j) (high a.P j) hWidth
      (raw a.v a.P j) (chosen a j) u (clip_reg j)
    have hval : (residual a (stateCode N j)).evalReal u =
        coordinateValue a.toState j -
          coordinateValue (update (fun i g => (a.v i g : ℝ)) a.δ a.P a.toState) j := by
      simp only [residual, Equiv.symm_apply_apply, eval_sub, eval_var]
      rw [hy, eval_clip_update a u arcReal j, state_value a.P u j, hu]
      ring
    have hh := hclose j
    rw [abs_sub_comm] at hh
    rw [← hval, ← eval_cast] at hh
    exact_mod_cast hh

theorem branch_zero_projects {N : ℕ} (a : PacketData N) (hδ : a.δ ≤ 1) (hP : 0 ≤ a.P)
    (u : Fin (variableCount N) → ℝ)
    (hregion : ∀ i, (region a i).evalReal u ≤ 0)
    (hres : ∀ i, (residual a i).evalReal u = 0) :
    update (fun i g => (a.v i g : ℝ)) (a.δ : ℝ) (a.P : ℝ) (unpack a.P u) =
      unpack a.P u := by
  let s := unpack a.P u
  let updated := update (fun i g => (a.v i g : ℝ)) a.δ a.P s
  have hArc (i j : Fin N) := arc_of_region a u hregion i j
  have agree (j : StateCoordinate N) : coordinateValue updated j = coordinateValue s j := by
    have hClip (i : Fin 2) :
        (branchRegion (chosen a j) (low a.δ j) (high a.P j) (raw a.v a.P j) i).evalReal u ≤ 0 := by
      simpa [region] using hregion (regionCode N (.inl (stateCode N j, i)))
    have hValue := branchValue_eq_clip (low a.δ j) (high a.P j) (low_le_high a hδ hP j)
      (raw a.v a.P j) (chosen a j) u hClip
    have hEq := hres (stateCode N j)
    simp only [residual, Equiv.symm_apply_apply, eval_sub, eval_var] at hEq
    rw [hValue, eval_clip_update a u hArc j, state_value a.P u j] at hEq
    change coordinateValue s j + shiftPrice a.P j -
      (coordinateValue updated j + shiftPrice a.P j) = 0 at hEq
    linarith only [hEq]
  have hstate (t : State N) : stateOfCoordinates (coordinateValue t) = t := by cases t; rfl
  have he := congrArg stateOfCoordinates (funext agree)
  simpa only [hstate] using he

end FairDivision.FE.MixedManna.DivisibleMembership.BranchInstance
