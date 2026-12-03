import EF1FPO.StronglyPolynomial.DecisionSetupRAM
import EF1FPO.StronglyPolynomial.RivalLevelsRAMSpec
import Mathlib.Logic.Equiv.Fin.Basic

/-! Positive rational primitives in row order: two clip cells, `(own,good,rival)`
gains, and optional unit padding. The roster is independent of every trial. -/
set_option autoImplicit false
namespace EF1FPO.V5DecisionInputsRAM

open OAI.Optimization.LinearProgramming.RAM
open OAI.Optimization.LinearProgramming.RAM.Callable
open V5DecisionAlgorithm (Input factors factors_pos log_factor)
open V5DecisionSystem (Primitive trueCost)
open V5DecisionSetupRAM (GainPorts gainFragment gain_run gain_width)
open V5RamSize

abbrev Mem := Memory ℚ
variable {I : Instance}

abbrev Triple (I : Instance) := I.Agent × I.Good × I.Agent
def dim (I : Instance) (pad : ℕ) : ℕ := 2 + (I.n * (I.m * I.n) + pad)
abbrev Slot (I : Instance) (pad : ℕ) := Fin (dim I pad)

private def radix (I : Instance) : Triple I ≃ Fin (I.n * (I.m * I.n)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private def slots (I : Instance) (pad : ℕ) : (Fin 2 ⊕ (Triple I ⊕ Fin pad)) ≃ Slot I pad :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (radix I) (Equiv.refl _)).trans
    finSumFinEquiv)).trans finSumFinEquiv

def index (pad : ℕ) : Primitive I → Slot I pad
  | .ceiling => slots I pad (.inl 0)
  | .floor => slots I pad (.inl 1)
  | .gain a j g => slots I pad (.inr (.inl (a, g, j)))

def padding (I : Instance) (pad : ℕ) (k : Fin pad) : Slot I pad :=
  slots I pad (.inr (.inr k))

def name (pad : ℕ) (k : Slot I pad) : Option (Primitive I) :=
  match (slots I pad).symm k with
  | .inl c => if c = 0 then some .ceiling else some .floor
  | .inr (.inl (a, g, j)) => some (.gain a j g)
  | .inr (.inr _) => none

@[simp] theorem name_index (pad : ℕ) (k : Primitive I) : name pad (index pad k) = some k := by
  cases k <;> simp [name, index]

@[simp] theorem name_padding (pad : ℕ) (k : Fin pad) : name pad (padding I pad k) = none := by
  simp [name, padding]

/-- Within a fixed own-agent slice this uses the rival service order `g*n+j`.
The grid service may reuse the index, not the normalized rational value. -/
theorem gain_index (pad : ℕ) (a j : I.Agent) (g : I.Good) :
    (index pad (.gain a j g)).val = 2 + (a.val * (I.m * I.n) + (g.val * I.n + j.val)) := by
  change 2 + ((j.val + I.n * g.val) + (I.m * I.n) * a.val) = _
  ac_rfl

theorem index_injective (pad : ℕ) : Function.Injective (index (I := I) pad) := by
  intro p q he
  exact Option.some.inj (by simpa only [name_index] using congrArg (name pad) he)

/-- Grid gain keys share the address order; grid level keys have no decision slot.
The grid's powered gain is not the rational normalization stored here. -/
def gridGainSlot (pad : ℕ) : V5Grid.Solver.Primitive I → Option (Slot I pad)
  | .inl _ => none
  | .inr (a, j, g) => some (index pad (.gain a j g))

theorem grid_gain_slot (pad : ℕ) (a j : I.Agent) (g : I.Good) :
    gridGainSlot pad (V5Grid.Solver.Primitive.gain I a j g) = some (index pad (.gain a j g)) := rfl

theorem rival_entry (m : Mem) (h : m.index 62 = I.n) (g : I.Good) (j : I.Agent) :
    V5RivalLevelsRAM.entry m (g.val * m.index 62 + j.val) =
      m.index 60 + 6 * (g.val * I.n + j.val) := by
  rw [V5RivalLevelsRAM.entry, h]

def value (d : Input I) (pad : ℕ) (k : Slot I pad) : ℚ :=
  ((name pad k).map (factors d)).getD 1

theorem value_pos (d : Input I) (pad : ℕ) (k : Slot I pad) : 0 < value d pad k := by
  unfold value
  cases name pad k with
  | none => exact zero_lt_one
  | some p => exact factors_pos d p

structure Layout where
  rhoBase : ℕ
  valBase : ℕ
  floorReg : ℕ
  zeroReg : ℕ
  outBase : ℕ
  num : ℕ
  den : ℕ

def Layout.rho (L : Layout) (a : ℕ) : ℕ := L.rhoBase + a
def Layout.val (L : Layout) (m a g : ℕ) : ℕ := L.valBase + a*m+g
def Layout.out (L : Layout) (k : ℕ) : ℕ := L.outBase+k

def Writes (L : Layout) (D : ℕ) (r : ℕ) : Prop :=
  r = L.den ∨ r = L.num ∨ L.outBase ≤ r ∧ r < L.out D

def ports {pad : ℕ} (L : Layout) (k : Slot I pad) (a j : I.Agent) (g : I.Good) : GainPorts :=
  ⟨L.rho a.val, L.val I.m a.val g.val, L.rho j.val, L.val I.m j.val g.val, L.den, L.num, L.out k.val⟩

structure Placement (L : Layout) (I : Instance) (pad : ℕ) : Prop where
  den_num : L.den ≠ L.num
  scratch : ∀ k : Slot I pad, L.out k.val ≠ L.den ∧ L.out k.val ≠ L.num
  rho : ∀ a : I.Agent, ¬Writes L (dim I pad) (L.rho a.val)
  val : ∀ (a : I.Agent) (g : I.Good), ¬Writes L (dim I pad) (L.val I.m a.val g.val)
  floor : ¬Writes L (dim I pad) L.floorReg
  zero : ¬Writes L (dim I pad) L.zeroReg

structure Ready (L : Layout) (d : Input I) (m : Mem) : Prop where
  rho : ∀ a : I.Agent, m.data (L.rho a.val) = d.rho a
  val : ∀ (a : I.Agent) (g : I.Good), m.data (L.val I.m a.val g.val) = I.v a g
  floor : m.data L.floorReg = factors d .floor
  zero : m.data L.zeroReg = 0

structure Arithmetic (P : ℚ → Prop) (d : Input I) : Prop where
  one : P 1
  product : ∀ (a : I.Agent) (g : I.Good), P (d.rho a * I.v a g)
  ratio : ∀ (a j : I.Agent) (g : I.Good),
    P (d.rho j * I.v j g / (d.rho a * I.v a g))

def slotBlock (L : Layout) (pad : ℕ) (k : Slot I pad) : Fragment :=
  let one := Fragment.ofBlock (.op (.const (L.out k.val) 1))
  match name pad k with
  | none | some .ceiling => one
  | some .floor => .ofBlock (.op (.copy (L.out k.val) L.floorReg))
  | some (.gain a j g) =>
    .branch (.scalarLT L.zeroReg (L.val I.m a.val g.val))
      (.branch (.scalarLT L.zeroReg (L.val I.m j.val g.val))
        (gainFragment (ports L k a j g)) one) one

private def walk (L : Layout) (pad : ℕ) : List (Slot I pad) → Fragment
  | [] => .ofBlock .skip
  | k :: ks => .seq (slotBlock L pad k) (walk L pad ks)

def fragment (L : Layout) (I : Instance) (pad : ℕ) : Fragment :=
  walk L pad (List.finRange (dim I pad))

def count (I : Instance) (pad : ℕ) : ℕ := 9 * dim I pad

instance slot_fixedAccess (L : Layout) (pad : ℕ) (k : Slot I pad) :
    (slotBlock L pad k).FixedAccess := by
  unfold slotBlock
  cases name pad k with
  | none => infer_instance
  | some p => cases p <;> infer_instance

private instance walk_fixedAccess (L : Layout) (pad : ℕ) (ks : List (Slot I pad)) :
    (walk L pad ks).FixedAccess := by
  induction ks with
  | nil => change (Fragment.ofBlock .skip).FixedAccess; infer_instance
  | cons k ks ih =>
    let _ := ih
    change (Fragment.seq (slotBlock L pad k) (walk L pad ks)).FixedAccess
    infer_instance

instance fragment_fixedAccess (L : Layout) (I : Instance) (pad : ℕ) :
    (fragment L I pad).FixedAccess := by unfold fragment; infer_instance

private theorem slot_size (L : Layout) (pad : ℕ) (k : Slot I pad) : (slotBlock L pad k).size ≤ 9 := by
  unfold slotBlock
  cases name pad k with
  | none => exact (by decide : 1 ≤ 9)
  | some p =>
    cases p with
    | floor | ceiling => exact (by decide : 1 ≤ 9)
    | gain a j g => exact le_rfl

theorem code_size (L : Layout) (I : Instance) (pad : ℕ) : (fragment L I pad).size ≤ count I pad := by
  have h (xs : List (Slot I pad)) : (walk L pad xs).size ≤ 9 * xs.length := by
    induction xs with
    | nil => exact le_rfl
    | cons k xs ih =>
      change (slotBlock L pad k).size + (walk L pad xs).size ≤ 9 * (xs.length + 1)
      have hk := slot_size L pad k
      omega
  simpa [fragment, count] using h (List.finRange (dim I pad))

private theorem put_safe {P : ℚ → Prop} {m : Mem} (hm : ∀ j, P (m.data j))
    (r : ℕ) {x : ℚ} (hx : P x) : ∀ j, P ((m.putData r x).data j) := by
  intro j
  by_cases h : j = r
  · subst j; simpa using hx
  · rw [Memory.putData_ne _ h]; exact hm j

private theorem out_in (L : Layout) {pad : ℕ} (k : Slot I pad) :
    Writes L (dim I pad) (L.out k.val) := by
  exact Or.inr (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.isLt _⟩)

private theorem gain_value (d : Input I) (ρ : ∀ a : I.Agent, 0 < d.rho a)
    (a j : I.Agent) (g : I.Good) : factors d (.gain a j g) =
      if 0 < I.v a g ∧ 0 < I.v j g then d.rho j * I.v j g / (d.rho a * I.v a g) else 1 := by
  change (if 0 < d.rho j * I.v j g / (d.rho a * I.v a g) then d.rho j * I.v j g / (d.rho a * I.v a g) else 1) = _
  by_cases ha : 0 < I.v a g
  · by_cases hj : 0 < I.v j g
    · simp [ha, hj, div_pos (mul_pos (ρ j) hj) (mul_pos (ρ a) ha)]
    · have hz := le_antisymm (le_of_not_gt hj) (I.nonneg j g)
      simp [hz]
  · have hz := le_antisymm (le_of_not_gt ha) (I.nonneg a g)
    simp [hz]

private theorem slot_run (L : Layout) (pad : ℕ) (k : Slot I pad) (d : Input I)
    (ρ : ∀ a : I.Agent, 0 < d.rho a) (place : Placement L I pad) (P : ℚ → Prop)
    (m : Mem) (r : Ready L d m) (hm : ∀ a, P (m.data a)) (A : Arithmetic P d) :
    ∃ t, (slotBlock L pad k).Run P m 9 t ∧ t.data (L.out k.val) = value d pad k ∧
      t.index = m.index ∧ (∀ a, a ≠ L.out k.val → a ≠ L.num → a ≠ L.den → t.data a = m.data a) := by
  let o := L.out k.val
  let s := m.putData o 1
  let one := Fragment.ofBlock (.op (.const o 1))
  have eOne : one.Run P m 1 s :=
    .ofBlock (Block.Eval.op_const m o 1 hm (put_safe hm o A.one))
  have oneOut : s.data o = 1 := by simp [s]
  have oneFrame (a : ℕ) (ha : a ≠ o) : s.data a = m.data a := by simp [s, ha]
  cases hname : name pad k with
  | none =>
    refine ⟨s, ?_, ?_, rfl, fun a ha _ _ => oneFrame a ha⟩
    · simpa [slotBlock, hname, o, one] using eOne.mono (show 1 ≤ 9 by decide)
    · simpa [value, hname, o] using oneOut
  | some p =>
    cases p with
    | ceiling =>
      refine ⟨s, ?_, ?_, rfl, fun a ha _ _ => oneFrame a ha⟩
      · simpa [slotBlock, hname, o, one] using eOne.mono (show 1 ≤ 9 by decide)
      · simpa [value, hname, factors, o] using oneOut
    | floor =>
      let t := m.putData o (m.data L.floorReg)
      have ht := Block.Eval.op_copy (safe := fun u : Mem => ∀ j, P (u.data j)) m o L.floorReg hm (put_safe hm o (hm L.floorReg))
      refine ⟨t, ?_, ?_, rfl, fun a ha _ _ => ?_⟩
      · simpa [slotBlock, hname, o] using (Fragment.Run.ofBlock ht).mono (show 1 ≤ 9 by decide)
      · simp [t, o, value, hname, r.floor]
      · simp [t, o, ha]
    | gain a j g =>
      let pa := L.val I.m a.val g.val
      let pj := L.val I.m j.val g.val
      let qa := Cond.scalarLT L.zeroReg pa
      let qj := Cond.scalarLT L.zeroReg pj
      let G := ports L k a j g
      have guardA : qa.test m = decide (0 < I.v a g) := by
        simp only [qa, pa, Cond.test, r.zero, r.val]
      have guardJ : qj.test m = decide (0 < I.v j g) := by
        simp only [qj, pj, Cond.test, r.zero, r.val]
      have code : slotBlock L pad k = Fragment.branch qa
          (.branch qj (gainFragment G) one) one := by simp [slotBlock, hname, qa, qj, pa, pj, G, one, o]
      have out : value d pad k =
          if 0 < I.v a g ∧ 0 < I.v j g then d.rho j * I.v j g / (d.rho a * I.v a g) else 1 := by
        simpa [value, hname] using gain_value d ρ a j g
      by_cases ha : 0 < I.v a g
      · have hga : qa.test m = true := by simp [guardA, ha]
        by_cases hj : 0 < I.v j g
        · have hgj : qj.test m = true := by simp [guardJ, hj]
          have hAlias : G.SafeAlias := by
            refine ⟨?_, ?_, place.den_num⟩
            · exact fun he => place.rho j (Or.inl he)
            · exact fun he => place.val j g (Or.inl he)
          have hd : G.denoteDen m = d.rho a * I.v a g := by simp [G, ports, GainPorts.denoteDen, r.rho, r.val]
          have hn : G.denoteNum m = d.rho j * I.v j g := by simp [G, ports, GainPorts.denoteNum, r.rho, r.val]
          have hpos : 0 < G.denoteDen m := hd.symm ▸ mul_pos (ρ a) ha
          obtain ⟨u, hu, hv, hi, hf⟩ := gain_run G hAlias P m hm hpos
            (hd.symm ▸ A.product a g) (hn.symm ▸ A.product j g) (by rw [hd, hn]; exact A.ratio a j g)
          have run := Fragment.Run.branchTrue hga (Fragment.Run.branchTrue hgj hu one) one
          refine ⟨u, ?_, ?_, hi, hf⟩
          · rw [code]; exact run.mono (by decide)
          · rw [hd, hn] at hv
            simpa [out, ha, hj, G, ports] using hv
        · have hgj : qj.test m = false := by simp [guardJ, hj]
          have run := Fragment.Run.branchTrue hga (Fragment.Run.branchFalse hgj (gainFragment G) eOne) one
          refine ⟨s, ?_, ?_, rfl, fun b hb _ _ => oneFrame b hb⟩
          · rw [code]; exact run.mono (by decide)
          · simpa [out, hj, o] using oneOut
      · have hga : qa.test m = false := by simp [guardA, ha]
        have run := Fragment.Run.branchFalse hga (.branch qj (gainFragment G) one) eOne
        refine ⟨s, ?_, ?_, rfl, fun b hb _ _ => oneFrame b hb⟩
        · rw [code]; exact run.mono (by decide)
        · simpa [out, ha, o] using oneOut

private theorem walk_run (L : Layout) (pad : ℕ) (d : Input I)
    (ρ : ∀ a : I.Agent, 0 < d.rho a) (place : Placement L I pad) (P : ℚ → Prop)
    (A : Arithmetic P d) (ks : List (Slot I pad)) (m : Mem) (r : Ready L d m)
    (hm : ∀ a, P (m.data a)) :
    ∃ t, (walk L pad ks).Run P m (9 * ks.length) t ∧
      (∀ k ∈ ks, t.data (L.out k.val) = value d pad k) ∧ t.index = m.index ∧
      (∀ a, a ≠ L.den → a ≠ L.num → (∀ k ∈ ks, a ≠ L.out k.val) → t.data a = m.data a) := by
  induction ks generalizing m with
  | nil => exact ⟨m, .ofBlock (.skip hm), by simp, rfl, fun _ _ _ _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨u, hu, hv, hi, hf⟩ := slot_run L pad k d ρ place P m r hm A
    have keep (a : ℕ) (ha : ¬Writes L (dim I pad) a) : u.data a = m.data a :=
      hf a (fun h => ha (h ▸ out_in L k)) (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inl h))
    have r' : Ready L d u := ⟨fun a => (keep _ (place.rho a)).trans (r.rho a),
      fun a g => (keep _ (place.val a g)).trans (r.val a g),
      (keep _ place.floor).trans r.floor, (keep _ place.zero).trans r.zero⟩
    obtain ⟨t, ht, hval, hidx, hframe⟩ := ih u r' hu.safe_end
    refine ⟨t, ?_, ?_, hidx.trans hi, ?_⟩
    · rw [walk, List.length_cons, Nat.mul_succ, Nat.add_comm (9 * ks.length) 9]
      exact hu.seq ht
    · intro p hp
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        by_cases hk : k ∈ ks
        · exact hval k hk
        · have distinct (j : Slot I pad) (hj : j ∈ ks) : L.out k.val ≠ L.out j.val := by
            intro he
            have he' : k = j := Fin.eq_of_val_eq (Nat.add_left_cancel he)
            exact hk (he'.symm ▸ hj)
          exact (hframe _ (place.scratch k).1 (place.scratch k).2 distinct).trans hv
      · exact hval p hp
    · intro b hd hn hb
      exact (hframe b hd hn (fun j hj => hb j (List.mem_cons_of_mem _ hj))).trans
        (hf b (hb k List.mem_cons_self) hn hd)

structure Loaded (L : Layout) (pad : ℕ) (d : Input I) (m : Mem) : Prop where
  read : ∀ k : Slot I pad, m.data (L.out k.val) = value d pad k

theorem roster_run (L : Layout) (pad : ℕ) (d : Input I)
    (ρ : ∀ a : I.Agent, 0 < d.rho a) (place : Placement L I pad) (P : ℚ → Prop)
    (A : Arithmetic P d) (m : Mem) (r : Ready L d m) (hm : ∀ a, P (m.data a)) :
    ∃ t, (fragment L I pad).Run P m (count I pad) t ∧ Loaded L pad d t ∧
      t.index = m.index ∧ (∀ a, ¬Writes L (dim I pad) a → t.data a = m.data a) := by
  obtain ⟨t, ht, hv, hi, hf⟩ := walk_run L pad d ρ place P A (List.finRange (dim I pad)) m r hm
  refine ⟨t, by simpa [fragment, count] using ht, ⟨fun k => hv k (by simp)⟩, hi, ?_⟩
  intro a ha
  exact hf a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h)))
    (fun k _ h => ha (h ▸ out_in L k))

/-- Every physical cell is positive, and every actual primitive gets the
identical named logarithmic cost used by the structural model at all trials. -/
theorem roster_costs (L : Layout) (pad : ℕ) (d : Input I) (f : V5Localize.Factors I)
    (matchFactors : d.Matches f) (m : Mem) (h : Loaded L pad d m) :
    (∀ k : Slot I pad, 0 < m.data (L.out k.val)) ∧
      (∀ p : Primitive I, Real.log (m.data (L.out (index pad p).val) : ℝ) = trueCost f p) ∧
      ∀ k : Fin pad, m.data (L.out (padding I pad k).val) = 1 := by
  refine ⟨fun k => (h.read k).symm ▸ value_pos d pad k, ?_, ?_⟩
  · intro p
    simpa [h.read (index pad p), value] using log_factor matchFactors p
  · intro k
    simp [h.read (padding I pad k), value]

/-- Only the active bundles can vary across trials, not the interpreted roster. -/
theorem trial_eval (L : Layout) (pad : ℕ) (d : Input I) (f : V5Localize.Factors I)
    (matchFactors : d.Matches f) (m : Mem) (h : Loaded L pad d m) (t : ℝ)
    (x : I.Weights) (a : I.Agent) :
    (V5DecisionSystem.decisionSystem f t).eval
        (fun p => Real.log (m.data (L.out (index pad p).val) : ℝ)) x a =
      (V5DecisionSystem.decisionSystem f t).eval (trueCost f) x a := by
  rw [show (fun p : Primitive I => Real.log (m.data (L.out (index pad p).val) : ℝ)) = trueCost f from
    funext (roster_costs L pad d f matchFactors m h).2.1]

/-- A common input height bounds the two products and every quotient; floor
and existing cells are covered separately by the caller's scalar envelope. -/
def width (H : ℕ) : ℕ := 3 + 8 * H

theorem arithmetic_width (d : Input I) {H : ℕ} (hρ : ∀ a, Height H (d.rho a))
    (hv : ∀ a g, Height H (I.v a g)) : Arithmetic (fun q => ratBits q ≤ width H) d := by
  have hone := (show Height 0 (1 : ℚ) by unfold Height; decide).ratBits
  refine ⟨hone.trans (by unfold width; omega), ?_, ?_⟩
  · intro a g
    exact ((hρ a).mul (hv a g)).ratBits.trans (by unfold width; omega)
  · intro a j g
    exact (((hρ j).mul (hv j g)).div ((hρ a).mul (hv a g))).ratBits.trans (by unfold width; omega)

end EF1FPO.V5DecisionInputsRAM
