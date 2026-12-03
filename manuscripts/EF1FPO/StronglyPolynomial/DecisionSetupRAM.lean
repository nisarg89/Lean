import EF1FPO.StronglyPolynomial.DecisionRAM
import EF1FPO.StronglyPolynomial.CeilingSize

/-! Trial-independent scalar setup for the native fixed decision. The positive
power is accumulated by one multiply per agent; the index bank is untouched. -/

set_option autoImplicit false
namespace EF1FPO.V5DecisionSetupRAM

open OAI.Optimization.LinearProgramming.RAM
open OAI.Optimization.LinearProgramming.RAM.Callable
open V5RamSize

abbrev Mem := Memory ℚ
abbrev Layout := V5DecisionRAM.Layout

def phiSlot : ℕ := 6

def psiSlot (L : Layout) (n : ℕ) : ℕ := L.cell n
def floorSlot (L : Layout) (n : ℕ) : ℕ := L.cell n + 1
def workSlot (L : Layout) (n : ℕ) : ℕ := L.cell n + 2
def oneSlot (L : Layout) (n : ℕ) : ℕ := L.cell n + 3

def Writes (L : Layout) (n : ℕ) (r : ℕ) : Prop :=
  r = L.thresh ∨ r = psiSlot L n ∨ r = floorSlot L n ∨
    r = workSlot L n ∨ r = oneSlot L n

def basis (φ : ℚ) : ℚ := max 2 (φ ^ 2)

def acceptance (n : ℕ) (φ : ℚ) : ℚ := (basis φ ^ n)⁻¹

def floorValue (n : ℕ) (φ : ℚ) : ℚ := (basis φ ^ (2 * n))⁻¹

private theorem basis_pos (φ : ℚ) : 0 < basis φ :=
  (by norm_num : (0 : ℚ) < 2).trans_le (le_max_left _ _)

private theorem acceptance_sq (n : ℕ) (φ : ℚ) :
    acceptance n φ * acceptance n φ = floorValue n φ := by
  simp only [acceptance, floorValue, two_mul, pow_add, mul_inv]

private def init (L : Layout) (n : ℕ) : Block :=
  .seq (.op (.mul (psiSlot L n) phiSlot phiSlot))
    (.seq (.op (.const (workSlot L n) 2))
      (.seq (.branch (.scalarLT (psiSlot L n) (workSlot L n))
        (.op (.copy (psiSlot L n) (workSlot L n))) .skip)
        (.seq (.op (.const (oneSlot L n) 1)) (.op (.const (workSlot L n) 1)))))

private def powers (L : Layout) (n : ℕ) : ℕ → Block
  | 0 => .skip
  | k + 1 => .seq (.op (.mul (workSlot L n) (workSlot L n) (psiSlot L n))) (powers L n k)

private def finish (L : Layout) (n : ℕ) : Block :=
  .seq (.op (.div L.thresh (oneSlot L n) (workSlot L n)))
    (.op (.mul (floorSlot L n) L.thresh L.thresh))

def block (L : Layout) (n : ℕ) : Block := .seq (init L n) (.seq (powers L n n) (finish L n))
def fragment (L : Layout) (n : ℕ) : Fragment := .ofBlock (block L n)
def count (n : ℕ) : ℕ := n + 9

instance fragment_fixedAccess (L : Layout) (n : ℕ) : (fragment L n).FixedAccess := by
  unfold fragment
  infer_instance

theorem code_size (L : Layout) (n : ℕ) : (fragment L n).size = count n := by
  have hp (k : ℕ) : (powers L n k).size = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [powers, Block.size, ih, Nat.add_comm]
  change (block L n).size = _
  simp [block, init, finish, Block.size, hp, count, Nat.add_assoc, Nat.add_comm]

/-- All setup registers are below the end of the four-cell window after the
solver's `n` products. The threshold is the existing decision ABI cell. -/
theorem writes_window (L : Layout) (n r : ℕ) (h : Writes L n r) :
    L.thresh ≤ r ∧ r < L.cell n + 4 ∧ (r = L.thresh ∨ L.cell n ≤ r) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp [psiSlot, floorSlot, workSlot, oneSlot, V5DecisionRAM.Layout.cell,
      V5DecisionRAM.Layout.products, V5DecisionRAM.Layout.thresh] <;> omega

structure Arithmetic (P : ℚ → Prop) (n : ℕ) (φ : ℚ) : Prop where
  one : P 1
  two : P 2
  square : P (φ * φ)
  powers : ∀ k ≤ n, P (basis φ ^ k)
  accept : P (acceptance n φ)
  floor : P (floorValue n φ)
  psi : P (basis φ)

private abbrev Safe (P : ℚ → Prop) (m : Mem) := ∀ a, P (m.data a)

private theorem put_safe {P : ℚ → Prop} {m : Mem} (hm : Safe P m) (d : ℕ) {x : ℚ}
    (hx : P x) : Safe P (m.putData d x) := by
  intro j
  by_cases hj : j = d
  · subst j; simpa using hx
  · rw [Memory.putData_ne _ hj]; exact hm j

private theorem init_run (L : Layout) (n : ℕ) (P : ℚ → Prop) (m : Mem)
    (hm : Safe P m) (A : Arithmetic P n (m.data phiSlot)) :
    ∃ s k, k ≤ 7 ∧ Block.Eval (Safe P) (init L n) m k s ∧
      s.data (psiSlot L n) = basis (m.data phiSlot) ∧ s.data (workSlot L n) = 1 ∧
      s.data (oneSlot L n) = 1 ∧ s.index = m.index ∧
      (∀ a, ¬Writes L n a → s.data a = m.data a) := by
  let ψ := psiSlot L n
  let w := workSlot L n
  let o := oneSlot L n
  have hψw : ψ ≠ w := by unfold ψ w psiSlot workSlot; omega
  have hψo : ψ ≠ o := by unfold ψ o psiSlot oneSlot; omega
  have how : o ≠ w := by unfold o w oneSlot workSlot; omega
  let φ := m.data phiSlot
  let a := m.putData ψ (φ * φ)
  let b := a.putData w 2
  have ha := put_safe hm ψ A.square
  have hb := put_safe ha w A.two
  have ea : Block.Eval (Safe P) (.op (.mul ψ phiSlot phiSlot)) m 1 a :=
    Block.Eval.op_mul m _ _ _ hm ha
  have eb : Block.Eval (Safe P) (.op (.const w 2)) a 1 b := Block.Eval.op_const a _ _ ha hb
  have bψ : b.data ψ = φ * φ := by simp [b, a, hψw]
  have bw : b.data w = 2 := by simp [b]
  obtain ⟨c, k, hk, ec, hcψ, hci, hcd⟩ : ∃ c k, k ≤ 3 ∧
      Block.Eval (Safe P) (.branch (.scalarLT ψ w) (.op (.copy ψ w)) .skip) b k c ∧
      c.data ψ = basis φ ∧ c.index = m.index ∧ (∀ i, ¬Writes L n i → c.data i = m.data i) := by
    have hbase (i : ℕ) (hi : ¬Writes L n i) : i ≠ ψ ∧ i ≠ w :=
      ⟨fun h => hi (Or.inr (Or.inl h)), fun h => hi (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
    by_cases h : φ * φ < 2
    · have test : (Cond.scalarLT ψ w).test b = true := by simp [Cond.test, bψ, bw, h]
      have hp : Safe P (b.putData ψ (b.data w)) := put_safe hb ψ (hb w)
      refine ⟨_, 3, le_rfl, .branchTrue test (Block.Eval.op_copy b _ _ hb hp), ?_, rfl, ?_⟩
      · simp [bw, basis, pow_two, max_eq_left h.le]
      · intro i hi
        obtain ⟨hiψ, hiw⟩ := hbase i hi
        simp [b, a, hiψ, hiw]
    · have test : (Cond.scalarLT ψ w).test b = false := by simp [Cond.test, bψ, bw, h]
      refine ⟨b, 1, by decide, .branchFalse test (.skip hb), ?_, rfl, ?_⟩
      · simp [bψ, basis, pow_two, max_eq_right (le_of_not_gt h)]
      · intro i hi
        obtain ⟨hiψ, hiw⟩ := hbase i hi
        simp [b, a, hiψ, hiw]
  let d := c.putData o 1
  let s := d.putData w 1
  have hd := put_safe ec.safe_end o A.one
  have hs := put_safe hd w A.one
  have ed := Block.Eval.op_const c o 1 ec.safe_end hd
  have es := Block.Eval.op_const d w 1 hd hs
  refine ⟨s, 1 + (1 + (k + (1 + 1))), by omega, ea.seq (eb.seq (ec.seq (ed.seq es))),
    ?_, ?_, ?_, hci, ?_⟩
  · change s.data ψ = basis φ
    simpa [s, d, hψw, hψo] using hcψ
  · change s.data w = 1
    simp [s]
  · change s.data o = 1
    simp [s, d, how]
  · intro i hi
    have hiw : i ≠ w := fun h => hi (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hio : i ≠ o := fun h => hi (Or.inr (Or.inr (Or.inr (Or.inr h))))
    simpa [s, d, hiw, hio] using hcd i hi

private theorem powers_run (L : Layout) (n : ℕ) (P : ℚ → Prop) (ψ : ℚ)
    (b k : ℕ) (m : Mem) (hm : Safe P m) (hp : m.data (psiSlot L n) = ψ)
    (hw : m.data (workSlot L n) = ψ ^ b) (bound : ∀ j ≤ b + k, P (ψ ^ j)) :
    ∃ t, Block.Eval (Safe P) (powers L n k) m k t ∧
      t.data (workSlot L n) = ψ ^ (b + k) ∧ t.index = m.index ∧
      (∀ j, j ≠ workSlot L n → t.data j = m.data j) := by
  induction k generalizing b m with
  | zero => exact ⟨m, .skip hm, by simpa using hw, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    let w := workSlot L n
    let s := m.putData w (m.data w * m.data (psiSlot L n))
    have hws : s.data w = ψ ^ (b + 1) := by simp [s, w, hw, hp, pow_succ]
    have hsafe : P (m.data w * m.data (psiSlot L n)) := by
      change P (m.data (workSlot L n) * m.data (psiSlot L n))
      rw [hw, hp, ← pow_succ]
      exact bound (b + 1) (by omega)
    have hs : Safe P s := put_safe hm w hsafe
    have e := Block.Eval.op_mul m w w (psiSlot L n) hm hs
    have hne : psiSlot L n ≠ w := by unfold psiSlot w workSlot; omega
    have hψ : s.data (psiSlot L n) = ψ := by simp [s, hne, hp]
    obtain ⟨t, et, ht, hi, hf⟩ := ih (b + 1) s hs hψ hws (fun j hj => bound j (by omega))
    refine ⟨t, ?_, ?_, hi, ?_⟩
    · simpa [powers, w, Nat.add_comm] using e.seq et
    · simpa only [show b + 1 + k = b + (k + 1) by omega] using ht
    · intro j hj
      simpa [s, w, hj] using hf j hj

/-- Native setup from the entry Φ value, with one nonzero division and an exact
caller-visible frame. The fixed threshold can be reused for all trial roots. -/
theorem setup_run (L : Layout) (n : ℕ) (P : ℚ → Prop) (m : Mem)
    (hm : ∀ a, P (m.data a)) (A : Arithmetic P n (m.data phiSlot)) :
    ∃ t, (fragment L n).Run P m (count n) t ∧
      t.data (psiSlot L n) = basis (m.data phiSlot) ∧
      t.data (floorSlot L n) = floorValue n (m.data phiSlot) ∧
      t.data L.thresh = acceptance n (m.data phiSlot) ∧
      0 < t.data (workSlot L n) ∧ t.index = m.index ∧
      (∀ a, ¬Writes L n a → t.data a = m.data a) := by
  obtain ⟨s, k, hk, es, hψ, hw, ho, hi, hf⟩ := init_run L n P m hm A
  obtain ⟨u, eu, hu, hui, huf⟩ := powers_run L n P _ 0 n s es.safe_end hψ
    (by simpa using hw) (by simpa using A.powers)
  have hψu : u.data (psiSlot L n) = basis (m.data phiSlot) :=
    (huf _ (by unfold psiSlot workSlot; omega)).trans hψ
  have hou : u.data (oneSlot L n) = 1 := (huf _ (by unfold oneSlot workSlot; omega)).trans ho
  have hpos : 0 < u.data (workSlot L n) := by
    rw [hu, Nat.zero_add]; exact pow_pos (basis_pos _) _
  have hq : u.data (oneSlot L n) / u.data (workSlot L n) = acceptance n (m.data phiSlot) := by
    simp [hou, hu, acceptance, one_div]
  let v := u.putData L.thresh (u.data (oneSlot L n) / u.data (workSlot L n))
  have hv : Safe P v := put_safe eu.safe_end L.thresh (hq.symm ▸ A.accept)
  have ev := Block.Eval.op_div u L.thresh (oneSlot L n) (workSlot L n) hpos.ne' eu.safe_end hv
  have hvt : v.data L.thresh = acceptance n (m.data phiSlot) := by simp [v, hq]
  have hz : v.data L.thresh * v.data L.thresh = floorValue n (m.data phiSlot) := by
    rw [hvt, acceptance_sq]
  let z := v.putData (floorSlot L n) (v.data L.thresh * v.data L.thresh)
  have ez := Block.Eval.op_mul v (floorSlot L n) L.thresh L.thresh hv
    (put_safe hv _ (by rw [hz]; exact A.floor))
  have htf : L.thresh ≠ floorSlot L n := by
    unfold floorSlot V5DecisionRAM.Layout.cell V5DecisionRAM.Layout.products V5DecisionRAM.Layout.thresh
    omega
  have htψ : psiSlot L n ≠ L.thresh := by
    unfold psiSlot V5DecisionRAM.Layout.cell V5DecisionRAM.Layout.products V5DecisionRAM.Layout.thresh
    omega
  have hwth : workSlot L n ≠ L.thresh := by
    unfold workSlot V5DecisionRAM.Layout.cell V5DecisionRAM.Layout.products V5DecisionRAM.Layout.thresh
    omega
  have hψf : psiSlot L n ≠ floorSlot L n := by unfold psiSlot floorSlot; omega
  have hwf : workSlot L n ≠ floorSlot L n := by unfold workSlot floorSlot; omega
  refine ⟨z, (Fragment.Run.ofBlock (es.seq (eu.seq (ev.seq ez)))).mono (by unfold count; omega),
    ?_, by simp [z, hz], ?_, ?_, hui.trans hi, ?_⟩
  · simpa [z, v, htψ, hψf] using hψu
  · simpa [z, htf] using hvt
  · simpa [z, v, hwth, hwf] using hpos
  · intro j hj
    have h1 : j ≠ L.thresh := fun h => hj (Or.inl h)
    have h2 : j ≠ floorSlot L n := fun h => hj (Or.inr (Or.inr (Or.inl h)))
    have h3 : j ≠ workSlot L n := fun h => hj (Or.inr (Or.inr (Or.inr (Or.inl h))))
    simpa [z, v, h1, h2] using (huf j h3).trans (hf j hj)

/-- Reduced rational width covering the square, every prefix power, the inverse,
and its final square. The formula also covers dimension zero. -/
def heightBudget (H n : ℕ) : ℕ := max 1 (2 * H) * max 1 (2 * n)
def width (H n : ℕ) : ℕ := 3 + 2 * heightBudget H n

theorem arithmetic_width {H n : ℕ} {φ : ℚ} (hφ : Height H φ) :
    Arithmetic (fun q => ratBits q ≤ width H n) n φ := by
  let B := max 1 (2 * H)
  have hB : 1 ≤ B := le_max_left _ _
  have h2 : 2 * H ≤ B := le_max_right _ _
  have hN : 1 ≤ max 1 (2 * n) := le_max_left _ _
  have hb : B ≤ heightBudget H n := by
    exact (Nat.mul_one B).symm.le.trans (Nat.mul_le_mul_left B hN)
  have one : Height B 1 := (show Height 0 1 by unfold Height; decide).mono (Nat.zero_le _)
  have two : Height B 2 := (show Height 1 2 by unfold Height; decide).mono hB
  have sq : Height B (φ * φ) := (hφ.mul hφ).mono (by omega)
  have hψ : Height B (basis φ) := by
    unfold basis
    rcases le_total (2 : ℚ) (φ ^ 2) with h | h
    · rw [max_eq_right h, pow_two]; exact sq
    · rw [max_eq_left h]; exact two
  have hp (k : ℕ) (hk : k ≤ 2 * n) : Height (heightBudget H n) (basis φ ^ k) :=
    (hψ.pow k).mono (Nat.mul_le_mul_left B (hk.trans (le_max_right _ _)))
  exact ⟨(one.mono hb).ratBits, (two.mono hb).ratBits, (sq.mono hb).ratBits,
    fun k hk => (hp k (by omega)).ratBits, (hp n (by omega)).inv.ratBits,
    (hp (2 * n) le_rfl).inv.ratBits, (hψ.mono hb).ratBits⟩

theorem width_le_ceiling (n D : ℕ) (hn : n ≤ D) (hD : 0 < D) :
    width (3 * D ^ 2) n ≤ V5CeilingSize.size D := by
  have hd2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
  have hd5 : 1 ≤ D ^ 5 := Nat.one_le_pow _ _ hD
  have ha : max 1 (2 * (3 * D ^ 2)) ≤ 6 * D ^ 2 := max_le (by omega) (by omega)
  have hb : max 1 (2 * n) ≤ 2 * D := max_le (by omega) (by omega)
  have hp : heightBudget (3 * D ^ 2) n ≤ 12 * D ^ 3 := by
    unfold heightBudget
    calc
      _ ≤ (6 * D ^ 2) * (2 * D) := Nat.mul_le_mul ha hb
      _ = _ := by ring
  have h35 : D ^ 3 ≤ D ^ 5 := Nat.pow_le_pow_right hD (by decide)
  unfold width V5CeilingSize.size
  omega

/-- Specialization to the ceiling pass's Φ slot and the decision callback's
threshold/floor. Positive power safety is charged to the audited ceiling width. -/
theorem ceiling_setup {I : Instance} (L : Layout) (f : V5Forest.Factors I)
    (D : ℕ) (hD : 0 < D) (hn : I.n ≤ D) (m : Mem) (hplace : phiSlot < L.thresh)
    (hφ : m.data phiSlot = f.phi) (height : Height (3 * D ^ 2) f.phi)
    (hm : ∀ a, ratBits (m.data a) ≤ V5CeilingSize.size D) :
    ∃ t, (fragment L I.n).Run (fun q => ratBits q ≤ V5CeilingSize.size D) m (count I.n) t ∧
      t.data phiSlot = f.phi ∧ t.data (psiSlot L I.n) = V5CeilingSize.psi f ∧
      t.data (floorSlot L I.n) = V5CeilingSize.decisionFloor f ∧
      t.data L.thresh = V5DecisionAlgorithm.threshold (⟨f.rho, f.phi⟩ : V5DecisionAlgorithm.Input I) ∧
      t.index = m.index ∧ (∀ a, ¬Writes L I.n a → t.data a = m.data a) := by
  have hb := width_le_ceiling I.n D hn hD
  have A := arithmetic_width (n := I.n) height
  have A' : Arithmetic (fun q => ratBits q ≤ V5CeilingSize.size D) I.n (m.data phiSlot) := by
    rw [hφ]
    exact ⟨A.one.trans hb, A.two.trans hb, A.square.trans hb, fun k hk => (A.powers k hk).trans hb,
      A.accept.trans hb, A.floor.trans hb, A.psi.trans hb⟩
  obtain ⟨t, ht, hψ, hz, ha, _, hidx, hf⟩ := setup_run L I.n _ m hm A'
  have hread : ¬Writes L I.n phiSlot := fun h => (not_le_of_gt hplace) (writes_window _ _ _ h).1
  refine ⟨t, ht, (hf _ hread).trans hφ, ?_, ?_, ?_, hidx, hf⟩
  · simpa only [hφ, basis, V5CeilingSize.psi] using hψ
  · simpa only [hφ, floorValue, basis, V5CeilingSize.decisionFloor, V5CeilingSize.psi] using hz
  · simpa only [hφ, acceptance, basis, V5DecisionAlgorithm.threshold, V5DecisionAlgorithm.base] using ha


/-- Registers already loaded by the native row service for one usable rival. -/
structure GainPorts where
  ownScale : ℕ
  ownValue : ℕ
  rivalScale : ℕ
  rivalValue : ℕ
  denominator : ℕ
  numerator : ℕ
  result : ℕ

structure GainPorts.SafeAlias (A : GainPorts) : Prop where
  scale : A.rivalScale ≠ A.denominator
  value : A.rivalValue ≠ A.denominator
  divide : A.denominator ≠ A.numerator

def GainPorts.denoteDen (A : GainPorts) (m : Mem) : ℚ := m.data A.ownScale * m.data A.ownValue
def GainPorts.denoteNum (A : GainPorts) (m : Mem) : ℚ := m.data A.rivalScale * m.data A.rivalValue

def gainBlock (A : GainPorts) : Block :=
  .seq (.op (.mul A.denominator A.ownScale A.ownValue))
    (.seq (.op (.mul A.numerator A.rivalScale A.rivalValue))
      (.op (.div A.result A.numerator A.denominator)))

def gainFragment (A : GainPorts) : Fragment := .ofBlock (gainBlock A)

instance gain_fixedAccess (A : GainPorts) : (gainFragment A).FixedAccess := by
  unfold gainFragment
  infer_instance

/-- Only usable gains enter this routine. The row service may leave unused
primitive names at its existing unit default without performing a division. -/
theorem gain_run (A : GainPorts) (hAlias : A.SafeAlias) (P : ℚ → Prop) (m : Mem)
    (hm : ∀ j, P (m.data j)) (hdiv : 0 < A.denoteDen m)
    (hden : P (A.denoteDen m)) (hnum : P (A.denoteNum m))
    (hq : P (A.denoteNum m / A.denoteDen m)) :
    ∃ t, (gainFragment A).Run P m 3 t ∧ t.data A.result = A.denoteNum m / A.denoteDen m ∧
      t.index = m.index ∧ (∀ j, j ≠ A.result → j ≠ A.numerator → j ≠ A.denominator →
        t.data j = m.data j) := by
  let s := m.putData A.denominator (A.denoteDen m)
  have hs := put_safe hm A.denominator hden
  have es : Block.Eval (Safe P) (.op (.mul A.denominator A.ownScale A.ownValue)) m 1 s :=
    Block.Eval.op_mul m _ _ _ hm hs
  have hn : s.data A.rivalScale * s.data A.rivalValue = A.denoteNum m := by
    simp [s, hAlias.scale, hAlias.value, GainPorts.denoteNum]
  let u := s.putData A.numerator (s.data A.rivalScale * s.data A.rivalValue)
  have hu : Safe P u := put_safe hs A.numerator (hn.symm ▸ hnum)
  have eu := Block.Eval.op_mul s A.numerator A.rivalScale A.rivalValue hs hu
  have ud : u.data A.denominator = A.denoteDen m := by simp [u, s, hAlias.divide]
  have un : u.data A.numerator = A.denoteNum m := by simp [u, hn]
  have uq : u.data A.numerator / u.data A.denominator = A.denoteNum m / A.denoteDen m := by
    rw [un, ud]
  have ez := Block.Eval.op_div u A.result A.numerator A.denominator (by rw [ud]; exact hdiv.ne') hu
    (put_safe hu _ (by rw [uq]; exact hq))
  refine ⟨_, Fragment.Run.ofBlock (es.seq (eu.seq ez)), by simp [uq], rfl, ?_⟩
  intro j hj hnj hdj
  simp [u, s, hj, hnj, hdj]

/-- With both valuations positive, the audited size model and the executable
primitive table agree with the three-instruction gain numerator/denominator. -/
theorem gain_primitive {I : Instance} (f : V5Forest.Factors I) (i j : I.Agent) (g : I.Good)
    (hi : 0 < I.v i g) (hj : 0 < I.v j g) :
    V5DecisionAlgorithm.factors (⟨f.rho, f.phi⟩ : V5DecisionAlgorithm.Input I)
      (.gain i j g) = V5CeilingSize.decisionGain f i j g := by
  have hp : 0 < f.rho j * I.v j g / (f.rho i * I.v i g) :=
    div_pos (mul_pos (f.rho_pos _) hj) (mul_pos (f.rho_pos _) hi)
  change (if 0 < f.rho j * I.v j g / (f.rho i * I.v i g) then _ else 1) = _
  exact ite_eq_left hp

/-- The load/guard-free gain path needs only the products and their quotient. -/
theorem gain_width (A : GainPorts) (m : Mem) {H : ℕ}
    (hρi : Height H (m.data A.ownScale)) (hvi : Height H (m.data A.ownValue))
    (hρj : Height H (m.data A.rivalScale)) (hvj : Height H (m.data A.rivalValue)) :
    ratBits (A.denoteDen m) ≤ 3 + 8 * H ∧ ratBits (A.denoteNum m) ≤ 3 + 8 * H ∧
      ratBits (A.denoteNum m / A.denoteDen m) ≤ 3 + 8 * H := by
  have hden : Height (H + H) (A.denoteDen m) := hρi.mul hvi
  have hnum : Height (H + H) (A.denoteNum m) := hρj.mul hvj
  have hq := (hnum.div hden).ratBits
  exact ⟨hden.ratBits.trans (by omega), hnum.ratBits.trans (by omega), hq.trans (by omega)⟩

end EF1FPO.V5DecisionSetupRAM
