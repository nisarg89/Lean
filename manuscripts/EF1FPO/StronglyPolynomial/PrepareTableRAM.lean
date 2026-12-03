import EF1FPO.StronglyPolynomial.PrepareRosterRAM
import EF1FPO.StronglyPolynomial.ScalarEnvelope

/-! Build the immutable and working preparation tables from the scaled table,
ordered roster, and already computed reciprocal perturbation (scalar 16).
The scalar cursor seeks each original key without treating a rational as an
address. On each positive retained valuation, the fragment doubles its running
bump before applying the factor, so the first exponent is one. Both table
copies are contiguous; the working base at index 11 and descriptors 6, 8 and
28 match the ceiling entry convention. -/

set_option autoImplicit false

namespace EF1FPO.V5PrepareTableRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5RamSize

abbrev Mem := Memory ℚ
abbrev Safe := V5ScalarEnvelope.Safe
abbrev Table := V5Preparation.Table

def ports (weight : ℕ → ℕ) : V5ProducerScale.Ports := ⟨41, 42, 38, 43, 44, weight⟩

def rank {I : Instance} (Q : Preparation I true) (j : ℕ) : ℕ :=
  (Q.positiveEntries.filter fun p => p.1.val * Q.keptCount + p.2.val < j).card

def scratch (q : ℕ) : Prop := q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 ∨ q = 28 ∨
  q = 32 ∨ q = 36 ∨ q = 40

def frameIndex (q : ℕ) : Prop := q ≠ 6 ∧ q ≠ 8 ∧ q ≠ 28 ∧ q ≠ 36 ∧ q ≠ 41 ∧
  q ≠ 42 ∧ q ≠ 44 ∧ (q < 45 ∨ 53 < q)

def Layout (s : Mem) (n m k : ℕ) : Prop :=
  41 ≤ s.index 31 ∧ V5RowsRAM.addr 6 m n 0 ≤ s.index 31 ∧
  s.index 31 + k ≤ s.index 43 ∧ s.index 43 + n * (k + n) ≤ s.index 11

def Entry {n m : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (s : Mem) : Prop :=
  s.index 30 = n ∧ s.index 4 = m ∧ s.index 38 = Q.keptCount ∧ Layout s n m Q.keptCount ∧
  (∀ i g, s.data (V5RowsRAM.addr 6 m i.val g.val) = (V5Preparation.integerValue a b i g : ℚ)) ∧
  (∀ (j : Fin Q.keptCount), s.data (s.index 31 + j.val) = ((Q.keptGood j).val : ℚ)) ∧
  s.data 16 = Q.perturbation

def Output {I : Instance} (Q : Preparation I true) (s t : Mem) : Prop :=
  (∀ weight, (V5ProducerScale.representation (ports weight)).prepared Q t) ∧
  t.index 6 = Q.prepared.m ∧ t.index 8 = Q.prepared.n ∧
  t.index 28 = Q.prepared.n * Q.prepared.m ∧ t.index 49 = Q.positiveEntries.card ∧
  (∀ q, frameIndex q → t.index q = s.index q) ∧
  ∀ q, ¬ scratch q → (q < s.index 43 ∨ s.index 43 + Q.prepared.n * Q.prepared.m ≤ q) →
    (q < s.index 11 ∨ s.index 11 + Q.prepared.n * Q.prepared.m ≤ q) → t.data q = s.data q

def skipCell : Block := Block.straight
  [.add 28 28 4, .incr 45 45, .incr 36 36, .incr 36 36, .incr 36 36, .incr 36 36]

def writePair : Block := Block.straight
  [.store 51 12, .store 52 12, .incr 51 51, .incr 52 52, .incr 28 28]

def bump : Block := .branch (.scalarLT 0 12)
  (Block.straight [.add 8 8 8, .add 36 4 8, .mul 12 12 36, .incr 49 49]) .skip

def keptCell : Block := .seq (.op (.load 32 46)) <| .seq (.loop (.scalarLT 28 32) skipCell) <|
  .seq (.op (.load 12 36)) <| .seq bump <| .seq writePair (.op (.incr 46 46))

def auxCell : Block := .seq
  (.branch (.addrLT 50 48) (.op (.copy 12 0))
    (.branch (.addrLT 48 50) (.op (.copy 12 0)) (.op (.copy 12 40)))) writePair

def row : Block := .seq (Block.straight [.copy 28 0, .addrConst 45 0, .addrCopy 46 31]) <|
  .seq (.forRange 47 38 keptCell) <| .seq (.forRange 48 30 auxCell)
  (.loop (.addrLT 45 4) skipCell)

def setup : Block := .seq (Block.straight
  [.const 0 0, .const 4 1, .copy 8 16, .const 40 (1 / 4),
   .addrCopy 6 38, .addrCopy 8 30, .addrConst 28 0, .addrConst 36 6,
   .addrCopy 41 30, .addrCopy 42 4, .addrCopy 44 31, .addrConst 49 0,
   .addrCopy 51 43, .addrCopy 52 11]) (.forRange 53 30 (.op (.incr 6 6)))

def block : Block := .seq setup (.forRange 50 30 row)
def fragment : Fragment := .ofBlock block

def cost (n m k : ℕ) : ℕ := 30 + 4*n + n * (20 + k * (20 + 8*m) + 20*n + 8*m)

def Room {I : Instance} (Q : Preparation I true) (W : ℕ) : Prop :=
  RAM.ratBits 0 ≤ W ∧ RAM.ratBits 1 ≤ W ∧ RAM.ratBits (1/4) ≤ W ∧
  (∀ j ≤ I.m, RAM.ratBits (j : ℚ) ≤ W) ∧
  (∀ j ≤ Q.positiveEntries.card, RAM.ratBits ((2 : ℚ)^j * Q.perturbation) ≤ W ∧
    RAM.ratBits (1 + (2 : ℚ)^j * Q.perturbation) ≤ W) ∧
  ∀ i g, RAM.ratBits (Q.prepared.v i g) ≤ W

instance : fragment.FixedAccess := by
  unfold fragment
  infer_instance

private theorem offset_lt {n k : ℕ} (p q : Fin n × Fin k) :
    p.1.val * k + p.2.val < q.1.val * k + q.2.val ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  by_cases e : p.1 = q.1
  · rw [show p.1.val = q.1.val from congrArg Fin.val e]
    simp only [e, lt_self_iff_false, true_and, false_or, Nat.add_lt_add_iff_left]
    rfl
  · rcases lt_or_gt_of_ne e with h | h
    · have hp := Nat.mul_le_mul_right k (show p.1.val + 1 ≤ q.1.val from h)
      rw [Nat.add_mul, Nat.one_mul] at hp
      have hk := p.2.isLt
      simp only [h, true_or, iff_true]
      omega
    · have hp := Nat.mul_le_mul_right k (show q.1.val + 1 ≤ p.1.val from h)
      rw [Nat.add_mul, Nat.one_mul] at hp
      have hk := q.2.isLt
      simp only [not_lt_of_gt h, e, false_and, or_self, iff_false]
      omega

private theorem offset_inj {n k : ℕ} :
    Function.Injective (fun p : Fin n × Fin k => p.1.val * k + p.2.val) := by
  let e : Fin n × Fin k ≃ Fin (n * k) := finProdFinEquiv
  intro p q h
  apply e.injective
  apply Fin.ext
  change p.2.val + k * p.1.val = q.2.val + k * q.1.val
  simpa [Nat.mul_comm, Nat.add_comm] using h

private theorem offset_bound {n k : ℕ} (i : Fin n) (j : Fin k) : i.val * k + j.val < n * k := by
  have h := Nat.mul_le_mul_right k (show i.val + 1 ≤ n from i.isLt)
  rw [Nat.add_mul, Nat.one_mul] at h
  have := j.isLt
  omega

theorem rank_entry {I : Instance} (Q : Preparation I true) (i : I.Agent) (j : Fin Q.keptCount) :
    Q.entryIndex i j = 1 + rank Q (i.val * Q.keptCount + j.val) := by
  unfold Preparation.entryIndex rank
  congr 2
  ext p
  simp only [Finset.mem_filter]
  rw [offset_lt p (i,j)]

theorem rank_step {I : Instance} (Q : Preparation I true) (i : I.Agent) (j : Fin Q.keptCount) :
    rank Q (i.val * Q.keptCount + j.val + 1) = rank Q (i.val * Q.keptCount + j.val) +
      if 0 < I.v i (Q.keptGood j) then 1 else 0 := by
  let f (p : Fin I.n × Fin Q.keptCount) := p.1.val * Q.keptCount + p.2.val
  let p : Fin I.n × Fin Q.keptCount := (i,j)
  let S := Q.positiveEntries.filter fun q => f q < f p
  let T := Q.positiveEntries.filter fun q => f q < f p + 1
  have notS : p ∉ S := by simp [S]
  have eq (q : Fin I.n × Fin Q.keptCount) (h₁ : f q < f p + 1) (h₂ : ¬ f q < f p) : q = p :=
    offset_inj (show f q = f p by omega)
  have hp : p ∈ Q.positiveEntries ↔ 0 < I.v i (Q.keptGood j) := by
    simp [p, Preparation.positiveEntries]
  change T.card = S.card + _
  by_cases h : 0 < I.v i (Q.keptGood j)
  · have hTS : T = insert p S := by
      ext q
      simp only [T, S, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hlt⟩
        by_cases hl : f q < f p
        · exact .inr ⟨hq, hl⟩
        · exact .inl (eq q hlt hl)
      · rintro (rfl | ⟨hq, hlt⟩)
        · exact ⟨hp.mpr h, by omega⟩
        · exact ⟨hq, by omega⟩
    simp [hTS, Finset.card_insert_of_notMem notS, h]
  · have hTS : T = S := by
      ext q
      simp only [T, S, Finset.mem_filter]
      constructor
      · rintro ⟨hq, hlt⟩
        refine ⟨hq, ?_⟩
        by_contra hn
        exact h (hp.mp (eq q hlt hn ▸ hq))
      · rintro ⟨hq, hlt⟩
        exact ⟨hq, by omega⟩
    simp [hTS, h]

theorem rank_end {I : Instance} (Q : Preparation I true) :
    rank Q (I.n * Q.keptCount) = Q.positiveEntries.card := by
  unfold rank
  rw [Finset.filter_true_of_mem fun p _ => offset_bound p.1 p.2]

theorem scalar_room {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (hQ : Q.IsPreparation)
    (hw : V5ScalarEnvelope.width V5ScalarEnvelope.Q a b ≤ W) : Room Q W := by
  obtain ⟨ha, hb⟩ := V5ScalarEnvelope.input_components a b
  obtain ⟨hv, hB, _⟩ := V5ScalarEnvelope.prepared_height Q hQ
  have hW := (V5ScalarEnvelope.scalar_domination a b).2.2.2.1.trans hw
  let L := V5ScalarEnvelope.inputBits a b
  let B := V5Preparation.preparedBits n m L
  let D := V5Preparation.deltaBits n m L
  have lift {q : ℚ} (h : Height B q) : RAM.ratBits q ≤ W :=
    h.ratBits.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 hB) 3).trans hW)
  have mB : m ≤ B := by unfold B V5Preparation.preparedBits V5Preparation.deltaBits; omega
  have B2 : 2 ≤ B := by unfold B V5Preparation.preparedBits; omega
  have oneHeight : Height 0 (1 : ℚ) := by unfold Height; decide
  have twoHeight : Height 1 (2 : ℚ) := by unfold Height; decide
  have dHeight : Height D Q.perturbation := by
    have h : Height D (((Q.perturbationBound + 1 : ℕ) : ℚ)) := by
      refine ⟨?_, ?_⟩
      · simpa only [Rat.num_natCast, Int.natAbs_natCast] using V5Preparation.delta_height Q hQ L ha hb
      · simpa only [Rat.den_natCast] using (Nat.one_le_pow D 2 (by decide))
    simpa only [Preparation.perturbation_reciprocal, one_div, Nat.cast_add, Nat.cast_one] using h.inv
  have quarter : Height 2 ((1 : ℚ) / 4) := by
    have e : mkRat 1 4 = (1 : ℚ) / 4 := by rw [Rat.mkRat_eq_div]; norm_num
    rw [← e]
    exact height_mkRat (by decide) (by decide)
  refine ⟨lift ((show Height 0 (0 : ℚ) by unfold Height; decide).mono (by omega)),
    lift (oneHeight.mono (by omega)), lift (quarter.mono B2),
    ?_, ?_, fun i g => lift (hv i g)⟩
  · intro j hj
    apply lift
    simpa only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast] using
      (show j ≤ 2 ^ B ∧ 1 ≤ 2 ^ B from
        ⟨(hj.trans mB).trans Nat.lt_two_pow_self.le, Nat.one_le_pow B 2 (by decide)⟩)
  · intro j hj
    have hj' := hj.trans (V5Preparation.positiveEntries_le Q hQ)
    have hpow : Height j ((2 : ℚ)^j) := by simpa using twoHeight.pow j
    have h := hpow.mul dHeight
    have hbound : j + D + 1 ≤ B := by unfold B V5Preparation.preparedBits; dsimp [D]; omega
    exact ⟨lift (h.mono (by omega)), lift ((oneHeight.add h).mono (by simpa using hbound))⟩

theorem entry_of_roster_delta {n m : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (hQ : Q.IsPreparation)
    (hb : ∀ i g, 0 < b i g) (s r t : Mem) (weight : ℕ → ℕ)
    (scaled : V5ProducerComposition.IntegralAt (V5ProducerScale.representation (ports weight))
      (V5Preparation.integral hn a b) s)
    (boot : V5PrepareRosterRAM.Entry s n m)
    (roster : V5PrepareRosterRAM.Output (V5PrepareRosterRAM.scaled n m a b) n m s r)
    (delta : t.data 16 = Q.perturbation)
    (di : ∀ q, q ≠ 39 → q ≠ 40 → t.index q = r.index q)
    (dd : ∀ q, q ≠ 0 → q ≠ 2 → q ≠ 4 → q ≠ 8 → q ≠ 12 → q ≠ 16 → t.data q = r.data q)
    (layout : Layout t n m Q.keptCount) : Entry Q t := by
  obtain ⟨count, keys, _, _, dataFrame, indexFrame⟩ := roster
  have agree := V5PrepareRosterRAM.keys_agree hn a b hb Q hQ
  have base : t.index 31 = s.index 31 :=
    (di 31 (by decide) (by decide)).trans (indexFrame 31 (.inl (by decide)))
  refine ⟨(di 30 (by decide) (by decide)).trans ((indexFrame 30 (.inl (by decide))).trans boot.1),
    (di 4 (by decide) (by decide)).trans ((indexFrame 4 (.inl (by decide))).trans boot.2.1),
    ?_, layout, ?_, ?_, delta⟩
  · rw [di 38 (by decide) (by decide), count, agree, List.length_ofFn]
  · intro i g
    let q := V5RowsRAM.addr 6 m i.val g.val
    have hnq (d : ℕ) (hd : d % 4 ≠ 2 ∨ d < 6) : q ≠ d := by
      dsimp [q, V5RowsRAM.addr]
      omega
    have hBefore : q < s.index 31 := by
      have h := Nat.mul_le_mul_right m (show i.val + 1 ≤ n from i.isLt)
      rw [Nat.add_mul, Nat.one_mul] at h
      have h' := boot.2.2.2
      have h'' := g.isLt
      dsimp [q, V5PrepareRosterRAM.cell, V5RowsRAM.addr] at h' ⊢
      omega
    have hs' : ¬ V5PrepareRosterRAM.scalarScratch q := by
      simp only [V5PrepareRosterRAM.scalarScratch, not_or]
      exact ⟨hnq 0 (by decide), hnq 4 (by decide), hnq 8 (by decide), hnq 12 (by decide),
        hnq 16 (by decide), hnq 20 (by decide), hnq 24 (by decide)⟩
    change t.data q = _
    rw [dd q (hnq 0 (by decide)) (hnq 2 (by decide)) (hnq 4 (by decide)) (hnq 8 (by decide))
      (hnq 12 (by decide)) (hnq 16 (by decide)), dataFrame q hs' (.inl hBefore)]
    exact scaled.2 i g
  · intro j
    have h := layout.1
    rw [base] at h
    have hpos : j.val < (V5PrepareRosterRAM.keys (V5PrepareRosterRAM.scaled n m a b) n m).length := by
      simp [agree]
    rw [base, dd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), keys _ hpos]
    norm_cast
    have eq := List.getElem_of_eq agree hpos
    simpa using eq

private def next (s : Mem) : Instr → Mem
  | .const d x => s.putData d x
  | .copy d x => s.putData d (s.data x)
  | .add d x y => s.putData d (s.data x + s.data y)
  | .mul d x y => s.putData d (s.data x * s.data y)
  | .load d x => s.putData d (s.data (s.index x))
  | .store x d => s.putData (s.index x) (s.data d)
  | .addrConst d x => s.putIndex d x
  | .addrCopy d x => s.putIndex d (s.index x)
  | .incr d x => s.putIndex d (s.index x + 1)
  | _ => s

private def defined : Instr → Prop
  | .const .. | .copy .. | .add .. | .mul .. | .load .. | .store ..
  | .addrConst .. | .addrCopy .. | .incr .. => 0 = (0 : ℕ)
  | _ => False

private def check (W : ℕ) (s : Mem) (i : Instr) : Prop :=
  match i with
  | .const _ x => RAM.ratBits x ≤ W
  | .add _ x y => RAM.ratBits (s.data x + s.data y) ≤ W
  | .mul _ x y => RAM.ratBits (s.data x * s.data y) ≤ W
  | _ => defined i

private theorem step_correct (W : ℕ) (s : Mem) (i : Instr) (hs : Safe W s) (ok : check W s i) :
    Block.Eval (Safe W) (.op i) s 1 (next s i) := by
  cases i <;> simp only [check, defined, next] at ok ⊢
  · exact Block.Eval.op_const _ _ _ hs (hs.putData _ ok)
  · exact Block.Eval.op_copy _ _ _ hs (hs.putData _ (hs _))
  · exact Block.Eval.op_add _ _ _ _ hs (hs.putData _ ok)
  · exact Block.Eval.op_mul _ _ _ _ hs (hs.putData _ ok)
  · exact Block.Eval.op_load _ _ _ hs (hs.putData _ (hs _))
  · exact Block.Eval.op_store _ _ _ hs (hs.putData _ (hs _))
  · exact Block.Eval.op_addrConst _ _ _ hs (hs.putIndex _ _)
  · exact Block.Eval.op_addrCopy _ _ _ hs (hs.putIndex _ _)
  · exact Block.Eval.op_incr _ _ _ hs (hs.putIndex _ _)

private def checks (W : ℕ) (s : Mem) : List Instr → Prop
  | [] => 0 = (0 : ℕ)
  | i :: is => check W s i ∧ checks W (next s i) is

private theorem straight_correct (W : ℕ) (s : Mem) (is : List Instr) (hs : Safe W s)
    (ok : checks W s is) :
    Block.Eval (Safe W) (Block.straight is) s is.length (is.foldl next s) := by
  induction is generalizing s with
  | nil => exact .skip hs
  | cons i is ih =>
    have run := step_correct W s i hs ok.1
    simpa only [Block.straight, List.length_cons, List.foldl_cons, Nat.one_add] using
      run.seq (ih _ run.safe_end ok.2)

private def advanced (s : Mem) (d : ℕ) :=
  let t := (s.putData 28 ((s.index 45 + d : ℕ) : ℚ)).putIndex 45 (s.index 45 + d)
  t.putIndex 36 (s.index 36 + 4*d)

private theorem advance_safe {W : ℕ} (s : Mem) (d : ℕ) (hs : Safe W s)
    (room : RAM.ratBits ((s.index 45 + d : ℕ) : ℚ) ≤ W) : Safe W (advanced s d) :=
  ((hs.putData _ room).putIndex _ _).putIndex _ _

private theorem advanced_zero (s : Mem) (h : s.data 28 = (s.index 45 : ℚ)) : advanced s 0 = s := by
  cases s with
  | mk data index =>
    simp [advanced, Memory.putData, Memory.putIndex, ← show data 28 = (index 45 : ℚ) from h,
      Function.update_eq_self]

private theorem advance_correct {W d : ℕ} (s : Mem) (hs : Safe W (advanced s d))
    (one : s.data 4 = 1) (bound : RAM.ratBits ((s.index 45 + (d + 1) : ℕ) : ℚ) ≤ W) :
    Block.Eval (Safe W) skipCell (advanced s d) 6 (advanced s (d+1)) := by
  let is : List Instr := [.add 28 28 4, .incr 45 45, .incr 36 36, .incr 36 36, .incr 36 36, .incr 36 36]
  have h := straight_correct W (advanced s d) is hs
  have hcheck : checks W (advanced s d) is := by
    simpa [is, checks, check, defined, advanced, one, Nat.cast_add, add_assoc] using bound
  specialize h hcheck
  have eq : is.foldl next (advanced s d) = advanced s (d+1) := by
    simp only [is, List.foldl_cons, List.foldl_nil, next, advanced]
    simp only [Memory.putData_index, Memory.putIndex_data, Memory.putIndex_same,
      Memory.putData_same, Memory.putIndex_ne _ (by decide : 45 ≠ 36),
      Memory.putIndex_ne _ (by decide : 36 ≠ 45), Memory.putData_ne _ (by decide : 4 ≠ 28), one]
    simp [Memory.putData, Memory.putIndex, Function.update_idem, Nat.mul_add, Nat.cast_add, add_assoc]
    funext q
    by_cases h36 : q = 36
    · subst q; simp
    · by_cases h45 : q = 45
      · subst q; simp
      · simp [Function.update_of_ne h36, Function.update_of_ne h45]
  rw [eq] at h
  exact h

private theorem skip_correct {W target : ℕ} (s : Mem) (hs : Safe W s)
    (one : s.data 4 = 1) (cursor : s.data 28 = (s.index 45 : ℚ)) (le : s.index 45 ≤ target)
    (room : ∀ q ≤ target, RAM.ratBits (q : ℚ) ≤ W) (c : Cond)
    (guard : ∀ d, c.test (advanced s d) = decide (s.index 45 + d < target)) :
    Block.Eval (Safe W) (.loop c skipCell) s ((target - s.index 45)*8 + 1)
      (advanced s (target - s.index 45)) := by
  let n := target - s.index 45
  have hrun := Block.Eval.loop_fixed (safe := Safe W) (body := skipCell) (c := c)
    (advanced s) n 6 (by
      intro d hd
      exact ⟨by rw [guard]; exact decide_eq_true (by omega),
        advance_correct s (advance_safe s d hs (room _ (by omega))) one (room _ (by omega))⟩)
    (by rw [guard]; exact decide_eq_false (by omega)) (advance_safe s n hs (room _ (by omega)))
  simpa only [advanced_zero s cursor] using hrun

private theorem skip_key {W target : ℕ} (s : Mem) (hs : Safe W s)
    (one : s.data 4 = 1) (cursor : s.data 28 = (s.index 45 : ℚ)) (le : s.index 45 ≤ target)
    (key : s.data 32 = (target : ℚ)) (room : ∀ q ≤ target, RAM.ratBits (q : ℚ) ≤ W) :
    Block.Eval (Safe W) (.loop (.scalarLT 28 32) skipCell) s ((target - s.index 45)*8 + 1)
      (advanced s (target - s.index 45)) := by
  apply skip_correct s hs one cursor le room
  intro d
  simp only [Cond.test, advanced, key, Memory.putIndex_data, Memory.putData_same, Memory.putData_ne _ (by decide : 32 ≠ 28),
    Nat.cast_lt]

private theorem skip_tail {W m : ℕ} (s : Mem) (hs : Safe W s)
    (one : s.data 4 = 1) (cursor : s.data 28 = (s.index 45 : ℚ)) (le : s.index 45 ≤ m)
    (cols : s.index 4 = m) (room : ∀ q ≤ m, RAM.ratBits (q : ℚ) ≤ W) :
    Block.Eval (Safe W) (.loop (.addrLT 45 4) skipCell) s ((m - s.index 45)*8 + 1)
      (advanced s (m - s.index 45)) := by
  apply skip_correct s hs one cursor le room
  intro d
  simp [Cond.test, advanced, cols]

private def pairState (s : Mem) :=
  let t := (s.putData (s.index 51) (s.data 12)).putData (s.index 52) (s.data 12)
  ((t.putIndex 51 (s.index 51 + 1)).putIndex 52 (s.index 52 + 1)).putIndex 28 (s.index 28 + 1)

private theorem pair_correct {W : ℕ} (s : Mem) (hs : Safe W s) (away : 12 ≠ s.index 51) :
    Block.Eval (Safe W) writePair s 5 (pairState s) := by
  let is : List Instr := [.store 51 12, .store 52 12, .incr 51 51, .incr 52 52, .incr 28 28]
  have run := straight_correct W s is hs (by simp [is, checks, check, defined])
  simpa [writePair, is, next, pairState, away] using run

private def doubled (s : Mem) := s.data 8 + s.data 8
private def factor (s : Mem) := s.data 4 + doubled s
private def bumped (s : Mem) :=
  if s.data 0 < s.data 12 then
    (((s.putData 8 (doubled s)).putData 36 (factor s)).putData 12
      (s.data 12 * factor s)).putIndex 49 (s.index 49 + 1)
  else s

private theorem bump_correct {W : ℕ} (s : Mem) (hs : Safe W s)
    (room : s.data 0 < s.data 12 → RAM.ratBits (doubled s) ≤ W ∧
      RAM.ratBits (factor s) ≤ W ∧ RAM.ratBits (s.data 12 * factor s) ≤ W) :
    ∃ k ≤ 6, Block.Eval (Safe W) bump s k (bumped s) := by
  by_cases hp : s.data 0 < s.data 12
  · have hr := room hp
    let is : List Instr := [.add 8 8 8, .add 36 4 8, .mul 12 12 36, .incr 49 49]
    have ok : checks W s is := by
      simpa [is, checks, check, next, defined, doubled, factor] using hr
    have run := straight_correct W s is hs ok
    rw [bumped, ite_eq_left hp]
    have htest : (Cond.scalarLT 0 12).test s = true := by simp [Cond.test, hp]
    exact ⟨6, le_rfl, .branchTrue htest
      (by simpa [is, next, doubled, factor] using run)⟩
  · rw [bumped, ite_eq_right hp]
    exact ⟨1, by decide, .branchFalse (by simp [Cond.test, hp]) (.skip hs)⟩

private theorem auxVal_correct {W : ℕ} (s : Mem) (hs : Safe W s) :
    ∃ k ≤ 4, Block.Eval (Safe W)
      (.branch (.addrLT 50 48) (.op (.copy 12 0))
        (.branch (.addrLT 48 50) (.op (.copy 12 0)) (.op (.copy 12 40)))) s k
      (s.putData 12 (if s.index 50 = s.index 48 then s.data 40 else s.data 0)) := by
  have hz := Block.Eval.op_copy s 12 0 hs (hs.putData _ (hs _))
  by_cases h : s.index 50 < s.index 48
  · rw [ite_eq_right (ne_of_lt h)]
    exact ⟨3, by decide, .branchTrue (by simp [Cond.test, h]) hz⟩
  · by_cases h' : s.index 48 < s.index 50
    · rw [ite_eq_right (ne_of_gt h')]
      exact ⟨4, le_rfl, .branchFalse (by simp [Cond.test, h]) (.branchTrue (by simp [Cond.test, h']) hz)⟩
    · have eq : s.index 50 = s.index 48 := by omega
      rw [ite_eq_left eq]
      exact ⟨3, by decide, .branchFalse (by simp [Cond.test, h]) (.branchFalse (by simp [Cond.test, h'])
        (Block.Eval.op_copy s 12 40 hs (hs.putData _ (hs _))))⟩

private def Outside (s : Mem) (total q : ℕ) : Prop :=
  (q < s.index 43 ∨ s.index 43 + total ≤ q) ∧ (q < s.index 11 ∨ s.index 11 + total ≤ q)

private def ctrlI (q : ℕ) : Prop :=
  q = 36 ∨ q = 45 ∨ q = 46 ∨ q = 47 ∨ q = 48 ∨ q = 50 ∨ q = 53
private def ctrlD (q : ℕ) : Prop := q = 12 ∨ q = 28 ∨ q = 32 ∨ q = 36

private def Controls (t u : Mem) : Prop :=
  (∀ q, ¬ ctrlI q → u.index q = t.index q) ∧ (∀ q, ¬ ctrlD q → u.data q = t.data q)

private def vals {I : Instance} (Q : Preparation I true) (j : ℕ) : ℚ :=
  if hj : j < Q.prepared.n * Q.prepared.m then
    let p := (finProdFinEquiv : (Q.prepared.Agent × Q.prepared.Good) ≃ _).symm ⟨j, hj⟩
    Q.prepared.v p.1 p.2
  else 0

private theorem vals_at {I : Instance} (Q : Preparation I true)
    (i : Q.prepared.Agent) (g : Q.prepared.Good) :
    vals Q (i.val * Q.prepared.m + g.val) = Q.prepared.v i g := by
  unfold vals
  rw [dite_eq_left (offset_bound i g)]
  have eq : (⟨i.val * Q.prepared.m + g.val, offset_bound i g⟩ : Fin (Q.prepared.n * Q.prepared.m)) =
      finProdFinEquiv (i,g) := by
    apply Fin.ext
    change i.val * Q.prepared.m + g.val = g.val + Q.prepared.m * i.val
    ac_rfl
  rw [eq, Equiv.symm_apply_apply]

private structure Core {I : Instance} (Q : Preparation I true) (W : ℕ) (s : Mem)
    (w p : ℕ) (t : Mem) : Prop where
  safe : Safe W t
  header : t.index 6 = Q.prepared.m ∧ t.index 8 = I.n ∧
    t.index 41 = I.n ∧ t.index 42 = I.m ∧ t.index 44 = s.index 31
  indexFrame : ∀ q, frameIndex q → t.index q = s.index q
  dataFrame : ∀ q, ¬ scratch q → Outside s (I.n * Q.prepared.m) q → t.data q = s.data q
  constants : t.data 0 = 0 ∧ t.data 4 = 1 ∧ t.data 40 = (1/4 : ℚ)
  pointers : t.index 28 = w ∧ t.index 51 = s.index 43 + w ∧ t.index 52 = s.index 11 + w
  written : ∀ j < w, t.data (s.index 43 + j) = vals Q j ∧ t.data (s.index 11 + j) = vals Q j
  positive : t.index 49 = p
  power : t.data 8 = (2:ℚ)^p * Q.perturbation

private theorem ctrlI_frame (q : ℕ) (h : frameIndex q) : ¬ ctrlI q := by
  simp only [ctrlI, frameIndex] at *; omega

private theorem ctrlD_scratch (q : ℕ) (h : ¬ scratch q) : ¬ ctrlD q := by
  simp only [ctrlD, scratch] at *; omega

private theorem Core.move {I : Instance} {Q : Preparation I true} {W w p : ℕ} {s t u : Mem}
    (h : Core Q W s w p t) (hs : Safe W u) (f : Controls t u)
    (highI : 41 ≤ s.index 43) (highW : 41 ≤ s.index 11) : Core Q W s w p u := by
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [f.1 6 (by simp [ctrlI]), f.1 8 (by simp [ctrlI]), f.1 41 (by simp [ctrlI]),
      f.1 42 (by simp [ctrlI]), f.1 44 (by simp [ctrlI])] using h.header
  · intro q hq
    rw [f.1 q (ctrlI_frame q hq)]
    exact h.indexFrame q hq
  · intro q hq hq'
    rw [f.2 q (ctrlD_scratch q hq)]
    exact h.dataFrame q hq hq'
  · simpa only [f.2 0 (by simp [ctrlD]), f.2 4 (by simp [ctrlD]), f.2 40 (by simp [ctrlD])] using h.constants
  · simpa only [f.1 28 (by simp [ctrlI]), f.1 51 (by simp [ctrlI]), f.1 52 (by simp [ctrlI])] using h.pointers
  · intro j hj
    have hI : ¬ ctrlD (s.index 43 + j) := by simp only [ctrlD]; omega
    have hW : ¬ ctrlD (s.index 11 + j) := by simp only [ctrlD]; omega
    simpa only [f.2 _ hI, f.2 _ hW] using h.written j hj
  · simpa only [f.1 49 (by simp [ctrlI])] using h.positive
  · simpa only [f.2 8 (by simp [ctrlD])] using h.power

private theorem Controls.afterAdvance (s : Mem) (d : ℕ) : Controls s (advanced s d) := by
  constructor
  · intro q h
    simp only [ctrlI, not_or] at h
    simp [advanced, h.1, h.2.1]
  · intro q h
    simp only [ctrlD, not_or] at h
    simp [advanced, h.2.1]

private theorem Controls.putIndex (s : Mem) {q : ℕ} (a : ℕ) (hq : ctrlI q) :
    Controls s (s.putIndex q a) := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro r hr
  exact Memory.putIndex_ne _ (fun e : r = q => hr (by rw [e]; exact hq)) _

private theorem Controls.putData (s : Mem) {q : ℕ} (a : ℚ) (hq : ctrlD q) :
    Controls s (s.putData q a) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro r hr
  exact Memory.putData_ne _ (fun e : r = q => hr (by rw [e]; exact hq)) _

private theorem Core.write {I : Instance} {Q : Preparation I true} {W w p : ℕ} {s t : Mem}
    (h : Core Q W s w p t) (hi : 41 ≤ s.index 43)
    (sep : s.index 43 + I.n * Q.prepared.m ≤ s.index 11) (hw : w < I.n * Q.prepared.m)
    (e : t.data 12 = vals Q w) : Core Q W s (w+1) p (pairState t) := by
  have hLarge : 41 ≤ s.index 11 := by omega
  have hiq : t.index 51 = s.index 43 + w := h.pointers.2.1
  have hwq : t.index 52 = s.index 11 + w := h.pointers.2.2
  have hdis : s.index 43 + w < s.index 11 := by omega
  have frame (q : ℕ) (h₁ : q ≠ s.index 43 + w) (h₂ : q ≠ s.index 11 + w) :
      (pairState t).data q = t.data q := by simp [pairState, hiq, hwq, h₁, h₂]
  refine ⟨(pair_correct t h.safe (by rw [hiq]; omega)).safe_end, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pairState] using h.header
  · intro q hq
    have hn28 : q ≠ 28 := hq.2.2.1
    have hq' : q < 45 ∨ 53 < q := hq.2.2.2.2.2.2.2
    simpa [pairState, hn28, show q ≠ 51 by omega, show q ≠ 52 by omega] using h.indexFrame q hq
  · intro q hq out
    obtain ⟨o₁,o₂⟩ := out
    exact (frame q (by omega) (by omega)).trans (h.dataFrame q hq ⟨o₁,o₂⟩)
  · simpa only [frame 0 (by omega) (by omega), frame 4 (by omega) (by omega),
      frame 40 (by omega) (by omega)] using h.constants
  · simp [pairState, h.pointers.1, hiq, hwq, Nat.add_assoc]
  · intro j hj
    by_cases en : j = w
    · subst j
      have ht : s.index 43 + w ≠ s.index 11 + w := by omega
      simp only [pairState, hiq, hwq, Memory.putIndex_data, Memory.putData_same, Memory.putData_ne _ ht, e, and_self]
    · have hj' : j < w := by omega
      exact ⟨(frame _ (by omega) (by omega)).trans (h.written j hj').1,
        (frame _ (by omega) (by omega)).trans (h.written j hj').2⟩
  · simpa [pairState] using h.positive
  · exact (frame 8 (by omega) (by omega)).trans h.power

private theorem Core.loadKey {n m W w p : ℕ} {hn : 0 < n} {a b : Table n m}
    {Q : Preparation (V5Preparation.integral hn a b) true} {s t : Mem} (h : Core Q W s w p t)
    (entry : Entry Q s) (j : Fin Q.keptCount) (ptr : t.index 46 = s.index 31 + j.val) :
    t.data (t.index 46) = ((Q.keptGood j).val : ℚ) := by
  have lay := entry.2.2.2.1
  obtain ⟨hi, _, hkey, hwin⟩ := lay
  have hj := j.isLt
  rw [ptr, h.dataFrame _ (by simp only [scratch]; omega) ⟨.inl (by omega), .inl (by omega)⟩]
  exact entry.2.2.2.2.2.1 j

private theorem Core.loadValue {n m W w p : ℕ} {hn : 0 < n} {a b : Table n m}
    {Q : Preparation (V5Preparation.integral hn a b) true} {s t : Mem} (h : Core Q W s w p t)
    (entry : Entry Q s) (i : Fin n) (g : Fin m) (ptr : t.index 36 = V5RowsRAM.addr 6 m i.val g.val) :
    t.data (t.index 36) = (V5Preparation.integerValue a b i g : ℚ) := by
  obtain ⟨_, sep, hkey, hwin⟩ := entry.2.2.2.1
  have hlt := offset_bound i g
  rw [ptr, h.dataFrame _ (by simp only [V5RowsRAM.addr, scratch]; omega)
    ⟨.inl (by dsimp [V5RowsRAM.addr] at sep ⊢; omega),
      .inl (by dsimp [V5RowsRAM.addr] at sep ⊢; omega)⟩]
  exact entry.2.2.2.2.1 i g

private theorem Core.bump {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    {Q : Preparation (V5Preparation.integral hn a b) true} {s t : Mem}
    (hQ : Q.IsPreparation) (room : Room Q W) (i : Fin n) (g : Fin Q.keptCount)
    (h : Core Q W s (i.val * Q.prepared.m + g.val) (rank Q (i.val * Q.keptCount + g.val)) t)
    (hi : 41 ≤ s.index 43) (hw : 41 ≤ s.index 11)
    (value : t.data 12 = (V5Preparation.integerValue a b i (Q.keptGood g) : ℚ)) :
    ∃ l ≤ 6, Block.Eval (Safe W) bump t l (bumped t) ∧
      Core Q W s (i.val * Q.prepared.m + g.val) (rank Q (i.val * Q.keptCount + g.val + 1)) (bumped t) ∧
      (bumped t).data 12 = vals Q (i.val * Q.prepared.m + g.val) ∧
      ∀ q, q ≠ 49 → (bumped t).index q = t.index q := by
  let p := rank Q (i.val * Q.keptCount + g.val)
  have hv : t.data 12 = (V5Preparation.integral hn a b).v i (Q.keptGood g) := value
  have nonneg : 0 ≤ t.data 12 := hv ▸ Nat.cast_nonneg _
  have dEq : doubled t = (2:ℚ)^(p+1) * Q.perturbation := by
    rw [doubled, h.power, pow_succ]; ring
  have fEq : factor t = 1 + (2:ℚ)^(p+1) * Q.perturbation := by rw [factor, h.constants.2.1, dEq]
  have valEq (hp : 0 < t.data 12) : t.data 12 * factor t = Q.v i (Q.originalColumn g) := by
    rw [hQ.2.2.1, V5Preparation.scaled_eq Q, rank_entry Q, value, fEq, Nat.add_comm 1]
  have hguard : t.data 0 < t.data 12 ↔ 0 < (V5Preparation.integral hn a b).v i (Q.keptGood g) := by
    rw [h.constants.1, hv]
  obtain ⟨l, hl, run⟩ := bump_correct t h.safe (by
    intro hp
    have hp' : 0 < t.data 12 := by simpa [h.constants.1] using hp
    have he := (Preparation.entryIndex_le_positive_card Q (i,g)
      (by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hv ▸ hp'⟩))
    rw [rank_entry Q, Nat.add_comm 1] at he
    rw [valEq hp', dEq, fEq]
    exact ⟨(room.2.2.2.2.1 _ he).1, (room.2.2.2.2.1 _ he).2, room.2.2.2.2.2 _ _⟩)
  refine ⟨l, hl, run, ?_, ?_, ?_⟩
  · rw [rank_step Q i g]
    by_cases hp : t.data 0 < t.data 12
    · rw [ite_eq_left (hguard.mp hp)]
      refine ⟨run.safe_end, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [bumped, hp] using h.header
      · intro q hq
        have h49 : q ≠ 49 := by simp only [frameIndex] at hq; omega
        simpa [bumped, hp, h49] using h.indexFrame q hq
      · intro q hq ho
        simp only [scratch, not_or] at hq
        simpa [bumped, hp, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.2.1] using
          h.dataFrame q (by simpa only [scratch, not_or]) ho
      · simpa [bumped, hp] using h.constants
      · simpa [bumped, hp] using h.pointers
      · intro j hj
        have neq (q : ℕ) (hq : 41 ≤ q) : (bumped t).data q = t.data q := by
          simp [bumped, hp, show q ≠ 8 by omega, show q ≠ 12 by omega, show q ≠ 36 by omega]
        simpa only [neq (s.index 43 + j) (by omega), neq (s.index 11 + j) (by omega)] using h.written j hj
      · simp [bumped, hp, h.positive]
      · simpa [bumped, hp] using dEq
    · rw [ite_eq_right (mt hguard.mpr hp), Nat.add_zero, bumped, ite_eq_right hp]
      exact h
  · have heq : vals Q (i.val * Q.prepared.m + g.val) = Q.v i (Q.originalColumn g) :=
      vals_at Q i (Q.originalColumn g)
    rw [heq]
    by_cases hp : t.data 0 < t.data 12
    · simp [bumped, hp, valEq (by simpa [h.constants.1] using hp)]
    · have h0 : t.data 12 = 0 := le_antisymm (by simpa [h.constants.1] using le_of_not_gt hp) nonneg
      rw [bumped, ite_eq_right hp, hQ.2.2.1, V5Preparation.scaled_eq Q, ← value, h0, zero_mul]
  · intro q hq
    by_cases hp : t.data 0 < t.data 12 <;> simp [bumped, hp, hq]

private structure KeptAt {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (s : Mem)
    (i : Fin n) (j : ℕ) (t : Mem) : Prop where
  core : Core Q W s (i.val * Q.prepared.m + j) (rank Q (i.val * Q.keptCount + j)) t
  row : t.index 50 = i.val
  step : t.index 47 = j
  keyPtr : t.index 46 = s.index 31 + j
  addr : t.index 36 = V5RowsRAM.addr 6 m i.val (t.index 45)
  scalar : t.data 28 = (t.index 45 : ℚ)
  cursor : t.index 45 ≤ m
  next : ∀ g : Fin Q.keptCount, j ≤ g.val → t.index 45 ≤ (Q.keptGood g).val

private theorem kept_step {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    {Q : Preparation (V5Preparation.integral hn a b) true} {s t : Mem}
    (hQ : Q.IsPreparation) (entry : Entry Q s) (room : Room Q W)
    (i : Fin n) (j : Fin Q.keptCount) (h : KeptAt (W := W) Q s i j.val t) :
    ∃ u l, l ≤ 15 + 8*m ∧ Block.Eval (Safe W) keptCell t l u ∧
      KeptAt (W := W) Q s i (j.val+1) (u.putIndex 47 (u.index 47 + 1)) := by
  obtain ⟨high, _, ksep, sep⟩ := entry.2.2.2.1
  have hi : 41 ≤ s.index 43 := by omega
  have hw : 41 ≤ s.index 11 := by omega
  let g := Q.keptGood j
  have gLt : g.val < m := g.isLt
  let u₀ := t.putData 32 (t.data (t.index 46))
  have readKey := h.core.loadKey entry j h.keyPtr
  have e₀ := Block.Eval.op_load t 32 46 h.core.safe (h.core.safe.putData 32 (h.core.safe _))
  have c₀ : Core Q W s _ _ u₀ := h.core.move e₀.safe_end (Controls.putData _ _ (by simp [ctrlD])) hi hw
  have leG : t.index 45 ≤ g.val := h.next j le_rfl
  have e₁ := skip_key u₀ c₀.safe c₀.constants.2.1 (by simpa [u₀] using h.scalar) leG
    (by simpa [u₀] using readKey) (fun k hk => room.2.2.2.1 k (hk.trans gLt.le))
  let u₁ := advanced u₀ (g.val - t.index 45)
  change Block.Eval (Safe W) _ _ ((g.val - t.index 45)*8 + 1) u₁ at e₁
  have c₁ := c₀.move e₁.safe_end (Controls.afterAdvance _ _) hi hw
  have cur₁ : u₁.index 45 = g.val := by simp [u₁, advanced, u₀, Nat.add_sub_of_le leG]
  have addr₁ : u₁.index 36 = V5RowsRAM.addr 6 m i.val g.val := by
    simp only [u₁, advanced, u₀, Memory.putIndex_same, Memory.putData_index]
    rw [h.addr]
    simp only [V5RowsRAM.addr]
    omega
  have value := c₁.loadValue entry i g addr₁
  let u₂ := u₁.putData 12 (u₁.data (u₁.index 36))
  have e₂ := Block.Eval.op_load u₁ 12 36 c₁.safe (c₁.safe.putData 12 (c₁.safe _))
  have c₂ : Core Q W s _ _ u₂ := c₁.move e₂.safe_end (Controls.putData _ _ (by simp [ctrlD])) hi hw
  obtain ⟨l, hl, eb, cb, vb, ib⟩ := c₂.bump hQ room i j hi hw (by simpa [u₂] using value)
  let v := bumped u₂
  have wlt : i.val * Q.prepared.m + j.val < n * Q.prepared.m :=
    offset_bound i (Q.originalColumn j)
  let v' := pairState v
  have cv' := cb.write hi sep wlt vb
  have ew := pair_correct v cb.safe (by rw [cb.pointers.2.1]; omega)
  let u := v'.putIndex 46 (v'.index 46 + 1)
  have eu := Block.Eval.op_incr v' 46 46 cv'.safe (cv'.safe.putIndex _ _)
  let z := u.putIndex 47 (u.index 47 + 1)
  have cu : Core Q W s _ _ u := cv'.move eu.safe_end (Controls.putIndex _ _ (by simp [ctrlI])) hi hw
  have cz : Core Q W s _ _ z := cu.move (cu.safe.putIndex _ _) (Controls.putIndex _ _ (by simp [ctrlI])) hi hw
  have fidx (q : ℕ) (q36 : q ≠ 36) (q45 : q ≠ 45) (q49 : q ≠ 49) (q28 : q ≠ 28)
      (q51 : q ≠ 51) (q52 : q ≠ 52) : v'.index q = t.index q := by
    rw [show v'.index q = v.index q by simp [v', pairState, q28, q51, q52], ib q q49]
    simp [u₂, u₁, advanced, q36, q45, u₀]
  have cidx (q : ℕ) (q49 : q ≠ 49) (q28 : q ≠ 28) (q51 : q ≠ 51) (q52 : q ≠ 52) :
      v'.index q = u₁.index q := by
    rw [show v'.index q = v.index q by simp [v', pairState, q28, q51, q52], ib q q49]
    rfl
  have zc : z.index 45 = g.val := by
    simp [z, u, cidx 45 (by decide) (by decide) (by decide) (by decide), cur₁]
  have zs : z.data 28 = (g.val : ℚ) := by
    have p51 : v.index 51 ≠ 28 := by rw [cb.pointers.2.1]; omega
    have p52 : v.index 52 ≠ 28 := by rw [cb.pointers.2.2]; omega
    have hv : v.data 28 = u₁.data 28 := by
      by_cases hp : u₂.data 0 < u₂.data 12
      · rw [show v = _ from ite_eq_left hp]; rfl
      · rw [show v = u₂ from ite_eq_right hp]; rfl
    simp [z, u, v', pairState, Ne.symm p51, Ne.symm p52, hv, u₁, advanced, u₀, Nat.add_sub_of_le leG]
  refine ⟨u, 1 + (((g.val - t.index 45)*8 + 1) + (1 + (l + (5+1)))), by omega,
    e₀.seq (e₁.seq (e₂.seq (eb.seq (ew.seq eu)))), ?_⟩
  change KeptAt Q s i (j.val+1) z
  refine ⟨by simpa [Nat.add_assoc] using cz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [z, u, fidx 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.row]
  · simp [z, u, fidx 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.step]
  · simp [z, u, fidx 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.keyPtr, Nat.add_assoc]
  · rw [zc]
    simpa [z, u, cidx 36 (by decide) (by decide) (by decide) (by decide)] using addr₁
  · rw [zc, zs]
  · rw [zc]; exact gLt.le
  · intro g' hg'
    rw [zc]
    exact (hQ.1 (show j < g' from by omega)).le

private structure AuxAt {I : Instance} (Q : Preparation I true) (W : ℕ) (s source : Mem)
    (i : I.Agent) (j : ℕ) (t : Mem) : Prop where
  core : Core Q W s (i.val * Q.prepared.m + Q.keptCount + j) (rank Q ((i.val+1) * Q.keptCount)) t
  row : t.index 50 = i.val
  step : t.index 48 = j
  raw : t.index 36 = source.index 36 ∧ t.index 45 = source.index 45 ∧ t.data 28 = source.data 28

private theorem aux_step {I : Instance} {W : ℕ} {Q : Preparation I true} {s source t : Mem}
    (hQ : Q.IsPreparation) (hi : 41 ≤ s.index 43)
    (sep : s.index 43 + I.n * Q.prepared.m ≤ s.index 11)
    (i j : I.Agent) (h : AuxAt Q W s source i j.val t) :
    ∃ u l, l ≤ 9 ∧ Block.Eval (Safe W) auxCell t l u ∧
      AuxAt Q W s source i (j.val+1) (u.putIndex 48 (u.index 48 + 1)) := by
  obtain ⟨k, hk, ev⟩ := auxVal_correct t h.core.safe
  let v := t.putData 12 (if t.index 50 = t.index 48 then t.data 40 else t.data 0)
  have cv : Core Q W s _ _ v := h.core.move ev.safe_end (Controls.putData _ _ (by simp [ctrlD])) hi (by omega)
  have vval : v.data 12 = vals Q (i.val * Q.prepared.m + Q.keptCount + j.val) := by
    have e : vals Q (i.val * Q.prepared.m + Q.keptCount + j.val) = Q.v i (Q.auxiliaryColumn j) := by
      simpa [Preparation.auxiliaryColumn, Nat.add_assoc] using (show vals Q (i.val * Q.prepared.m + (Q.auxiliaryColumn j).val) = Q.v i (Q.auxiliaryColumn j) from vals_at Q i (Q.auxiliaryColumn j))
    rw [e, hQ.2.2.2]
    have iff : i.val = j.val ↔ i = j := Fin.val_inj
    simp [v, h.row, h.step, h.core.constants.1, h.core.constants.2.2, iff]
  have lt : i.val * Q.prepared.m + Q.keptCount + j.val < I.n * Q.prepared.m := by
    simpa [Preparation.auxiliaryColumn, Nat.add_assoc] using offset_bound i (Q.auxiliaryColumn j)
  have c := cv.write hi sep lt vval
  have e := pair_correct v cv.safe (by rw [cv.pointers.2.1]; omega)
  let u := pairState v
  refine ⟨u, k+5, by omega, ev.seq e, ?_⟩
  let z := u.putIndex 48 (u.index 48 + 1)
  change AuxAt Q W s source i (j.val+1) z
  have cz := c.move (c.safe.putIndex 48 (u.index 48 + 1))
    (Controls.putIndex u (u.index 48 + 1) (by simp [ctrlI] : ctrlI 48)) hi (by omega)
  have h51 : 28 ≠ v.index 51 := by rw [cv.pointers.2.1]; omega
  have h52 : 28 ≠ v.index 52 := by rw [cv.pointers.2.2]; omega
  refine ⟨by simpa [Nat.add_assoc] using cz, ?_, ?_, ?_⟩
  · simp [z, u, v, pairState, h.row]
  · simp [z, u, v, pairState, h.step]
  · change 28 ≠ t.index 51 at h51
    change 28 ≠ t.index 52 at h52
    simpa [z, u, v, pairState, h51, h52] using h.raw

private structure RowAt {I : Instance} (Q : Preparation I true) (W : ℕ) (s : Mem)
    (i : ℕ) (t : Mem) : Prop where
  core : Core Q W s (i * Q.prepared.m) (rank Q (i * Q.keptCount)) t
  row : t.index 50 = i
  source : t.index 36 = V5RowsRAM.addr 6 I.m i 0

private theorem row_correct {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    {Q : Preparation (V5Preparation.integral hn a b) true} {s t : Mem}
    (hQ : Q.IsPreparation) (entry : Entry Q s) (room : Room Q W)
    (i : Fin n) (h : RowAt Q W s i.val t) :
    ∃ u l, l ≤ 16 + Q.keptCount * (18 + 8*m) + 12*n + 8*m ∧
      Block.Eval (Safe W) row t l u ∧ RowAt Q W s (i.val+1) (u.putIndex 50 (u.index 50 + 1)) := by
  obtain ⟨high, _, ksep, sep⟩ := entry.2.2.2.1
  have hi : 41 ≤ s.index 43 := by omega
  have hw : 41 ≤ s.index 11 := by omega
  let is : List Instr := [.copy 28 0, .addrConst 45 0, .addrCopy 46 31]
  let v := is.foldl next t
  have ev := straight_correct W t is h.core.safe (by simp [is, checks, check, defined])
  have ctrl : Controls t v := by
    constructor
    · intro q he
      simp only [ctrlI, not_or] at he
      simp [v, is, next, he.2.1, he.2.2.1]
    · intro q he
      simp only [ctrlD, not_or] at he
      simp [v, is, next, he.2.1]
  have cv := h.core.move ev.safe_end ctrl hi hw
  let I := KeptAt (W := W) Q s i
  have I₀ : I 0 (v.putIndex 47 0) := by
    have cc := cv.move (cv.safe.putIndex 47 0) (Controls.putIndex v 0 (by simp [ctrlI] : ctrlI 47)) hi hw
    refine ⟨by simpa using cc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v, is, next, h.row]
    · simp
    · have h31 := h.core.indexFrame 31 (by simp [frameIndex])
      simp [v, is, next, h31]
    · simp [v, is, next, h.source]
    · simp [v, is, next, h.core.constants.1]
    · simp [v, is, next]
    · intro g _
      simp [v, is, next]
  have hI (j : ℕ) (z : Mem) (hz : I j z) : Safe W z ∧ z.index 47 = j ∧ z.index 38 = Q.keptCount :=
    ⟨hz.core.safe, hz.step, (hz.core.indexFrame 38 (by simp [frameIndex])).trans entry.2.2.1⟩
  obtain ⟨u, l, hl, eu, hu⟩ := Block.Eval.forRange_invariant 47 38 Q.keptCount (15 + 8*m) I v ev.safe_end I₀ hI
    (fun j hj z hz => kept_step hQ entry room i ⟨j,hj⟩ hz)
  let J := AuxAt Q W s u i
  have J₀ : J 0 (u.putIndex 48 0) := by
    have cc := hu.core.move (hu.core.safe.putIndex 48 0) (Controls.putIndex u 0 (by simp [ctrlI] : ctrlI 48)) hi hw
    refine ⟨by simpa [Nat.add_mul] using cc, ?_, ?_, ?_⟩
    · simpa using hu.row
    · simp
    · simp
  have hJ (j : ℕ) (z : Mem) (hz : J j z) : Safe W z ∧ z.index 48 = j ∧ z.index 30 = n :=
    ⟨hz.core.safe, hz.step, (hz.core.indexFrame 30 (by simp [frameIndex])).trans entry.1⟩
  obtain ⟨x, c, hc, ex, hx⟩ := Block.Eval.forRange_invariant 48 30 n 9 J u hu.core.safe J₀ hJ
    (fun j hj z hz => aux_step hQ hi sep i ⟨j,hj⟩ hz)
  have x4 := (hx.core.indexFrame 4 (by simp [frameIndex])).trans entry.2.1
  have raw : x.index 36 = V5RowsRAM.addr 6 m i.val (x.index 45) := by rw [hx.raw.1, hx.raw.2.1, hu.addr]
  have scalar : x.data 28 = (x.index 45 : ℚ) := by rw [hx.raw.2.2, hx.raw.2.1, hu.scalar]
  have cursor : x.index 45 ≤ m := hx.raw.2.1.symm ▸ hu.cursor
  have es := skip_tail x hx.core.safe hx.core.constants.2.1 scalar cursor x4 room.2.2.2.1
  let y := advanced x (m - x.index 45)
  let z := y.putIndex 50 (y.index 50 + 1)
  have cy := hx.core.move es.safe_end (Controls.afterAdvance _ _) hi hw
  have cz := cy.move (cy.safe.putIndex 50 (y.index 50 + 1))
    (Controls.putIndex y (y.index 50 + 1) (by simp [ctrlI] : ctrlI 50)) hi hw
  have yraw : y.index 36 = V5RowsRAM.addr 6 m (i.val+1) 0 := by
    simp only [y, advanced, Memory.putIndex_same, raw, V5RowsRAM.addr, Nat.add_zero, Nat.add_mul, Nat.one_mul]
    omega
  have charge : 3 + (l + (c + ((m - x.index 45)*8 + 1))) ≤
      16 + Q.keptCount * (18 + 8*m) + 12*n + 8*m := by
    rw [show 15 + 8*m + 3 = 18 + 8*m by omega] at hl
    omega
  refine ⟨y, _, charge, ev.seq (eu.seq (ex.seq es)), ?_⟩
  change RowAt Q W s (i.val+1) z
  refine ⟨?_, by simp [z, y, advanced, hx.row], by simpa [z] using yraw⟩
  simpa [Preparation.prepared, Nat.add_mul, Nat.add_assoc] using cz

private theorem size_correct {W n k : ℕ} (u : Mem) (hu : Safe W u)
    (rows : u.index 30 = n) (cols : u.index 6 = k) :
    ∃ t c, c ≤ 4*n + 2 ∧ Block.Eval (Safe W) (.forRange 53 30 (.op (.incr 6 6))) u c t ∧
      t.index 6 = k + n ∧ t.data = u.data ∧
      ∀ q, q ≠ 6 → q ≠ 53 → t.index q = u.index q := by
  let I (i : ℕ) (t : Mem) := Safe W t ∧ t.index 53 = i ∧ t.index 6 = k + i ∧ t.data = u.data ∧
    ∀ q, q ≠ 6 → q ≠ 53 → t.index q = u.index q
  have h₀ : I 0 (u.putIndex 53 0) := by
    refine ⟨hu.putIndex _ _, by simp, by simp [cols], rfl, ?_⟩
    intro q _ hq
    simp [hq]
  have hI (i : ℕ) (t : Mem) (h : I i t) : Safe W t ∧ t.index 53 = i ∧ t.index 30 = n :=
    ⟨h.1, h.2.1, (h.2.2.2.2 _ (by decide) (by decide)).trans rows⟩
  obtain ⟨t, c, hc, r, ht⟩ := Block.Eval.forRange_invariant 53 30 n 1 I u hu h₀ hI (by
    intro i _ v hv
    let w := v.putIndex 6 (v.index 6 + 1)
    have sw : Safe W w := hv.1.putIndex _ _
    refine ⟨w, 1, le_rfl, Block.Eval.op_incr v 6 6 hv.1 sw, ?_⟩
    refine ⟨sw.putIndex _ _, by simp [w, hv.2.1], by simp [w, hv.2.2.1, Nat.add_assoc], hv.2.2.2.1, ?_⟩
    intro q h6 h53
    simpa [w, h6, h53] using hv.2.2.2.2 q h6 h53)
  exact ⟨t, c, by omega, r, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩

private theorem setup_correct {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    {Q : Preparation (V5Preparation.integral hn a b) true} {s : Mem}
    (safe : Safe W s) (entry : Entry Q s) (room : Room Q W) :
    ∃ t l, l ≤ 16 + 4*n ∧ Block.Eval (Safe W) setup s l t ∧
      Core Q W s 0 (rank Q 0) t ∧ t.index 36 = 6 := by
  let is : List Instr := [.const 0 0, .const 4 1, .copy 8 16, .const 40 (1 / 4),
    .addrCopy 6 38, .addrCopy 8 30, .addrConst 28 0, .addrConst 36 6,
    .addrCopy 41 30, .addrCopy 42 4, .addrCopy 44 31, .addrConst 49 0,
    .addrCopy 51 43, .addrCopy 52 11]
  let u := is.foldl next s
  obtain ⟨r0,r1,r4,_,_,_⟩ := room
  have r4' : RAM.ratBits ((4 : ℚ)⁻¹) ≤ W := by simpa only [one_div] using r4
  have eu := straight_correct W s is safe (by simp [is, checks, check, defined, r0, r1, r4'])
  obtain ⟨t,c,hc,et,dim,td,ti⟩ := size_correct (n := n) (k := Q.keptCount) u eu.safe_end
    (by simp [u, is, next, entry.1]) (by simp [u, is, next, entry.2.2.1])
  have ptr : t.index 36 = 6 := by simp [ti 36 (by decide) (by decide), u, is, next]
  refine ⟨t, 14+c, by omega, eu.seq et, ?_, ptr⟩
  have IX (q : ℕ) (h : frameIndex q) : t.index q = s.index q := by
    have q6 : q ≠ 6 := h.1
    have q53 : q ≠ 53 := by simp only [frameIndex] at h; omega
    rw [ti q q6 q53]
    simp only [frameIndex] at h
    simp [u, is, next, q6, show q ≠ 8 by omega, show q ≠ 28 by omega, show q ≠ 36 by omega,
      show q ≠ 41 by omega, show q ≠ 42 by omega, show q ≠ 44 by omega,
      show q ≠ 49 by omega, show q ≠ 51 by omega, show q ≠ 52 by omega]
  refine ⟨et.safe_end, ?_, IX, ?_, ?_, ?_, by simp, ?_, ?_⟩
  · simp [Preparation.prepared, ti 8 (by decide) (by decide), ti 41 (by decide) (by decide),
      ti 42 (by decide) (by decide), ti 44 (by decide) (by decide), dim, u, is, next, entry.1, entry.2.1]
  · intro q hq _
    simp only [scratch, not_or] at hq
    simp [td, u, is, next, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.2.2.2.2]
  · simp [td, u, is, next]
  · simp [ti 28 (by decide) (by decide), ti 51 (by decide) (by decide), ti 52 (by decide) (by decide), u, is, next]
  · simp [ti 49 (by decide) (by decide), rank, u, is, next]
  · simp [td, rank, u, is, next, entry.2.2.2.2.2.2]

theorem block_correct_with_key_base {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (hQ : Q.IsPreparation)
    (s : Mem) (safe : Safe W s) (entry : Entry Q s) (room : Room Q W) :
    ∃ t k, k ≤ cost n m Q.keptCount ∧ Block.Eval (Safe W) block s k t ∧
      Output Q s t ∧ t.index 44 = s.index 31 := by
  obtain ⟨u, c, hc, es, cu, ru⟩ := setup_correct safe entry room
  let I := RowAt Q W s
  obtain ⟨h31, _, h43, h11⟩ := entry.2.2.2.1
  have high : 41 ≤ s.index 43 := by omega
  have highW : 41 ≤ s.index 11 := by omega
  have init : I 0 (u.putIndex 50 0) := by
    have cc := cu.move (cu.safe.putIndex 50 0) (Controls.putIndex u 0 (by simp [ctrlI] : ctrlI 50)) high highW
    exact ⟨by simpa using cc, by simp, by simp [ru, V5RowsRAM.addr]⟩
  have ih (i : ℕ) (t : Mem) (ht : I i t) : Safe W t ∧ t.index 50 = i ∧ t.index 30 = n :=
    ⟨ht.core.safe, ht.row, (ht.core.indexFrame 30 (by simp [frameIndex])).trans entry.1⟩
  let B := 16 + Q.keptCount * (18 + 8*m) + 12*n + 8*m
  obtain ⟨t, l, hl, el, ht⟩ := Block.Eval.forRange_invariant 50 30 n B I u es.safe_end init ih
    (fun j hj z hz => row_correct hQ entry room ⟨j,hj⟩ hz)
  have costLe : c+l ≤ cost n m Q.keptCount := by
    have hmono : n*(B+3) ≤ n*(20 + Q.keptCount*(20+8*m) + 20*n + 8*m) := by
      apply Nat.mul_le_mul_left n
      have hmod := Nat.mul_le_mul_left Q.keptCount (show 18 + 8*m ≤ 20 + 8*m by omega)
      dsimp [B]; omega
    unfold cost
    omega
  refine ⟨t, c+l, costLe, es.seq el,
    ⟨?_, ht.core.header.1, ht.core.header.2.1, ht.core.pointers.1,
     ht.core.positive.trans (rank_end Q), ht.core.indexFrame, ?_⟩, ht.core.header.2.2.2.2⟩
  · intro wt
    have im := ht.core.indexFrame 43 (by simp [frameIndex])
    have wk := ht.core.indexFrame 11 (by simp [frameIndex])
    have kk := ht.core.indexFrame 38 (by simp [frameIndex])
    refine ⟨⟨ht.core.header.2.2.1, ht.core.header.2.2.2.1, kk.trans entry.2.2.1, ?_, ?_⟩, ?_⟩
    · intro i g
      change t.data (t.index 43 + i.val * Q.prepared.m + g.val) = Q.prepared.v i g
      rw [im, Nat.add_assoc]
      exact ((ht.core.written _ (offset_bound i g)).1).trans (vals_at Q i g)
    · intro j
      change t.data (t.index 44 + j.val) = _
      have hlt := j.isLt
      rw [ht.core.header.2.2.2.2, ht.core.dataFrame _ (by simp only [scratch]; omega)
        ⟨.inl (by omega), .inl (by omega)⟩]
      exact entry.2.2.2.2.2.1 j
    · intro i g
      change t.data (t.index 11 + i.val * Q.prepared.m + g.val) = Q.prepared.v i g
      rw [wk, Nat.add_assoc]
      exact ((ht.core.written _ (offset_bound i g)).2).trans (vals_at Q i g)
  · intro q hs hi hw
    exact ht.core.dataFrame q hs ⟨hi,hw⟩

theorem block_correct {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (hQ : Q.IsPreparation)
    (s : Mem) (safe : Safe W s) (entry : Entry Q s) (room : Room Q W) :
    ∃ t k, k ≤ cost n m Q.keptCount ∧ Block.Eval (Safe W) block s k t ∧ Output Q s t := by
  obtain ⟨t, k, hcost, hrun, houtput, _⟩ := block_correct_with_key_base Q hQ s safe entry room
  exact ⟨t, k, hcost, hrun, houtput⟩

theorem run_prepared_with_key_base {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (hQ : Q.IsPreparation)
    (s : Mem) (safe : Safe W s) (entry : Entry Q s)
    (hw : V5ScalarEnvelope.width V5ScalarEnvelope.Q a b ≤ W) :
    ∃ t, fragment.Run (fun q => RAM.ratBits q ≤ W) s (cost n m Q.keptCount) t ∧
      Output Q s t ∧ t.index 44 = s.index 31 := by
  obtain ⟨t, k, hk, run, hout, hkey⟩ :=
    block_correct_with_key_base Q hQ s safe entry (scalar_room Q hQ hw)
  exact ⟨t, (Fragment.Run.ofBlock run).mono hk, hout, hkey⟩

theorem run_prepared {n m W : ℕ} {hn : 0 < n} {a b : Table n m}
    (Q : Preparation (V5Preparation.integral hn a b) true) (hQ : Q.IsPreparation)
    (s : Mem) (safe : Safe W s) (entry : Entry Q s)
    (hw : V5ScalarEnvelope.width V5ScalarEnvelope.Q a b ≤ W) :
    ∃ t, fragment.Run (fun q => RAM.ratBits q ≤ W) s (cost n m Q.keptCount) t ∧ Output Q s t := by
  obtain ⟨t, k, hk, run, ht⟩ := block_correct Q hQ s safe entry (scalar_room Q hQ hw)
  exact ⟨t, (Fragment.Run.ofBlock run).mono hk, ht⟩

end EF1FPO.V5PrepareTableRAM
