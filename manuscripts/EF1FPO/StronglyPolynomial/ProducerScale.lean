import EF1FPO.StronglyPolynomial.ProducerComposition
import EF1FPO.StronglyPolynomial.RowsRAMSpec

/-! Public boot input alignment and the staged native row-output convention. -/

set_option autoImplicit false

namespace EF1FPO.V5ProducerScale

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape
open V5ProducerComposition

structure Ports where
  agents : ℕ
  originalGoods : ℕ
  kept : ℕ
  immutableBase : ℕ
  keptBase : ℕ
  weightCell : ℕ → ℕ

def immutableCell (ports : Ports) (s : Memory ℚ) (cols i g : ℕ) : ℕ :=
  s.index ports.immutableBase + i * cols + g

def keyCell (ports : Ports) (s : Memory ℚ) (g : ℕ) : ℕ := s.index ports.keptBase + g

def workingCell (s : Memory ℚ) (cols i g : ℕ) : ℕ := s.index 11 + i * cols + g

def StaticAt (ports : Ports) {I : Instance} (P : Preparation I true) (s : Memory ℚ) : Prop :=
  s.index ports.agents = I.n ∧ s.index ports.originalGoods = I.m ∧ s.index ports.kept = P.keptCount ∧
  (∀ i g, s.data (immutableCell ports s P.prepared.m i.val g.val) = P.prepared.v i g) ∧
  ∀ k, s.data (keyCell ports s k.val) = ((P.keptGood k).val : ℚ)

def WorkingAt {I : Instance} (P : Preparation I true) (s : Memory ℚ) : Prop :=
  ∀ i g, s.data (workingCell s P.prepared.m i.val g.val) = P.prepared.v i g

def representation (ports : Ports) : Representation where
  scaledCell := V5RowsRAM.addr 6
  scaledAux I s := s.index 4 = I.m
  prepared P s := StaticAt ports P s ∧ WorkingAt P s
  weighted P q s := StaticAt ports P s ∧ ∀ i, s.data (ports.weightCell i.val) = q i

def StaticFrame (ports : Ports) {I : Instance} (P : Preparation I true)
    (s t : Memory ℚ) : Prop :=
  (∀ r, r = ports.agents ∨ r = ports.originalGoods ∨ r = ports.kept ∨
    r = ports.immutableBase ∨ r = ports.keptBase → t.index r = s.index r) ∧
  (∀ (i : P.prepared.Agent) (g : P.prepared.Good),
    t.data (immutableCell ports s P.prepared.m i.val g.val) =
      s.data (immutableCell ports s P.prepared.m i.val g.val)) ∧
  ∀ (k : Fin P.keptCount), t.data (keyCell ports s k.val) = s.data (keyCell ports s k.val)

def publicMemory {n m : ℕ} (a b : Table n m) : Memory ℚ :=
  V5RamBridge.initial n m (V5RamBridge.input a b)

def NumAt {n m : ℕ} (a : Table n m) (s : Memory ℚ) : Prop :=
  ∀ i g, V5RowRAM.num 4 (V5RowsRAM.sourceView s m i.val) g.val = (a i g : ℚ)

def DenAt {n m : ℕ} (b : Table n m) (s : Memory ℚ) : Prop :=
  ∀ i g, V5RowRAM.den 4 (V5RowsRAM.sourceView s m i.val) g.val = (b i g : ℚ)

def RowsRun (Q : Polynomial ℕ) : Prop :=
  ∀ {n m W : ℕ} (a b : Table n m) (s : Memory ℚ), Safe W s → Width Q a b ≤ W →
    V5RowsRAM.Entry s n m → (∀ i g, 0 < b i g) → NumAt a s → DenAt b s →
    ∃ t, V5RowsRAM.fragment.Run (fun q => RAM.ratBits q ≤ W) s (V5RowsRAM.cost n m) t ∧
      V5RowsRAM.RowsAt (fun q => RAM.ratBits q ≤ W) s n m n t


private theorem uniformFlatten {α : Type} {n k : ℕ} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = k) (i : Fin n) (j : ℕ) (hj : j < k) :
    (List.ofFn f).flatten[i.val * k + j]? = (f i)[j]? := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      exact List.getElem?_append_left (by rw [hlen]; exact hj)
    | succ i =>
      have hle : (f 0).length ≤ i.succ.val * k + j := by
        rw [hlen]
        simp only [Fin.val_succ, Nat.succ_mul]
        omega
      rw [List.getElem?_append_right hle, hlen 0]
      have hshift : i.succ.val * k + j - k = i.val * k + j := by
        simp only [Fin.val_succ, Nat.succ_mul]
        omega
      rw [hshift]
      exact ih (fun i => f i.succ) (fun i => hlen i.succ) i

private def rowInput {n m : ℕ} (a b : Table n m) (i : Fin n) : List ℚ :=
  (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten

private theorem rowInput_length {n m : ℕ} (a b : Table n m) (i : Fin n) :
    (rowInput a b i).length = 2 * m := by
  simp [rowInput, List.map_ofFn, Function.comp_def, Nat.mul_comm]

theorem input_pair {n m : ℕ} (a b : Table n m) (i : Fin n) (g : Fin m) (d : Fin 2) :
    (V5RamBridge.input a b)[2 * (i.val * m + g.val) + d.val]? =
      some (if d.val = 0 then (a i g : ℚ) else (b i g : ℚ)) := by
  have hidx : 2 * (i.val * m + g.val) + d.val = i.val * (2 * m) + (g.val * 2 + d.val) := by ring
  rw [hidx]
  change (List.ofFn fun i => rowInput a b i).flatten[i.val * (2 * m) + (g.val * 2 + d.val)]? = _
  rw [uniformFlatten _ (rowInput_length a b) i _ (by have := g.isLt; have := d.isLt; omega)]
  unfold rowInput
  rw [uniformFlatten (k := 2) (fun j : Fin m => [(a i j : ℚ), (b i j : ℚ)])
    (fun _ => rfl) g d.val d.isLt]
  by_cases hd : d.val = 0
  · simp [hd]
  · have hd' : d.val = 1 := by have := d.isLt; omega
    simp [hd']

theorem boot_alignment {n m : ℕ} (a b : Table n m) : V5RowsRAM.Entry (publicMemory a b) n m ∧
    NumAt a (publicMemory a b) ∧ DenAt b (publicMemory a b) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change (publicMemory a b).index (Odd.slot 0) = 2 * n + 1
    rw [publicMemory, V5RamBridge.initial, Odd.index_slot] <;> rfl
  · change (publicMemory a b).index (Odd.slot 1) = 2 * m + 1
    rw [publicMemory, V5RamBridge.initial, Odd.index_slot] <;> rfl
  · intro i g
    change (publicMemory a b).data (V5RowsRAM.addr 1 m i.val 0 + 4 * g.val) = _
    have ha : V5RowsRAM.addr 1 m i.val 0 + 4 * g.val = Odd.slot (2 * (i.val * m + g.val)) := by
      dsimp [V5RowsRAM.addr, Odd.slot]
      ring
    rw [ha, publicMemory, V5RamBridge.initial, Odd.data_slot]
    change ((V5RamBridge.input a b)[2 * (i.val * m + g.val)]?).getD 0 = _
    simpa using congrArg (fun x : Option ℚ => x.getD 0) (input_pair a b i g (0 : Fin 2))
  · intro i g
    change (publicMemory a b).data (V5RowsRAM.addr 3 m i.val 0 + 4 * g.val) = _
    have ha : V5RowsRAM.addr 3 m i.val 0 + 4 * g.val = Odd.slot (2 * (i.val * m + g.val) + 1) := by
      dsimp [V5RowsRAM.addr, Odd.slot]
      ring
    rw [ha, publicMemory, V5RamBridge.initial, Odd.data_slot]
    change ((V5RamBridge.input a b)[2 * (i.val * m + g.val) + 1]?).getD 0 = _
    simpa using congrArg (fun x : Option ℚ => x.getD 0) (input_pair a b i g (1 : Fin 2))

theorem weighted_of_frame (ports : Ports) {I : Instance} (P : Preparation I true)
    (q : P.prepared.Agent → ℚ) (s t : Memory ℚ) (h : (representation ports).prepared P s)
    (hf : StaticFrame ports P s t) (hw : ∀ i, t.data (ports.weightCell i.val) = q i) :
    (representation ports).weighted P q t := by
  obtain ⟨hn, hm, hk, hvals, hkeys⟩ := h.1
  have hbase := hf.1 ports.immutableBase (by simp)
  have hkbase := hf.1 ports.keptBase (by simp)
  refine ⟨⟨(hf.1 ports.agents (by simp)).trans hn, (hf.1 ports.originalGoods (by simp)).trans hm,
    (hf.1 ports.kept (by simp)).trans hk, ?_, ?_⟩, hw⟩
  · intro i g
    simpa only [immutableCell, hbase] using (hf.2.1 i g).trans (hvals i g)
  · intro k
    simpa only [keyCell, hkbase] using (hf.2.2 k).trans (hkeys k)

private theorem cost_bound (n m : ℕ) : V5RowsRAM.cost n m ≤ RAM.polyBound 59 2 (n + m) := by
  let N := n + m + 1
  have hn : n ≤ N := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [N]; omega
  have hp : 1 ≤ N := by dsimp [N]; omega
  have hn₂ : n ≤ N * N := by simpa using Nat.mul_le_mul hn hp
  have hm₂ : m ≤ N * N := by simpa using Nat.mul_le_mul hm hp
  have h₁ : 1 ≤ N * N := by simpa using Nat.mul_le_mul hp hp
  have hnm := Nat.mul_le_mul hn hm
  change 9 + 5 * m + n * (16 + 29 * m) ≤ 59 * N ^ 2
  calc
    _ = 9 * 1 + 5 * m + 16 * n + 29 * (n * m) := by ring
    _ ≤ 9 * (N * N) + 5 * (N * N) + 16 * (N * N) + 29 * (N * N) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₁)
        (Nat.mul_le_mul_left _ hm₂)) (Nat.mul_le_mul_left _ hn₂)) (Nat.mul_le_mul_left _ hnm)
    _ = _ := by ring

private theorem rows_fixed : V5RowsRAM.fragment.FixedAccess := by
  unfold V5RowsRAM.fragment V5RowsRAM.body V5RowRAM.fragment
  infer_instance

def stage (Q : Polynomial ℕ) : Stage := ⟨V5RowsRAM.fragment, 59, 2, Q, rows_fixed⟩

private theorem row_value {n m : ℕ} (hn : 0 < n) (a b : Table n m) (s : Memory ℚ)
    (hnum : NumAt a s) (hden : DenAt b s) (i : Fin n) (g : Fin m) :
    V5RowsRAM.value s m i.val g.val =
      (V5Preparation.rowDen b i : ℚ) * (V5Preparation.input hn a b).v i g := by
  have hprod : V5RowRAM.product 4 (V5RowsRAM.sourceView s m i.val) m =
      (V5Preparation.rowDen b i : ℚ) := by
    simp only [V5RowRAM.product, V5Preparation.rowDen, Nat.cast_prod]
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun k _ => hden i k
  unfold V5RowsRAM.value V5RowRAM.value
  rw [hnum i g, hden i g, hprod]
  change (a i g : ℚ) * ((V5Preparation.rowDen b i : ℚ) / (b i g : ℚ)) =
    (V5Preparation.rowDen b i : ℚ) * ((a i g : ℚ) / (b i g : ℚ))
  rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (a i g : ℚ)]

/-- Only the whole-row native replay remains a hypothesis; boot and result layout
are inferred from the public memory and the checked arithmetic meaning of each row. -/
theorem scaleSound_of_rowsRun (ports : Ports) (Q : Polynomial ℕ) (native : RowsRun Q) :
    ScaleSound (representation ports) (stage Q) := by
  intro n m hn a b hb W hQ s hs
  obtain ⟨he, hnum, hden⟩ := boot_alignment a b
  obtain ⟨t, ht, hrows⟩ := native a b (publicMemory a b) hs hQ he hb hnum hden
  refine ⟨t, ht.mono (cost_bound n m), ?_⟩
  apply integralAt_of_rowProducts hn a b hb (representation ports) t hrows.width
  intro i g
  exact (hrows.written i.val i.isLt g.val g.isLt).trans
    (row_value hn a b (publicMemory a b) hnum hden i g)

end EF1FPO.V5ProducerScale
