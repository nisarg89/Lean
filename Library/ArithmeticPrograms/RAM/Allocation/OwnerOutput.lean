import ArithmeticPrograms.RAM.Allocation.Bridge
import ArithmeticPrograms.RAM.RationalHeight
import OAI.Optimization.LinearProgramming.RAM.StrideCopy

/-! Compact a separate owner buffer into the public scalar output window. -/

set_option autoImplicit false

namespace EF1FPO.V5OwnerOutputRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable

/-- Six consecutive address-bank slots, independent of instance dimensions. -/
structure Layout where
  first : ℕ

def Layout.base (L : Layout) : ℕ := L.first
def Layout.dim (L : Layout) : ℕ := L.first + 1
def Layout.src (L : Layout) : ℕ := L.first + 2
def Layout.dst (L : Layout) : ℕ := L.first + 3
def Layout.counter (L : Layout) : ℕ := L.first + 4
def Layout.tail (L : Layout) : ℕ := L.first + 5

def addressFrame (L : Layout) (m u : Memory ℚ) : Prop :=
  ∀ r, r ≠ L.src → r ≠ L.dst → r ≠ L.counter → r ≠ L.tail → u.index r = m.index r

def advance (ptr stride : ℕ) : Block :=
  Block.straight (List.replicate stride (.incr ptr ptr))

/-- Use scalar 0 as load scratch while copying owners 1..m-1, then write owner 0. -/
def positiveBlock (L : Layout) (stride : ℕ) : Block :=
  .seq (.op (.addrCopy L.src L.base)) <| .seq (advance L.src stride) <|
  .seq (.op (.incr L.dst L.dst)) <| .seq (.op (.decr L.tail L.dim)) <|
  .seq (StrideCopy.block false L.src L.dst L.counter L.tail 0 stride 1)
    (.op (.load 0 L.base))

def block (L : Layout) (stride : ℕ) : Block :=
  .seq (.op (.addrConst L.dst 0)) (.branch (.addrLT L.dst L.dim) (positiveBlock L stride) .skip)

def fragment (L : Layout) (stride : ℕ) : Fragment := .ofBlock (block L stride)

def cost (stride m : ℕ) : ℕ := m * (stride + 6) + 3

def buffered {n m : ℕ} (L : Layout) (stride : ℕ) (s : Memory ℚ)
    (owners : Fin m → Fin n) : Prop :=
  ∀ g, s.data (s.index L.base + stride * g.val) = ((owners g).val : ℚ)


instance (L : Layout) (stride : ℕ) : (fragment L stride).FixedAccess := by
  unfold fragment
  infer_instance

private theorem advance_correct (ptr stride : ℕ) (s : Memory ℚ) (P : ℚ → Prop)
    (safe : s.AllData P) :
    Block.Eval (Memory.AllData P) (advance ptr stride) s stride
      (s.putIndex ptr (s.index ptr + stride)) := by
  induction stride generalizing s with
  | zero =>
    have h : s.putIndex ptr (s.index ptr + 0) = s := by
      cases s
      simp [Memory.putIndex, Function.update_eq_self]
    rw [h]
    exact .skip safe
  | succ j ih =>
    let t := s.putIndex ptr (s.index ptr + 1)
    have ht : t.AllData P := safe.putIndex ptr _
    have e := Block.Eval.op_incr s ptr ptr safe ht
    have e' := ih t ht
    have eq : t.putIndex ptr (t.index ptr + j) = s.putIndex ptr (s.index ptr + (j + 1)) := by
      simp [t, Memory.putIndex, Function.update_idem, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [eq] at e'
    simpa only [advance, List.replicate_succ, Block.straight, Nat.one_add] using e.seq e'

private theorem positive_correct (L : Layout) (stride m : ℕ) (s : Memory ℚ) (P : ℚ → Prop)
    (safe : s.AllData P) (dim : s.index L.dim = m) (separated : m ≤ s.index L.base)
    (hpos : 0 < m) (dst : s.index L.dst = 0) :
    ∃ u, Block.Eval (Memory.AllData P) (positiveBlock L stride) s
        (1 + (stride + (1 + (1 + ((m - 1) * (stride + 1 + 5) + 2 + 1))))) u ∧
      (∀ j < m, u.data j = s.data (s.index L.base + stride * j)) ∧
      (∀ j, m ≤ j → u.data j = s.data j) ∧ addressFrame L s u := by
  let a := s.putIndex L.src (s.index L.base)
  let b := a.putIndex L.src (a.index L.src + stride)
  let c := b.putIndex L.dst (b.index L.dst + 1)
  let d := c.putIndex L.tail (c.index L.dim - 1)
  have ha : a.AllData P := safe.putIndex L.src _
  have hb : b.AllData P := ha.putIndex L.src _
  have hc : c.AllData P := hb.putIndex L.dst _
  have hd : d.AllData P := hc.putIndex L.tail _
  have ea := Block.Eval.op_addrCopy s L.src L.base safe ha
  have eb := advance_correct L.src stride a P ha
  have ec := Block.Eval.op_incr b L.dst L.dst hb hc
  have ed := Block.Eval.op_decr c L.tail L.dim hc hd
  have srcEq : d.index L.src = s.index L.base + stride := by
    dsimp only [d, c, b, a]
    simp (disch := omega) [Layout.src, Layout.dst, Layout.tail]
  have dstEq : d.index L.dst = 1 := by
    dsimp only [d, c, b, a]
    simp (disch := omega) [Layout.dst, Layout.src, Layout.tail,
      show s.index (L.first + 3) = 0 from dst]
  have lenEq : d.index L.tail = m - 1 := by
    dsimp only [d, c, b, a]
    simp (disch := omega) [Layout.dim, Layout.dst, Layout.src, Layout.tail,
      show s.index (L.first + 1) = m from dim]
  have regs : [L.src, L.dst, L.counter, L.tail].Nodup := by
    simp (disch := omega) [Layout.src, Layout.dst, Layout.counter, Layout.tail]
  have hsrc (j : ℕ) (_ : j < m - 1) : StrideCopy.address false (d.index L.src) stride j ≠ 0 := by
    simp only [StrideCopy.address_forward, srcEq]
    omega
  have hdst (j : ℕ) (_ : j < m - 1) : StrideCopy.address false (d.index L.dst) 1 j ≠ 0 := by
    simp [dstEq]
  have hread (i j : ℕ) (hij : i < j) (hj : j < m - 1) :
      StrideCopy.address false (d.index L.dst) 1 i ≠
        StrideCopy.address false (d.index L.src) stride j := by
    simp only [StrideCopy.address_forward, Nat.one_mul, srcEq, dstEq]
    omega
  obtain ⟨v, ev, hv, hframe, _, _, _, hif⟩ := StrideCopy.block_correct P d false
    L.src L.dst L.counter L.tail 0 stride 1 (m - 1) hd lenEq regs (by decide)
    (by simp) hsrc hdst hread
  have dData : d.data = s.data := rfl
  have dframe : addressFrame L s d := by
    intro r rs rd _ rt
    simp [d, c, b, a, rs, rd, rt]
  have fbase : v.index L.base = s.index L.base := by
    have hs : L.base ≠ L.src := by unfold Layout.base Layout.src; omega
    have hd' : L.base ≠ L.dst := by unfold Layout.base Layout.dst; omega
    have hc' : L.base ≠ L.counter := by unfold Layout.base Layout.counter; omega
    have ht : L.base ≠ L.tail := by unfold Layout.base Layout.tail; omega
    exact (hif _ hs hd' hc').trans (dframe _ hs hd' hc' ht)
  have copyZero : v.data (v.index L.base) = s.data (s.index L.base) := by
    rw [fbase]
    have he := hframe (s.index L.base) (by omega) (fun j hj => by
      simp only [StrideCopy.address_forward, dstEq, Nat.one_mul]
      omega)
    exact he.trans (congrFun dData _)
  let u := v.putData 0 (v.data (v.index L.base))
  have eu := Block.Eval.op_load v 0 L.base ev.safe_end (ev.safe_end.putData 0 (ev.safe_end _))
  refine ⟨u, ea.seq (eb.seq (ec.seq (ed.seq (ev.seq eu)))), ?_, ?_, ?_⟩
  · intro j hj
    by_cases hj0 : j = 0
    · subst j
      simpa [u] using copyZero
    · have jlt : j - 1 < m - 1 := by omega
      have jadd : j = 1 + (j - 1) := by omega
      rw [show u.data j = v.data j from Memory.putData_ne _ hj0 _]
      specialize hv (j - 1) jlt
      simp only [StrideCopy.address_forward, srcEq, dstEq, Nat.one_mul, dData] at hv
      rw [← jadd] at hv
      rw [hv]
      have hprod : stride * j = stride + stride * (j - 1) := by
        conv_lhs => rw [jadd]
        simp [Nat.mul_add]
      rw [hprod, Nat.add_assoc]
  · intro j hj
    rw [show u.data j = v.data j from Memory.putData_ne _ (by omega) _]
    have he := hframe j (by omega) (fun k hk => by
      simp only [StrideCopy.address_forward, dstEq, Nat.one_mul]
      omega)
    exact he.trans (congrFun dData _)
  · intro r rs rd rc rt
    exact (hif r rs rd rc).trans (dframe r rs rd rc rt)

theorem block_correct (L : Layout) (stride m : ℕ) (s : Memory ℚ) (P : ℚ → Prop)
    (safe : s.AllData P) (dim : s.index L.dim = m) (separated : m ≤ s.index L.base) :
    ∃ k ≤ cost stride m, ∃ u, Block.Eval (Memory.AllData P) (block L stride) s k u ∧
      (∀ j < m, u.data j = s.data (s.index L.base + stride * j)) ∧
      (∀ j, m ≤ j → u.data j = s.data j) ∧ addressFrame L s u := by
  let z := s.putIndex L.dst 0
  have sz : z.AllData P := safe.putIndex L.dst _
  have init := Block.Eval.op_addrConst s L.dst 0 safe sz
  have dst : z.index L.dst = 0 := by simp [z]
  have dimz : z.index L.dim = m := by
    have h : L.dim ≠ L.dst := by unfold Layout.dim Layout.dst; omega
    simpa [z, h] using dim
  have basez : z.index L.base = s.index L.base := by
    have h : L.base ≠ L.dst := by unfold Layout.base Layout.dst; omega
    simp [z, h]
  have zframe : addressFrame L s z := by intro r _ hr _ _; simp [z, hr]
  by_cases hpos : 0 < m
  · obtain ⟨u, run, hout, hfr, hif⟩ :=
      positive_correct L stride m z P sz dimz (basez.symm ▸ separated) hpos dst
    have test : (Cond.addrLT L.dst L.dim).test z = true := by simp [Cond.test, dst, dimz, hpos]
    refine ⟨_, ?_, u, init.seq (.branchTrue test run), ?_, hfr, ?_⟩
    · have he : m = (m - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      unfold cost
      conv_rhs => rw [he, Nat.add_mul]
      simp only [Nat.one_mul, show stride + 1 + 5 = stride + 6 by omega]
      omega
    · intro j hj
      simpa only [z, basez, Memory.putIndex_data] using hout j hj
    · intro r rs rd rc rt
      exact (hif _ rs rd rc rt).trans (zframe _ rs rd rc rt)
  · have hz : m = 0 := by omega
    have test : (Cond.addrLT L.dst L.dim).test z = false := by simp [Cond.test, dst, dimz, hz]
    exact ⟨2, by simp [cost, hz], z, init.seq (.branchFalse test (.skip sz)),
      fun j hj => (hpos (Nat.zero_le j |>.trans_lt hj)).elim, fun _ _ => rfl, zframe⟩

theorem cost_bound (stride n m : ℕ) : cost stride m ≤ RAM.polyBound (stride + 6) 1 (n + m) := by
  unfold cost RAM.polyBound
  rw [pow_one]
  calc
    m * (stride + 6) + 3 ≤ (m + 1) * (stride + 6) := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ (n + m + 1) * (stride + 6) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := Nat.mul_comm ..

theorem run_owners {n m : ℕ} (L : Layout) (stride : ℕ) (s : Memory ℚ) (P : ℚ → Prop)
    (safe : s.AllData P) (dim : s.index L.dim = m) (separated : m ≤ s.index L.base)
    (owners : Fin m → Fin n) (source : buffered L stride s owners) :
    ∃ u, (fragment L stride).Run P s (RAM.polyBound (stride + 6) 1 (n + m)) u ∧
      (∀ g, u.data g.val = ((owners g).val : ℚ)) ∧
      (∀ j, m ≤ j → u.data j = s.data j) ∧ addressFrame L s u := by
  obtain ⟨k, hk, u, h, hcorrect, hf, hi⟩ := block_correct L stride m s P safe dim separated
  exact ⟨u, (Fragment.Run.ofBlock h).mono (hk.trans (cost_bound stride n m)),
    fun g => (hcorrect g.val g.isLt).trans (source g), hf, hi⟩

theorem scalar_trace {n m W : ℕ} (L : Layout) (stride : ℕ) (s : Memory ℚ)
    (safe : RAM.scalarBound W (s.atPC 0)) (dim : s.index L.dim = m)
    (separated : m ≤ s.index L.base) (owners : Fin m → Fin n)
    (source : buffered L stride s owners) :
    ∃ k ≤ RAM.polyBound (stride + 6) 1 (n + m), ∃ tr : Fin (k + 1) → RAM.State ℚ,
      RAM.Trace ((fragment L stride).emit 0) (s.atPC 0) k tr ∧
      (∀ j, RAM.scalarBound W (tr j)) ∧
      ∀ g, (tr (Fin.last k)).data g.val = ((owners g).val : ℚ) := by
  obtain ⟨u, run, hout, _, _⟩ := run_owners L stride s (fun q => ratBits q ≤ W)
    safe dim separated owners source
  obtain ⟨k, hk, ex⟩ := run _ 0 (CodeAt.whole _)
  obtain ⟨tr, htrace, hend, hsafe⟩ := ex.to_trace
  exact ⟨k, hk, tr, htrace, hsafe, fun g => by rw [hend]; exact hout g⟩

theorem deploy {n m : ℕ} (a b : V5RamBridge.Table n m) (producer : Fragment)
    [producer.FixedAccess] (C E : ℕ) (Q : Polynomial ℕ) (L : Layout) (stride : ℕ)
    (s : Memory ℚ) (owners : Fin m → Fin n)
    (producerRun : producer.Run
      (fun q => RAM.ratBits q ≤ Q.eval (n + m + RAM.totalBits (V5RamBridge.input a b) + 1))
      (V5RamBridge.initial n m (V5RamBridge.input a b)) (RAM.polyBound C E (n + m)) s)
    (dim : s.index L.dim = m) (separated : m ≤ s.index L.base)
    (source : buffered L stride s owners) :
    let f := producer.seq (fragment L stride)
    let D := C + (stride + 6)
    let F := max E 1
    ∃ k ≤ (V5RamBridge.time f D F).eval (n + m), ∃ tr : Fin (k + 1) → RAM.State ℚ,
      RAM.Trace (V5RamBridge.program f D F) (RAM.start [n, m] (V5RamBridge.input a b)) k tr ∧
      (∀ t, RAM.scalarBound (Q.eval (n + m + RAM.totalBits (V5RamBridge.input a b) + 1)) (tr t)) ∧
      (tr (Fin.last k)).output.isSome = true ∧
      ∀ g, (tr (Fin.last k)).data g.val = ((owners g).val : ℚ) := by
  obtain ⟨u, hrun, hout, _, _⟩ := run_owners L stride s
    (fun q => RAM.ratBits q ≤ Q.eval (n + m + RAM.totalBits (V5RamBridge.input a b) + 1))
    producerRun.safe_end dim separated owners source
  exact V5RamBridge.deploy_owners a b (producer.seq (fragment L stride))
    (C + (stride + 6)) (max E 1) Q owners
    ((producerRun.seq hrun).mono (V5RamSize.polyBound_add_le C (stride + 6) E 1 (n + m))) hout

end EF1FPO.V5OwnerOutputRAM
