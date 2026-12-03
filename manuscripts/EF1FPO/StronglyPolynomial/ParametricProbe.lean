import EF1FPO.StronglyPolynomial.ParametricRAM
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! The native call boundary for one positive-root decision during parameter replay. -/

set_option autoImplicit false

namespace EF1FPO.V5ParametricProbe

open OAI.Optimization.LinearProgramming.RAM
open OAI.Optimization.LinearProgramming.RAM.Callable

structure Layout where
  base : ℕ

def Layout.best (L : Layout) : ℕ := L.base
def Layout.root (L : Layout) : ℕ := L.base + 1
def Layout.zeroReg (L : Layout) : ℕ := L.base + 2
def Layout.verdict (L : Layout) : ℕ := L.base + 3

structure Scratch where
  data : ℕ → Prop
  index : ℕ → Prop

def Scratch.Away (S : Scratch) (L : Layout) : Prop :=
  ¬S.data L.best ∧ ¬S.data L.root ∧ ¬S.data L.zeroReg

def Scratch.decisionWrites (S : Scratch) (L : Layout) (i : ℕ) : Prop :=
  i = L.verdict ∨ S.data i

def Scratch.probeWrites (S : Scratch) (L : Layout) (i : ℕ) : Prop :=
  i = L.best ∨ S.decisionWrites L i

/-- Return-time noninterference outside the declared write sets in each bank. -/
structure Frame (data index : ℕ → Prop) (m t : Memory ℚ) : Prop where
  data_eq : ∀ i, ¬data i → t.data i = m.data i
  index_eq : ∀ i, ¬index i → t.index i = m.index i

def Ready (L : Layout) (m : Memory ℚ) (r : ℚ) : Prop :=
  0 < r ∧ m.data L.root = r ∧ m.data L.zeroReg = 0

def verdictScalar (accept : Bool) : ℚ := if accept then 1 else 0

/-- The ordinary (non-parametric) routine consumes a prepared positive root.
    Scratch is caller-designated; the verdict is the sole public callee output. -/
structure DecisionSpec (L : Layout) (S : Scratch) (P : ℚ → Prop) (Pre : Memory ℚ → Prop)
    (decideRoot : ℚ → Bool) (body : Fragment) (cost : ℕ) : Prop where
  run : ∀ m r, Ready L m r → Pre m → (∀ i, P (m.data i)) →
    ∃ t, body.Run P m cost t ∧ t.data L.verdict = verdictScalar (decideRoot r) ∧
      Frame (S.decisionWrites L) S.index m t

def probe (L : Layout) (body : Fragment) : Fragment :=
  .seq body (.ofBlock (V5ParametricRAM.updateBest L.best L.root L.zeroReg L.verdict))

def formRoot (L : Layout) (productReg scale total oneReg : ℕ) : Block :=
  .seq (.op (.mul productReg scale total)) (.op (.div L.root oneReg productReg))


def probeFromSum (L : Layout) (productReg scale total oneReg : ℕ) (body : Fragment) : Fragment :=
  .seq (.ofBlock (formRoot L productReg scale total oneReg)) (probe L body)


instance (L : Layout) (body : Fragment) [body.FixedAccess] : (probe L body).FixedAccess := by
  unfold probe
  infer_instance

instance (L : Layout) (tmp scale total oneReg : ℕ) (body : Fragment) [body.FixedAccess] :
    (probeFromSum L tmp scale total oneReg body).FixedAccess := by
  unfold probeFromSum
  infer_instance

private theorem best_ne_root (L : Layout) : L.best ≠ L.root := by
  unfold Layout.best Layout.root
  omega

private theorem root_ne_best (L : Layout) : L.root ≠ L.best := (best_ne_root L).symm

private theorem zero_ne_best (L : Layout) : L.zeroReg ≠ L.best := by
  unfold Layout.zeroReg Layout.best
  omega

private theorem zero_ne_root (L : Layout) : L.zeroReg ≠ L.root := by
  unfold Layout.zeroReg Layout.root
  omega

private theorem verdict_ne_best (L : Layout) : L.verdict ≠ L.best := by
  unfold Layout.verdict Layout.best
  omega

private theorem protectedCells (L : Layout) (S : Scratch) (away : S.Away L) :
    ¬S.decisionWrites L L.best ∧ ¬S.decisionWrites L L.root ∧ ¬S.decisionWrites L L.zeroReg := by
  obtain ⟨hb, hr, hz⟩ := away
  have hbv := (verdict_ne_best L).symm
  have hrv : L.root ≠ L.verdict := by unfold Layout.root Layout.verdict; omega
  have hzv : L.zeroReg ≠ L.verdict := by unfold Layout.zeroReg Layout.verdict; omega
  simp [Scratch.decisionWrites, hb, hr, hz, hbv, hrv, hzv]

private theorem safe_put (m : Memory ℚ) (P : ℚ → Prop) (hs : ∀ i, P (m.data i))
    (a : ℕ) (x : ℚ) (hx : P x) : ∀ i, P ((m.putData a x).data i) := by
  intro i
  by_cases h : i = a
  · subst i
    simpa using hx
  · rw [Memory.putData_ne _ h]
    exact hs i

theorem formRoot_correct (L : Layout) (tmp scale total oneReg : ℕ) (m : Memory ℚ)
    (P : ℚ → Prop) (hs : ∀ i, P (m.data i)) (hone : m.data oneReg = 1)
    (hne : oneReg ≠ tmp) (hp : 0 < m.data scale * m.data total)
    (hpSafe : P (m.data scale * m.data total))
    (hrootSafe : P (V5Parametric.positiveSumRoot (m.data scale) (m.data total))) :
    ∃ u, Block.Eval (fun z => ∀ i, P (z.data i)) (formRoot L tmp scale total oneReg) m 2 u ∧
      0 < u.data L.root ∧ u.data L.root = V5Parametric.positiveSumRoot (m.data scale) (m.data total) ∧
      (∀ i, i ≠ L.root → i ≠ tmp → u.data i = m.data i) ∧ u.index = m.index := by
  let x := m.data scale * m.data total
  let a := m.putData tmp x
  have hA := safe_put m P hs tmp x hpSafe
  have hmul : Block.Eval (fun z => ∀ i, P (z.data i)) (.op (.mul tmp scale total)) m 1 a :=
    Block.Eval.op_mul m tmp scale total hs hA
  have hx : a.data tmp = x := by simp [a]
  have h1 : a.data oneReg = 1 := by rw [show a.data oneReg = m.data oneReg from Memory.putData_ne m hne x, hone]
  let r := V5Parametric.positiveSumRoot (m.data scale) (m.data total)
  have he : a.data oneReg / a.data tmp = r := by rw [h1, hx]; simp [r, x, V5Parametric.positiveSumRoot, one_div]
  let u := a.putData L.root (a.data oneReg / a.data tmp)
  have hval : P (a.data oneReg / a.data tmp) := by rw [he]; exact hrootSafe
  have hU := safe_put a P hA L.root _ hval
  have hd : a.data tmp ≠ 0 := by rw [hx]; exact ne_of_gt hp
  have hdiv : Block.Eval (fun z => ∀ i, P (z.data i)) (.op (.div L.root oneReg tmp)) a 1 u :=
    Block.Eval.op_div a _ _ _ hd hA hU
  have hu : u.data L.root = r := by simp [u, he]
  refine ⟨u, hmul.seq hdiv, ?_, hu, ?_, rfl⟩
  · rw [hu]; exact inv_pos.mpr hp
  · intro i hi ht
    simp [u, a, Memory.putData_ne _ hi, Memory.putData_ne _ ht]

theorem probe_correct (L : Layout) (S : Scratch) (P : ℚ → Prop) (Pre : Memory ℚ → Prop)
    (decideRoot : ℚ → Bool) (body : Fragment) (C : ℕ)
    (spec : DecisionSpec L S P Pre decideRoot body C) (away : S.Away L)
    (m : Memory ℚ) (r : ℚ) (ready : Ready L m r) (hpre : Pre m) (hs : ∀ i, P (m.data i)) :
    ∃ u, (probe L body).Run P m (C + 5) u ∧ Ready L u r ∧
      u.data L.verdict = verdictScalar (decideRoot r) ∧
      u.data L.best = V5ParametricRAM.keep (m.data L.best) r (decideRoot r) ∧
      Frame (S.probeWrites L) S.index m u := by
  obtain ⟨t, ht, hv, hf⟩ := spec.run m r ready hpre hs
  obtain ⟨hb, hr, hz⟩ := protectedCells L S away
  have htb := hf.data_eq L.best hb
  have htr := (hf.data_eq L.root hr).trans ready.2.1
  have htz := (hf.data_eq L.zeroReg hz).trans ready.2.2
  obtain ⟨k, hk, u, hup, hub, hframe, huindex⟩ := V5ParametricRAM.updateBest_correct
    L.best L.root L.zeroReg L.verdict t P ht.safe_end htz (decideRoot r) hv
  refine ⟨u, ht.seq ((Fragment.Run.ofBlock hup).mono hk), ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · exact ⟨ready.1, (hframe L.root (root_ne_best L)).trans htr,
      (hframe L.zeroReg (zero_ne_best L)).trans htz⟩
  · exact (hframe L.verdict (verdict_ne_best L)).trans hv
  · simpa only [htb, htr] using hub
  · intro i hi
    exact (hframe i (fun he => hi (Or.inl he))).trans
      (hf.data_eq i (fun he => hi (Or.inr he)))
  · intro i hi
    rw [huindex]
    exact hf.index_eq i hi

theorem probeFromSum_correct (L : Layout) (S : Scratch) (P : ℚ → Prop) (Pre : Memory ℚ → Prop)
    (decideRoot : ℚ → Bool) (body : Fragment) (C : ℕ)
    (spec : DecisionSpec L S P Pre decideRoot body C) (away : S.Away L)
    (tmp scale total oneReg : ℕ) (m : Memory ℚ) (htmp : S.data tmp)
    (hs : ∀ i, P (m.data i)) (hz : m.data L.zeroReg = 0) (hone : m.data oneReg = 1)
    (hne : oneReg ≠ tmp) (hp : 0 < m.data scale * m.data total)
    (hpSafe : P (m.data scale * m.data total))
    (hrootSafe : P (V5Parametric.positiveSumRoot (m.data scale) (m.data total)))
    (hpre : ∀ u, Frame (fun i => i = L.root ∨ S.data i) S.index m u → Pre u) :
    let r := V5Parametric.positiveSumRoot (m.data scale) (m.data total)
    ∃ u, (probeFromSum L tmp scale total oneReg body).Run P m (C + 7) u ∧ Ready L u r ∧
      u.data L.verdict = verdictScalar (decideRoot r) ∧
      u.data L.best = V5ParametricRAM.keep (m.data L.best) r (decideRoot r) ∧
      Frame (fun i => i = L.root ∨ S.probeWrites L i) S.index m u := by
  obtain ⟨t, ht, hpos, hroot, hdata, hindex⟩ :=
    formRoot_correct L tmp scale total oneReg m P hs hone hne hp hpSafe hrootSafe
  have hframe : Frame (fun i => i = L.root ∨ S.data i) S.index m t := by
    constructor
    · intro i hi
      exact hdata i (fun he => hi (Or.inl he)) (fun he => hi (Or.inr (he.symm ▸ htmp)))
    · intro i _
      rw [hindex]
  have hzne : L.zeroReg ≠ tmp := fun he => away.2.2 (he.symm ▸ htmp)
  have hbne : L.best ≠ tmp := fun he => away.1 (he.symm ▸ htmp)
  have hReady : Ready L t (V5Parametric.positiveSumRoot (m.data scale) (m.data total)) :=
    ⟨hroot ▸ hpos, hroot, (hdata _ (zero_ne_root L) hzne).trans hz⟩
  obtain ⟨u, hrun, hr, hv, hb, hf⟩ :=
    probe_correct L S P Pre decideRoot body C spec away t _ hReady (hpre t hframe) ht.safe_end
  refine ⟨u, ?_, hr, hv, ?_, ⟨?_, ?_⟩⟩
  · simpa [probeFromSum, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (Fragment.Run.ofBlock ht).seq hrun
  · simpa only [hdata _ (best_ne_root L) hbne] using hb
  · intro i hi
    exact (hf.data_eq i (fun he => hi (Or.inr he))).trans
      (hframe.data_eq i (fun he => hi (he.imp id (fun h => Or.inr (Or.inr h)))))
  · intro i hi
    exact (hf.index_eq i hi).trans (hframe.index_eq i hi)

end EF1FPO.V5ParametricProbe
