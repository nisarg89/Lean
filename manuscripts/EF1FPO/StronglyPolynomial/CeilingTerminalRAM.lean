import EF1FPO.StronglyPolynomial.CeilingPassRAM
import EF1FPO.StronglyPolynomial.CeilingSize

/-! Native strided readout of the rational ceiling centers ρᵢ Tᵢ. -/

set_option autoImplicit false
namespace EF1FPO.V5CeilingTerminalRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable

abbrev Mem := Memory ℚ

structure Layout where
  rhoBase : ℕ
  rootBase : ℕ
  weightBase : ℕ
  dim : ℕ
  work : ℕ
  scratch : ℕ

structure Strides where
  rho : ℕ
  root : ℕ
  weight : ℕ

def rhoPtr (L : Layout) : ℕ := L.work
def rootPtr (L : Layout) : ℕ := L.work + 1
def outPtr (L : Layout) : ℕ := L.work + 2
def cursor (L : Layout) : ℕ := L.work + 3
def tmp (L : Layout) : ℕ := L.scratch + 1

def indexFree (L : Layout) (j : ℕ) : Prop :=
  j ≠ rhoPtr L ∧ j ≠ rootPtr L ∧ j ≠ outPtr L ∧ j ≠ cursor L

def rhoCell (L : Layout) (S : Strides) (m : Mem) (i : ℕ) : ℕ := m.index L.rhoBase + S.rho * i
def rootCell (L : Layout) (S : Strides) (m : Mem) (i : ℕ) : ℕ := m.index L.rootBase + S.root * i
def weightCell (L : Layout) (S : Strides) (m : Mem) (i : ℕ) : ℕ := m.index L.weightBase + S.weight * i

def scratchFree (L : Layout) (j : ℕ) : Prop := j ≠ L.scratch ∧ j ≠ tmp L

def dataFree (L : Layout) (S : Strides) (m : Mem) (n j : ℕ) : Prop :=
  scratchFree L j ∧ ∀ i : Fin n, j ≠ weightCell L S m i.val

structure Aligned (L : Layout) (S : Strides) (m : Mem) (n : ℕ) : Prop where
  rhoHeader : indexFree L L.rhoBase
  rootHeader : indexFree L L.rootBase
  weightHeader : indexFree L L.weightBase
  lengthHeader : indexFree L L.dim
  count : m.index L.dim = n
  rhoFree : ∀ i : Fin n, dataFree L S m n (rhoCell L S m i.val)
  rootFree : ∀ i : Fin n, dataFree L S m n (rootCell L S m i.val)
  weightFree : ∀ i : Fin n, scratchFree L (weightCell L S m i.val)
  injectiveWeight : Function.Injective (fun i : Fin n => weightCell L S m i.val)

structure Readout (L : Layout) (S : Strides) (m t : Mem) {n : ℕ} (q : Fin n → ℚ) : Prop where
  weights : ∀ i, t.data (weightCell L S m i.val) = q i
  dataFrame : ∀ j, dataFree L S m n j → t.data j = m.data j
  indexFrame : ∀ j, indexFree L j → t.index j = m.index j

def init (L : Layout) : Block := .seq (.op (.addrCopy (rhoPtr L) L.rhoBase))
  (.seq (.op (.addrCopy (rootPtr L) L.rootBase)) (.op (.addrCopy (outPtr L) L.weightBase)))

def productBlock (L : Layout) : Block := .seq (.op (.load L.scratch (rhoPtr L)))
  (.seq (.op (.load (tmp L) (rootPtr L))) (.seq (.op (.mul L.scratch L.scratch (tmp L)))
    (.op (.store (outPtr L) L.scratch))))

def body (L : Layout) (S : Strides) : Block := .seq (productBlock L)
  (.seq (V5ForestRAM.advance (rhoPtr L) S.rho) (.seq (V5ForestRAM.advance (rootPtr L) S.root)
    (V5ForestRAM.advance (outPtr L) S.weight)))

def fragment (L : Layout) (S : Strides) : Fragment := .seq (.ofBlock (init L))
  (Fragment.forRange (cursor L) L.dim (.ofBlock (body L S)))

def cost (S : Strides) (n : ℕ) : ℕ := 5 + n * (7 + S.rho + S.root + S.weight)

instance fragment_fixedAccess (L : Layout) (S : Strides) : (fragment L S).FixedAccess := by
  unfold fragment
  infer_instance

private theorem advance_eval (p stride : ℕ) (m : Mem) (safe : ℚ → Prop) (h : m.AllData safe) :
    Block.Eval (Memory.AllData safe) (V5ForestRAM.advance p stride) m stride
      (V5ForestRAM.advanceState m p stride) := by
  induction stride generalizing m with
  | zero =>
    have he : V5ForestRAM.advanceState m p 0 = m := by
      cases m
      simp [V5ForestRAM.advanceState, Memory.putIndex, Function.update_eq_self]
    rw [he]
    exact .skip h
  | succ j ih =>
    let u := m.putIndex p (m.index p+1)
    have first := Block.Eval.op_incr m p p h (h.putIndex p _)
    have rest := ih u (h.putIndex p _)
    have he : V5ForestRAM.advanceState u p j = V5ForestRAM.advanceState m p (j+1) := by
      simp [u, V5ForestRAM.advanceState, Memory.putIndex, Function.update_idem, Nat.add_assoc,
        Nat.add_comm]
    rw [he] at rest
    simpa only [V5ForestRAM.advance, List.replicate_succ, Block.straight, Nat.one_add] using first.seq rest

private def productEffect (L : Layout) (m : Mem) (x y : ℚ) : Mem :=
  (((m.putData L.scratch x).putData (tmp L) y).putData L.scratch (x*y)).putData (m.index (outPtr L)) (x*y)

private theorem product_eval (L : Layout) (m : Mem) (safe : ℚ → Prop) (h : m.AllData safe)
    {x y : ℚ} (hX : m.data (m.index (rhoPtr L)) = x) (hY : m.data (m.index (rootPtr L)) = y)
    (apart : m.index (rootPtr L) ≠ L.scratch) (hxy : safe (x*y)) :
    Block.Eval (Memory.AllData safe) (productBlock L) m 4 (productEffect L m x y) := by
  let a := m.putData L.scratch x
  let b := a.putData (tmp L) y
  let c := b.putData L.scratch (x*y)
  have hx : safe x := hX ▸ h _
  have hy : safe y := hY ▸ h _
  have ha : a.AllData safe := h.putData _ hx
  have hb : b.AllData safe := ha.putData _ hy
  have hc : c.AllData safe := hb.putData _ hxy
  have e1 : Block.Eval (Memory.AllData safe) (.op (.load L.scratch (rhoPtr L))) m 1 a := by
    simpa only [a, hX] using Block.Eval.op_load m L.scratch (rhoPtr L) h
      (h.putData L.scratch (h (m.index (rhoPtr L))))
  have ry : a.data (a.index (rootPtr L)) = y := (Memory.putData_ne m apart x).trans hY
  have e2 : Block.Eval (Memory.AllData safe) (.op (.load (tmp L) (rootPtr L))) a 1 b := by
    simpa only [b, ry] using Block.Eval.op_load a (tmp L) (rootPtr L) ha
      (ha.putData (tmp L) (ha (a.index (rootPtr L))))
  have tm : L.scratch ≠ tmp L := by simp [tmp]
  have prod : b.data L.scratch * b.data (tmp L) = x*y := by simp [b, a, tm]
  have e3 : Block.Eval (Memory.AllData safe) (.op (.mul L.scratch L.scratch (tmp L))) b 1 c := by
    simpa only [c, prod] using Block.Eval.op_mul b L.scratch L.scratch (tmp L) hb
      (hb.putData L.scratch (prod.symm ▸ hxy))
  have val : c.data L.scratch = x*y := by simp [c]
  have e4 : Block.Eval (Memory.AllData safe) (.op (.store (outPtr L) L.scratch)) c 1 (productEffect L m x y) := by
    simpa only [val, productEffect, c, b, a, Memory.putData_index] using
      Block.Eval.op_store c (outPtr L) L.scratch hc (hc.putData _ (hc L.scratch))
  exact e1.seq (e2.seq (e3.seq e4))

private structure LoopInv (L : Layout) (S : Strides) (m : Mem) (safe : ℚ → Prop)
    {n : ℕ} (rho T : Fin n → ℚ) (k : ℕ) (t : Mem) : Prop where
  safe : t.AllData safe
  ctr : t.index (cursor L) = k
  ra : t.index (rhoPtr L) = rhoCell L S m k
  ta : t.index (rootPtr L) = rootCell L S m k
  wa : t.index (outPtr L) = weightCell L S m k
  idx : ∀ j, indexFree L j → t.index j = m.index j
  frame : ∀ j, dataFree L S m n j → t.data j = m.data j
  doneRows : ∀ i : Fin n, i.val < k → t.data (weightCell L S m i.val) = rho i * T i

theorem zip_run (L : Layout) (S : Strides) (m : Mem) (safe : ℚ → Prop) {n : ℕ}
    (atPorts : Aligned L S m n) (safe_m : m.AllData safe) (rho T : Fin n → ℚ)
    (hrho : ∀ i, m.data (rhoCell L S m i.val) = rho i)
    (hT : ∀ i, m.data (rootCell L S m i.val) = T i)
    (products : ∀ i, safe (rho i * T i)) :
    ∃ t, (fragment L S).Run safe m (cost S n) t ∧ Readout L S m t (fun i => rho i * T i) := by
  have neq01 : rhoPtr L ≠ rootPtr L := by unfold rhoPtr rootPtr; omega
  have neq02 : rhoPtr L ≠ outPtr L := by unfold rhoPtr outPtr; omega
  have neq03 : rhoPtr L ≠ cursor L := by unfold rhoPtr cursor; omega
  have neq12 : rootPtr L ≠ outPtr L := by unfold rootPtr outPtr; omega
  have neq13 : rootPtr L ≠ cursor L := by unfold rootPtr cursor; omega
  have neq23 : outPtr L ≠ cursor L := by unfold outPtr cursor; omega
  let m₁ := m.putIndex (rhoPtr L) (m.index L.rhoBase)
  let m₂ := m₁.putIndex (rootPtr L) (m₁.index L.rootBase)
  let start := m₂.putIndex (outPtr L) (m₂.index L.weightBase)
  have h₁ : m₁.AllData safe := safe_m.putIndex _ _
  have h₂ : m₂.AllData safe := h₁.putIndex _ _
  have hs : start.AllData safe := h₂.putIndex _ _
  have hi : (Fragment.ofBlock (init L)).Run safe m 3 start := Fragment.Run.ofBlock
    ((Block.Eval.op_addrCopy m _ _ safe_m h₁).seq
      ((Block.Eval.op_addrCopy m₁ _ _ h₁ h₂).seq (Block.Eval.op_addrCopy m₂ _ _ h₂ hs)))
  have initial : LoopInv L S m safe rho T 0 (start.putIndex (cursor L) 0) := by
    refine ⟨hs.putIndex _ _, by simp, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    · simp [start, m₂, m₁, rhoCell, neq01, neq02, neq03]
    · simp [start, m₂, m₁, rootCell, neq12, neq13, atPorts.rootHeader.1]
    · simp [start, m₂, m₁, weightCell, neq23, atPorts.weightHeader.1, atPorts.weightHeader.2.1]
    · intro j hj
      simp [start, m₂, m₁, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
  let C := 4 + (S.rho + (S.root + S.weight))
  obtain ⟨t, run, done⟩ := Fragment.Run.forRange_invariant (cursor L) L.dim n C
    (.ofBlock (body L S)) (LoopInv L S m safe rho T) start hs initial
    (fun k t h => ⟨h.safe, h.ctr, (h.idx _ atPorts.lengthHeader).trans atPorts.count⟩) (by
      intro k hk t h
      let i : Fin n := ⟨k, hk⟩
      have rr : t.data (t.index (rhoPtr L)) = rho i := by
        rw [h.ra]
        exact (h.frame _ (atPorts.rhoFree i)).trans (hrho i)
      have rt : t.data (t.index (rootPtr L)) = T i := by
        rw [h.ta]
        exact (h.frame _ (atPorts.rootFree i)).trans (hT i)
      have away : t.index (rootPtr L) ≠ L.scratch := by rw [h.ta]; exact (atPorts.rootFree i).1.1
      let p := productEffect L t (rho i) (T i)
      let p₁ := V5ForestRAM.advanceState p (rhoPtr L) S.rho
      let p₂ := V5ForestRAM.advanceState p₁ (rootPtr L) S.root
      let u := V5ForestRAM.advanceState p₂ (outPtr L) S.weight
      have prodRun := product_eval L t safe h.safe rr rt away (products i)
      have er := advance_eval (rhoPtr L) S.rho p safe prodRun.safe_end
      have et := advance_eval (rootPtr L) S.root p₁ safe er.safe_end
      have ew := advance_eval (outPtr L) S.weight p₂ safe et.safe_end
      refine ⟨u, Fragment.Run.ofBlock (prodRun.seq (er.seq (et.seq ew))), ?_⟩
      have nextCtr : u.index (cursor L) = k := by
        simp [u, p₂, p₁, p, productEffect, V5ForestRAM.advanceState, neq03.symm,
          neq13.symm, neq23.symm, h.ctr]
      refine ⟨ew.safe_end.putIndex _ _, by simp [nextCtr], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [u, p₂, p₁, p, productEffect, V5ForestRAM.advanceState, neq01, neq02, neq03,
          h.ra, rhoCell, Nat.mul_succ, Nat.add_assoc]
      · simp [u, p₂, p₁, p, productEffect, V5ForestRAM.advanceState, neq01.symm, neq12, neq13,
          h.ta, rootCell, Nat.mul_succ, Nat.add_assoc]
      · simp [u, p₂, p₁, p, productEffect, V5ForestRAM.advanceState, neq02.symm, neq12.symm, neq23,
          h.wa, weightCell, Nat.mul_succ, Nat.add_assoc]
      · intro j hj
        simp [u, p₂, p₁, p, productEffect, V5ForestRAM.advanceState, hj.1, hj.2.1, hj.2.2.1,
          hj.2.2.2, h.idx j hj]
      · intro j hj
        have neq : j ≠ t.index (outPtr L) := by rw [h.wa]; exact hj.2 i
        change p.data j = m.data j
        simpa [p, productEffect, hj.1.1, hj.1.2, neq] using h.frame j hj
      · intro j hj
        change p.data (weightCell L S m j.val) = _
        by_cases eq : j = i
        · subst j
          simp [p, productEffect, h.wa, i]
        · have hv : j.val ≠ k := fun hval => eq (Fin.ext hval)
          have hj' : j.val < k := by omega
          have neq : weightCell L S m j.val ≠ t.index (outPtr L) := by
            rw [h.wa]
            exact fun he => eq (atPorts.injectiveWeight he)
          have free := atPorts.weightFree j
          simpa [p, productEffect, neq, free.1, free.2] using h.doneRows j hj')
  refine ⟨t, (hi.seq run).mono ?_, ⟨fun i => done.doneRows i i.isLt, done.frame, done.idx⟩⟩
  unfold cost
  rw [show C+3 = 7+S.rho+S.root+S.weight by unfold C; omega]
  omega

theorem center_run (L : Layout) (S : Strides) (m : Mem) {J : Instance} {B W : ℕ}
    (atPorts : Aligned L S m J.n) (safe_m : m.AllData (fun q => RAM.ratBits q ≤ W))
    (f : V5Forest.Factors J) (T X Y : J.Agent → ℚ) (bounds : V5CeilingSize.Scalars B f T X Y)
    (ambient : B ≤ W) (hrho : ∀ i, m.data (rhoCell L S m i.val) = f.rho i)
    (hT : ∀ i, m.data (rootCell L S m i.val) = T i) :
    ∃ t, (fragment L S).Run (fun q => RAM.ratBits q ≤ W) m (cost S J.n) t ∧
      Readout L S m t (V5CeilingSize.center f T) := by
  exact zip_run L S m _ atPorts safe_m f.rho T hrho hT (fun i => (bounds.center i).trans ambient)

open V5Eliminate
variable {I : Instance} {mode : Bool}

theorem pass_center (P : Preparation I mode) (hP : P.IsPreparation) (s : Mask P.prepared)
    (w : I.Weights) (hw : Invariant P s w) (L : Layout) (S : Strides) (m : Mem)
    (weight : ℕ → ℕ) (D A : Set ℕ) {B W : ℕ} (ambient : B ≤ W)
    (safe_m : m.AllData (fun q => RAM.ratBits q ≤ W))
    (atPorts : Aligned L S m P.prepared.n) (forestBase : L.rhoBase = 13) (rhoStride : S.rho = 1)
    (hweight : ∀ i : P.prepared.Agent, weight i.val = weightCell L S m i.val)
    (keepData : ∀ j ∈ D, dataFree L S m P.prepared.n j)
    (keepIndex : ∀ j, V5CeilingPassRAM.staysIndex A j → indexFree L j)
    (keepMask : ∀ p, dataFree L S m P.prepared.n (V5MaskRAM.cell P.prepared m p))
    (keepPhi : dataFree L S m P.prepared.n 6) (keepZero : dataFree L S m P.prepared.n 7)
    (endpoints : V5CeilingStep.Endpoints) (X Y : P.prepared.Agent → ℚ) :
    let J := working P.prepared s
    let f := V5ForestBuild.factors J
    let T := endpoints J f
    V5ImbalanceRAM.Input f m → (∀ i, m.data (rootCell L S m i.val) = T i) →
    V5CeilingSize.Scalars B f T X Y →
    ∃ t, (fragment L S).Run (fun q => RAM.ratBits q ≤ W) m (cost S J.n) t ∧
      V5CeilingPassRAM.Stable J D A m t ∧ t.data 6 = m.data 6 ∧
      ∀ i : J.Agent, t.data (weight i.val) = V5CeilingPassRAM.center endpoints J i := by
  dsimp only
  intro input rootRead bounds
  let J := working P.prepared s
  let f := V5ForestBuild.factors J
  let T := endpoints J f
  have readRho (i : J.Agent) : m.data (rhoCell L S m i.val) = f.rho i := by
    obtain ⟨g, hv, _⟩ := V5CeilingStep.privateGoods P hP hw i
    have positive : 0 < J.v i g := by rw [hv]; norm_num
    simpa [rhoCell, forestBase, rhoStride] using input.rho i g positive
  obtain ⟨t, run, read⟩ := zip_run L S m _ atPorts safe_m f.rho T readRho rootRead
    (fun i => (bounds.center i).trans ambient)
  have base : t.index 11 = m.index 11 := read.indexFrame 11 (keepIndex 11 (by simp [V5CeilingPassRAM.staysIndex]))
  refine ⟨t, run, ⟨?_, fun j hj => read.indexFrame j (keepIndex j hj),
    fun j hj => read.dataFrame j (keepData j hj), read.dataFrame 7 keepZero⟩,
    read.dataFrame 6 keepPhi, ?_⟩
  · intro p
    have addr : V5MaskRAM.cell J t p = V5MaskRAM.cell J m p := by simp [V5MaskRAM.cell, base]
    rw [addr]
    exact read.dataFrame _ (keepMask p)
  · intro i
    rw [hweight i]
    exact read.weights i

end EF1FPO.V5CeilingTerminalRAM
