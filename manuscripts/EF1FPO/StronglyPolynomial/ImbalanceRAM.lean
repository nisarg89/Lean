import EF1FPO.StronglyPolynomial.ForestDriverRAM

/-! Exact fixed-access maximum of live valuation discrepancies. -/

set_option autoImplicit false

namespace EF1FPO.V5ImbalanceRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Forest V5ForestRAM

abbrev phiSlot : ℕ := 6

def liveValue (m : Mem) : ℚ := m.data (m.index 0)
def rhoRead (m : Mem) : ℚ := m.data (m.index 3)
def kappaRead (m : Mem) : ℚ := m.data (m.index 4)
def ratioRead (m : Mem) : ℚ := rhoRead m * liveValue m / kappaRead m

def discrepancyRead (m : Mem) : ℚ := if 0 < liveValue m then max (ratioRead m) (ratioRead m)⁻¹ else 1

structure EntryReady (m : Mem) : Prop where
  data0 : m.data 0 = 0
  ptrVal : 7 ≤ m.index 0
  ptrRho : 7 ≤ m.index 3
  ptrKappa : 7 ≤ m.index 4
  factors : 0 < liveValue m → 0 < rhoRead m ∧ 0 < kappaRead m

structure Arithmetic (P : ℚ → Prop) {I : Instance} (f : Factors I) : Prop where
  zero : P 0
  one : P 1
  mul : ∀ i g, 0 < I.v i g → P (f.rho i * I.v i g)
  div : ∀ i g, 0 < I.v i g → P (f.ratio i g)
  inv : ∀ i g, 0 < I.v i g → P (f.ratio i g)⁻¹

structure EntryArithmetic (P : ℚ → Prop) (m : Mem) : Prop where
  one : P 1
  mul : 0 < liveValue m → P (rhoRead m * liveValue m)
  div : 0 < liveValue m → P (ratioRead m)
  inv : 0 < liveValue m → P (ratioRead m)⁻¹

structure Input {I : Instance} (f : Factors I) (m : Mem) : Prop where
  cols : m.index 6 = I.m
  rows : m.index 8 = I.n
  valHigh : 24 ≤ m.index 11
  rhoHigh : 24 ≤ m.index 13
  kappaHigh : 24 ≤ m.index 10
  vals : ∀ i : I.Agent, ∀ g : I.Good, m.data (m.index 11 + i.val*I.m+g.val) = I.v i g
  rho : ∀ i g, 0 < I.v i g → m.data (m.index 13 + i.val) = f.rho i
  kappa : ∀ i g, 0 < I.v i g → m.data (m.index 10 + g.val) = f.kappa g

abbrev KeptIndex (r : ℕ) : Prop := r ≠ 0 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 7

structure Frame (m t : Mem) : Prop where
  data : ∀ r, 7 ≤ r → t.data r = m.data r
  index : ∀ r, KeptIndex r → t.index r = m.index r

structure EntryPost (m t : Mem) : Prop where
  phi : t.data phiSlot = max (m.data phiSlot) (discrepancyRead m)
  zero : t.data 0 = m.data 0
  dataFrame : ∀ r, 7 ≤ r → t.data r = m.data r
  indexFrame : t.index = m.index

def calcEntry : Block := .straight [.load 2 3, .load 3 4, .mul 4 2 1, .div 4 4 3,
  .const 5 1, .div 5 5 4]
def updateMax (src : ℕ) : Block := .branch (.scalarLT phiSlot src) (.op (.copy phiSlot src)) .skip
def entry : Block := .seq (.op (.load 1 0)) (.branch (.scalarLT 0 1)
  (.seq calcEntry (.seq (updateMax 4) (updateMax 5))) .skip)
def rowBody : Block := .seq entry (.straight [.incr 0 0, .incr 4 4])
def row : Block := .forRange 5 6 rowBody
def matrixBody : Block := .seq (.op (.addrCopy 4 10)) (.seq row (.op (.incr 3 3)))
def setup : Block := .straight [.const 0 0, .const phiSlot 1, .addrCopy 0 11, .addrCopy 3 13]
def block : Block := .seq setup (.forRange 7 8 matrixBody)
def fragment : Fragment := .ofBlock block

def rowCost (cols : ℕ) : ℕ := cols*(16+2+3)+2
def cost (rows cols : ℕ) : ℕ := 4 + (rows*(1+rowCost cols+1+3)+2)

def rowMax {I : Instance} (f : Factors I) (i : I.Agent) (start : ℚ) (j : ℕ) : ℚ :=
  ((List.finRange I.m).take j).foldl (fun x g => max x (f.discrepancy i g)) start

def tableMax {I : Instance} (f : Factors I) (j : ℕ) : ℚ :=
  ((List.finRange I.n).take j).foldl (fun x i => rowMax f i x I.m) 1

def combined : Fragment := .seq V5ForestDriverRAM.fragment fragment

def scanHeight (A L : ℕ) : ℕ := A+L+A

def combinedHeight (I : Instance) (A L : ℕ) : ℕ :=
  scanHeight (3+2*V5ForestDriverRAM.heightBudget I A L) L

/-- Additional static alignment for composing the forest and imbalance fragments. -/
structure Alignment (I : Instance) (a : Cells I) (m : Mem) : Prop where
  valuationHigh : 24 ≤ m.index 11
  goodBase : m.index 10 = m.index 13 + I.n
  valuations : ∀ i : I.Agent, ∀ g : I.Good, m.data (m.index 11+i.val*I.m+g.val) = I.v i g
  disjoint : ∀ (i : I.Agent) (g : I.Good) (x : Vertex I),
    m.index 11+i.val*I.m+g.val ≠ a.flag x ∧ m.index 11+i.val*I.m+g.val ≠ a.weight x
end EF1FPO.V5ImbalanceRAM
namespace EF1FPO.V5ImbalanceRAM
open OAI.Optimization.LinearProgramming RAM Block.Eval
open V5Forest V5ForestRAM

private theorem maxFold_le {α : Type} (xs : List α) (f : α → ℚ) (a b : ℚ) :
    xs.foldl (fun x e => max x (f e)) a ≤ b ↔ a ≤ b ∧ ∀ e ∈ xs, f e ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨ha,he⟩, hr⟩
      exact ⟨ha, fun z hz => hz.elim (fun h => h.symm ▸ he) (hr z)⟩
    · rintro ⟨ha,he⟩
      exact ⟨⟨ha, he e (.inl rfl)⟩, fun z hz => he z (.inr hz)⟩

private theorem table_fold {I : Instance} (f : Factors I) : tableMax f I.n =
    (scanEntries I).foldl (fun x e => max x (f.discrepancy e.1 e.2)) 1 := by
  rw [tableMax, scanEntries, List.foldl_flatMap]
  simp [rowMax, List.foldl_map, List.take_of_length_le]

private theorem table_le {I : Instance} (f : Factors I) (b : ℚ) :
    tableMax f I.n ≤ b ↔ 1 ≤ b ∧ ∀ e : I.Agent × I.Good, f.discrepancy e.1 e.2 ≤ b := by
  rw [table_fold, maxFold_le]
  have h (e : I.Agent × I.Good) : e ∈ scanEntries I := by
    rcases e with ⟨i,g⟩
    simp [scanEntries]
  exact ⟨fun h' => ⟨h'.1, fun e => h'.2 e (h e)⟩, fun h' => ⟨h'.1, fun e _ => h'.2 e⟩⟩

private theorem phi_le {I : Instance} (f : Factors I) (b : ℚ) :
    f.phi ≤ b ↔ 1 ≤ b ∧ ∀ e : I.Agent × I.Good, f.discrepancy e.1 e.2 ≤ b := by
  unfold Factors.phi
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨h 1 (Finset.mem_insert_self _ _), fun e => ?_⟩
    exact h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  · rintro ⟨hOne,h⟩ r hr
    rcases Finset.mem_insert.mp hr with rfl | hm
    · exact hOne
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hm
    exact h e

theorem tableMax_phi {I : Instance} (f : Factors I) : tableMax f I.n = f.phi :=
  le_antisymm ((table_le f _).2 ((phi_le f _).1 le_rfl)) ((phi_le f _).2 ((table_le f _).1 le_rfl))

theorem no_live_phi {I : Instance} {f : Factors I} (empty : ∀ i g, ¬0 < I.v i g) : f.phi = 1 :=
  le_antisymm ((phi_le f _).2 ⟨le_rfl, fun e => by simp [Factors.discrepancy, empty]⟩) f.one_le_phi

private theorem update_run {P : ℚ → Prop} (m : Mem) (src : ℕ) (hs : m.AllData P) :
    ∃ k ≤ 3, Block.Eval (Memory.AllData P) (updateMax src) m k
      (m.putData phiSlot (max (m.data phiSlot) (m.data src))) := by
  by_cases h : m.data phiSlot < m.data src
  · rw [max_eq_right h.le]
    have test : (Cond.scalarLT phiSlot src).test m = true := by simp [Cond.test, h]
    exact ⟨3, le_rfl, .branchTrue test (op_copy m phiSlot src hs (hs.putData _ (hs _)))⟩
  · rw [max_eq_left (le_of_not_gt h)]
    have test : (Cond.scalarLT phiSlot src).test m = false := by simp [Cond.test,h]
    have eq : m.putData phiSlot (m.data phiSlot) = m := by
      cases m
      simp [Memory.putData, Function.update_eq_self]
    rw [eq]
    exact ⟨1, by decide, .branchFalse test (.skip hs)⟩

private theorem calculate {P : ℚ → Prop} {m : Mem} (h : EntryReady m) (hs : m.AllData P)
    (arith : EntryArithmetic P m) (live : 0 < liveValue m) :
    ∃ t, Block.Eval (Memory.AllData P) calcEntry (m.putData 1 (liveValue m)) 6 t ∧
      t.data 4 = ratioRead m ∧ t.data 5 = (ratioRead m)⁻¹ ∧ t.data phiSlot = m.data phiSlot ∧
      t.data 0 = m.data 0 ∧ (∀ r, 7 ≤ r → t.data r = m.data r) ∧ t.index = m.index := by
  let a := m.putData 1 (liveValue m)
  let b := a.putData 2 (rhoRead m)
  let c := b.putData 3 (kappaRead m)
  let d := c.putData 4 (rhoRead m * liveValue m)
  let e := d.putData 4 (ratioRead m)
  let u := e.putData 5 1
  let t := u.putData 5 (ratioRead m)⁻¹
  have ha : a.AllData P := hs.putData 1 (hs _)
  have hb : b.AllData P := ha.putData 2 (hs _)
  have hc : c.AllData P := hb.putData 3 (hs _)
  have hd : d.AllData P := hc.putData 4 (arith.mul live)
  have he : e.AllData P := hd.putData 4 (arith.div live)
  have hu : u.AllData P := he.putData 5 arith.one
  have ht : t.AllData P := hu.putData 5 (arith.inv live)
  have h3 := h.ptrRho
  have h4 := h.ptrKappa
  have e₁ : Block.Eval (Memory.AllData P) (.op (.load 2 3)) a 1 b := by
    have H : a.data (a.index 3) = rhoRead m := by
      simp [a, rhoRead, Memory.putData_ne _ (by omega : m.index 3 ≠ 1)]
    simpa only [H] using op_load a 2 3 ha (by simpa only [H] using hb)
  have e₂ : Block.Eval (Memory.AllData P) (.op (.load 3 4)) b 1 c := by
    have H : b.data (b.index 4) = kappaRead m := by
      simp [b, a, kappaRead, Memory.putData_ne _ (by omega : m.index 4 ≠ 1),
        Memory.putData_ne _ (by omega : m.index 4 ≠ 2)]
    simpa only [H] using op_load b 3 4 hb (by simpa only [H] using hc)
  have e₃ : Block.Eval (Memory.AllData P) (.op (.mul 4 2 1)) c 1 d := by
    have H : c.data 2 * c.data 1 = rhoRead m * liveValue m := by simp [c,b,a]
    simpa only [H] using op_mul c 4 2 1 hc (by simpa only [H] using hd)
  have hκ : d.data 3 = kappaRead m := by simp [d,c]
  have e₄ : Block.Eval (Memory.AllData P) (.op (.div 4 4 3)) d 1 e := by
    have H : d.data 4 / d.data 3 = ratioRead m := by simp [d,c,ratioRead]
    have eq : d.putData 4 (d.data 4 / d.data 3) = e := by
      rw [H]
    rw [←eq]
    exact op_div d 4 4 3 (hκ.symm ▸ (h.factors live).2.ne') hd (eq.symm ▸ he)
  have e₅ : Block.Eval (Memory.AllData P) (.op (.const 5 1)) e 1 u := op_const e 5 1 he hu
  have hratio : u.data 4 = ratioRead m := by simp [u,e]
  have hpos : 0 < ratioRead m := div_pos (mul_pos (h.factors live).1 live) (h.factors live).2
  have e₆ : Block.Eval (Memory.AllData P) (.op (.div 5 5 4)) u 1 t := by
    have H : u.data 5 / u.data 4 = (ratioRead m)⁻¹ := by rw [hratio]; simp [u]
    have eq : u.putData 5 (u.data 5 / u.data 4) = t := by
      rw [H]
    rw [←eq]
    exact op_div u 5 5 4 (hratio.symm ▸ hpos.ne') hu (eq.symm ▸ ht)
  refine ⟨t, e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (.skip ht)))))),
    by simp [t,u,e], by simp [t], by simp [t,u,e,d,c,b,a], by simp [t,u,e,d,c,b,a], ?_, rfl⟩
  intro r hr
  simp [t,u,e,d,c,b,a, Memory.putData_ne _ (by omega : r ≠ 1), Memory.putData_ne _ (by omega : r ≠ 2),
    Memory.putData_ne _ (by omega : r ≠ 3), Memory.putData_ne _ (by omega : r ≠ 4),
    Memory.putData_ne _ (by omega : r ≠ 5)]

theorem entry_correct {P : ℚ → Prop} {m : Mem} (h : EntryReady m) (s : m.AllData P)
    (arith : EntryArithmetic P m) (acc : 1 ≤ m.data phiSlot) :
    ∃ t k, k ≤ 16 ∧ Block.Eval (Memory.AllData P) entry m k t ∧ EntryPost m t := by
  let a := m.putData 1 (liveValue m)
  have ha : a.AllData P := s.putData 1 (s _)
  have el : Block.Eval (Memory.AllData P) (.op (.load 1 0)) m 1 a := op_load _ _ _ s ha
  by_cases hv : 0 < liveValue m
  · have guard : (Cond.scalarLT 0 1).test a = true := by simp [a, Cond.test, h.data0, hv]
    obtain ⟨t, e, hr, hi, hacc, hz, hf, hidx⟩ := calculate h s arith hv
    obtain ⟨k₁,hk₁,e₁⟩ := update_run t 4 e.safe_end
    let u := t.putData phiSlot (max (t.data phiSlot) (t.data 4))
    obtain ⟨k₂,hk₂,e₂⟩ := update_run u 5 e₁.safe_end
    let w := u.putData phiSlot (max (u.data phiSlot) (u.data 5))
    refine ⟨w, 1+(1+(6+(k₁+k₂))+1), by omega, el.seq (.branchTrue guard (e.seq (e₁.seq e₂))), ?_⟩
    refine ⟨?_, ?_, ?_, hidx⟩
    · simp [w,u,hr,hi,hacc,discrepancyRead,hv,max_assoc]
    · simpa [w,u] using hz
    · intro r hr
      have hn : r ≠ phiSlot := (by omega : r ≠ 6)
      simpa [w,u, Memory.putData_ne _ hn] using hf r hr
  · have guard : (Cond.scalarLT 0 1).test a = false := by simp [a, Cond.test, h.data0, hv]
    refine ⟨a, 2, by decide, el.seq (.branchFalse guard (.skip ha)), ?_⟩
    refine ⟨?_, by simp [a], fun r hr => ?_, rfl⟩
    · simp [a, discrepancyRead,hv,max_eq_left acc]
    · simp [a, Memory.putData_ne _ (by omega : r ≠ 1)]

end EF1FPO.V5ImbalanceRAM
namespace EF1FPO.V5ImbalanceRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open V5Forest V5ForestRAM

private theorem Frame.base (m : Mem) : Frame m m := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
private theorem Frame.scalar {m t : Mem} (h : Frame m t) (r : ℕ) (hr : r < 7) (q : ℚ) :
    Frame m (t.putData r q) := by
  refine ⟨fun j hj => ?_, h.index⟩
  rw [Memory.putData_ne _ (by omega : j ≠ r), h.data j hj]

private theorem Frame.cursor {m t : Mem} (h : Frame m t) (r : ℕ) (hr : ¬KeptIndex r) (q : ℕ) :
    Frame m (t.putIndex r q) := by
  refine ⟨h.data, fun j hj => ?_⟩
  have hn : j ≠ r := fun he => hr (he ▸ hj)
  rw [Memory.putIndex_ne _ hn, h.index j hj]

private theorem fold_ge {α : Type} (xs : List α) (f : α → ℚ) (a : ℚ) :
    a ≤ xs.foldl (fun x e => max x (f e)) a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons e es ih => exact (le_max_left a (f e)).trans (ih _)

private theorem row_ge {I : Instance} (f : Factors I) (i : I.Agent) (a : ℚ) (j : ℕ) :
    a ≤ rowMax f i a j := fold_ge _ _ _

private theorem table_ge {I : Instance} (f : Factors I) (j : ℕ) : 1 ≤ tableMax f j := by
  unfold tableMax
  have h (l : List I.Agent) (u : ℚ) : u ≤ l.foldl (fun x i => rowMax f i x I.m) u := by
    induction l generalizing u with
    | nil => exact le_rfl
    | cons i is ih => exact (row_ge f i u _).trans (ih _)
  exact h _ _

private theorem row_succ {I : Instance} (f : Factors I) (i : I.Agent) (a : ℚ) {j : ℕ} (hj : j < I.m) :
    rowMax f i a (j+1) = max (rowMax f i a j) (f.discrepancy i ⟨j,hj⟩) := by
  have hget : j < (List.finRange I.m).length := by simpa using hj
  unfold rowMax
  rw [List.take_succ_eq_append_getElem hget, List.foldl_append]
  simp

private theorem table_succ {I : Instance} (f : Factors I) {j : ℕ} (hj : j < I.n) :
    tableMax f (j+1) = rowMax f ⟨j,hj⟩ (tableMax f j) I.m := by
  have hget : j < (List.finRange I.n).length := by simpa using hj
  unfold tableMax
  rw [List.take_succ_eq_append_getElem hget, List.foldl_append]
  simp

private theorem setup_run {P : ℚ → Prop} {m : Mem} (h : m.AllData P) (hz : P 0) (ho : P 1) :
    Block.Eval (Memory.AllData P) setup m 4
      ((((m.putData 0 0).putData phiSlot 1).putIndex 0 (m.index 11)).putIndex 3 (m.index 13)) := by
  let a := m.putData 0 0
  let b := a.putData phiSlot 1
  let c := b.putIndex 0 (m.index 11)
  let d := c.putIndex 3 (m.index 13)
  have ha : a.AllData P := h.putData _ hz
  have hb : b.AllData P := ha.putData _ ho
  have hc : c.AllData P := hb
  have hd : d.AllData P := hc
  exact (op_const m 0 0 h ha).seq ((op_const a phiSlot 1 ha hb).seq
    ((op_addrCopy b 0 11 hb hc).seq ((op_addrCopy c 3 13 hc hd).seq (.skip hd))))

private structure RowAt {I : Instance} (P : ℚ → Prop) (f : Factors I) (m t : Mem)
    (i : I.Agent) (a : ℚ) (outer j : ℕ) : Prop where
  safe : t.AllData P
  frame : Frame m t
  zero : t.data 0 = 0
  phi : t.data phiSlot = rowMax f i a j
  val : t.index 0 = m.index 11+i.val*I.m+j
  agent : t.index 3 = m.index 13+i.val
  good : t.index 4 = m.index 10+j
  columns : t.index 5 = j
  rows : t.index 7 = outer

private theorem row_run {I : Instance} {f : Factors I} {m t : Mem} {P : ℚ → Prop}
    (input : Input f m) (arith : Arithmetic P f) (i : I.Agent) (hs : t.AllData P)
    (fr : Frame m t) (zero : t.data 0 = 0) (acc : 1 ≤ t.data phiSlot)
    (vp : t.index 0 = m.index 11+i.val*I.m) (rp : t.index 3 = m.index 13+i.val)
    (kp : t.index 4 = m.index 10) :
    ∃ u k, k ≤ rowCost I.m ∧ Block.Eval (Memory.AllData P) row t k u ∧
      RowAt P f m u i (t.data phiSlot) (t.index 7) I.m := by
  let Inv := fun j (u : Mem) => RowAt P f m u i (t.data phiSlot) (t.index 7) j
  have start : Inv 0 (t.putIndex 5 0) := ⟨hs, fr.cursor 5 (by decide) _, zero, rfl,
    by simpa using vp, by simpa using rp, by simpa using kp, by simp, by simp⟩
  obtain ⟨u,k,hk,ev,hu⟩ := forRange_invariant (safe := Memory.AllData P) (body := rowBody)
    5 6 I.m (16+2) Inv t hs start
    (fun _ _ h => ⟨h.safe,h.columns,(h.frame.index 6 (by decide)).trans input.cols⟩) (by
    intro j hj u hu
    let g : I.Good := ⟨j,hj⟩
    have valHi : 7 ≤ u.index 0 := by
      have H := input.valHigh
      rw [hu.val]; omega
    have rhoHi : 7 ≤ u.index 3 := by
      have H := input.rhoHigh
      rw [hu.agent]; omega
    have kapHi : 7 ≤ u.index 4 := by
      have H := input.kappaHigh
      rw [hu.good]; omega
    have hv : liveValue u = I.v i g := by
      rw [liveValue, hu.frame.data _ valHi, hu.val]
      exact input.vals i g
    have hr (h : 0 < liveValue u) : rhoRead u = f.rho i := by
      rw [rhoRead, hu.frame.data _ rhoHi, hu.agent]
      exact input.rho i g (hv ▸ h)
    have hk (h : 0 < liveValue u) : kappaRead u = f.kappa g := by
      rw [kappaRead, hu.frame.data _ kapHi, hu.good]
      exact input.kappa i g (hv ▸ h)
    have hq (h : 0 < liveValue u) : ratioRead u = f.ratio i g := by simp [ratioRead, Factors.ratio,hr h,hk h,hv]
    have disc : discrepancyRead u = f.discrepancy i g := by
      by_cases h : 0 < liveValue u
      · have hv' : 0 < I.v i g := hv ▸ h
        simp [discrepancyRead, Factors.discrepancy, h, hv', hq h]
      · have hv' : ¬0 < I.v i g := hv ▸ h
        simp [discrepancyRead, Factors.discrepancy, h, hv']
    have rd : EntryReady u := ⟨hu.zero, valHi, rhoHi, kapHi,
      fun h => ⟨(hr h).symm ▸ f.rho_pos i, (hk h).symm ▸ f.kappa_pos g⟩⟩
    have ea : EntryArithmetic P u := ⟨arith.one, fun h => by rw [hr h,hv]; exact arith.mul i g (hv ▸ h),
      fun h => (hq h).symm ▸ arith.div i g (hv ▸ h), fun h => (hq h).symm ▸ arith.inv i g (hv ▸ h)⟩
    have ac : 1 ≤ u.data phiSlot := hu.phi.symm ▸ acc.trans (row_ge f i _ j)
    obtain ⟨w,k,hk,ev,he⟩ := entry_correct rd hu.safe ea ac
    let x := w.putIndex 0 (w.index 0+1)
    let y := x.putIndex 4 (x.index 4+1)
    have wx : x.AllData P := ev.safe_end
    have wy : y.AllData P := wx
    have ex := op_incr w 0 0 ev.safe_end wx
    have ey : Block.Eval (Memory.AllData P) (.op (.incr 4 4)) x 1 y := op_incr x 4 4 wx wy
    have wf : Frame m w := ⟨fun r hr => (he.dataFrame r hr).trans (hu.frame.data r hr),
      fun r hr => by rw [he.indexFrame]; exact hu.frame.index r hr⟩
    refine ⟨y,k+2,by omega,ev.seq (ex.seq (ey.seq (.skip wy))), ?_⟩
    refine ⟨wy, ((wf.cursor 0 (by decide) _).cursor 4 (by decide) _).cursor 5 (by decide) _,
      he.zero.trans hu.zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change w.data phiSlot = rowMax f i (t.data phiSlot) (j+1)
      rw [he.phi, disc, hu.phi, row_succ f i _ hj]
    · simp [y,x,he.indexFrame,hu.val,Nat.add_assoc]
    · simp [y,x,he.indexFrame,hu.agent]
    · simp [y,x,he.indexFrame,hu.good,Nat.add_assoc]
    · simp [y,x,he.indexFrame,hu.columns]
    · simp [y,x,he.indexFrame,hu.rows])
  exact ⟨u,k,hk,ev,hu⟩

private structure MatrixAt {I : Instance} (P : ℚ → Prop) (f : Factors I) (m t : Mem) (j : ℕ) : Prop where
  safe : t.AllData P
  frame : Frame m t
  zero : t.data 0 = 0
  phi : t.data phiSlot = tableMax f j
  val : t.index 0 = m.index 11+j*I.m
  agent : t.index 3 = m.index 13+j
  rows : t.index 7 = j

theorem scan_correct {I : Instance} {f : Factors I} {m : Mem} {P : ℚ → Prop}
    (input : Input f m) (safe : m.AllData P) (arith : Arithmetic P f) :
    ∃ t, fragment.Run P m (cost I.n I.m) t ∧ Frame m t ∧ t.data phiSlot = f.phi := by
  let b := (((m.putData 0 0).putData phiSlot 1).putIndex 0 (m.index 11)).putIndex 3 (m.index 13)
  have eb := setup_run safe arith.zero arith.one
  have sb : b.AllData P := eb.safe_end
  have fb : Frame m b := (((Frame.base m).scalar 0 (by decide) 0).scalar phiSlot (by decide) 1).cursor
      0 (by decide) _ |>.cursor 3 (by decide) _
  let Inv := fun j (s : Mem) => MatrixAt P f m s j
  have init : Inv 0 (b.putIndex 7 0) := ⟨sb, fb.cursor 7 (by decide) _, by simp [b], rfl,
    by simp [b], by simp [b], by simp⟩
  obtain ⟨t,k,hk,ev,ht⟩ := forRange_invariant (safe := Memory.AllData P) (body := matrixBody)
    7 8 I.n (1+rowCost I.m+1) Inv b sb init
    (fun _ _ h => ⟨h.safe,h.rows,(h.frame.index 8 (by decide)).trans input.rows⟩) (by
      intro j hj u hu
      let i : I.Agent := ⟨j,hj⟩
      let v := u.putIndex 4 (u.index 10)
      have hv : v.AllData P := hu.safe
      have ex := op_addrCopy u 4 10 hu.safe hv
      have vf : Frame m v := hu.frame.cursor 4 (by decide) _
      have acc : 1 ≤ v.data phiSlot := hu.phi.symm ▸ table_ge f j
      obtain ⟨w,k,hw,ee,fr⟩ := row_run input arith i hv vf hu.zero acc
        (by simpa [v,i] using hu.val) (by simpa [v,i] using hu.agent)
        (by simpa [v] using hu.frame.index 10 (by decide))
      let z := w.putIndex 3 (w.index 3+1)
      have sz : z.AllData P := fr.safe
      have ez := op_incr w 3 3 fr.safe sz
      refine ⟨z,1+(k+1),by omega,ex.seq (ee.seq ez),?_
        ⟩
      refine ⟨sz, (fr.frame.cursor 3 (by decide) _).cursor 7 (by decide) _, fr.zero, ?_, ?_, ?_, ?_⟩
      · change w.data phiSlot = tableMax f (j+1)
        rw [fr.phi, table_succ f hj]
        simp [v,hu.phi,i]
      · simp [z,fr.val,i,Nat.succ_mul,Nat.add_assoc]
      · simp [z,fr.agent,i,Nat.add_assoc]
      · simp [z,fr.rows,v,hu.rows])
  refine ⟨t, (Fragment.Run.ofBlock (eb.seq ev)).mono ?_, ht.frame, ht.phi.trans (tableMax_phi f)⟩
  exact Nat.add_le_add_left hk 4

instance : Fragment.FixedAccess fragment := inferInstanceAs (Fragment.FixedAccess (.ofBlock block))

end EF1FPO.V5ImbalanceRAM
namespace EF1FPO.V5ImbalanceRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Forest V5ForestRAM V5RamSize

private theorem scan_arithmetic {I : Instance} {f : Factors I} {m : Mem} {A L : ℕ}
    (input : Input f m) (hs : m.AllData (Height A)) (hv : ∀ i g, Height L (I.v i g)) :
    Arithmetic (fun q => RAM.ratBits q ≤ 3+2*scanHeight A L) f := by
  have hz : Height (scanHeight A L) 0 := (show Height 0 0 by unfold Height; decide).mono (Nat.zero_le _)
  have ho : Height (scanHeight A L) 1 := (show Height 0 1 by unfold Height; decide).mono (Nat.zero_le _)
  have product (i : I.Agent) (g : I.Good) (h : 0 < I.v i g) : Height (A+L) (f.rho i * I.v i g) :=
    ((input.rho i g h) ▸ hs _).mul (hv i g)
  have ratio (i : I.Agent) (g : I.Good) (h : 0 < I.v i g) : Height (scanHeight A L) (f.ratio i g) :=
    (product i g h).div ((input.kappa i g h) ▸ hs _)
  exact ⟨hz.ratBits, ho.ratBits, fun i g h => ((product i g h).mono (Nat.le_add_right _ _)).ratBits,
    fun i g h => (ratio i g h).ratBits, fun i g h => (ratio i g h).inv.ratBits⟩

theorem scan_height {I : Instance} {f : Factors I} {m : Mem} {A L : ℕ}
    (input : Input f m) (safe : m.AllData (V5RamSize.Height A))
    (valHeight : ∀ i g, V5RamSize.Height L (I.v i g)) :
    ∃ t, fragment.Run (fun q => RAM.ratBits q ≤ 3+2*scanHeight A L) m (cost I.n I.m) t ∧
      Frame m t ∧ t.data phiSlot = f.phi := by
  have h : A ≤ scanHeight A L := by unfold scanHeight; omega
  exact scan_correct input (fun r => ((safe r).mono h).ratBits) (scan_arithmetic input safe valHeight)

open V5ForestDriverRAM in
private theorem clear_cols {I : Instance} {a : Cells I} {m : Mem} (layout : Layout I a m) (j : ℕ) :
    (clearState m j).index 6 = m.index 6 := by
  have ptr (k : ℕ) : (clearState m k).index 19 = m.index 12+k := by
    induction k with
    | zero => simp [clearState,clearSetupState]
    | succ k ih => simp [clearState,clearEnd,ih,Nat.add_assoc]
  induction j with
  | zero => simp [clearState,clearSetupState]
  | succ j ih =>
    have hf := layout.flags_high
    have hp : 6 ≠ (clearState m j).index 19 := by rw [ptr]; omega
    simpa [clearState,clearEnd,clearWrite,Memory.putIndex_ne _ hp] using ih

open V5ForestDriverRAM in
private theorem table_cols {I : Instance} {a : Cells I} {m : Mem} (h : PassSite I a m)
    {j : ℕ} (hj : j ≤ I.n) : (tableState 1 I.m m j).index 6 = m.index 6 := by
  induction j with
  | zero => simp [tableState]
  | succ j ih =>
    have hlt : j < I.n := by omega
    have H := row_indices (stride := 1) (r := 6) (j := I.m) (h.addresses j hlt).1 (by decide)
    change (rowState 1 (resetGoodState (tableState 1 I.m m j)) I.m).index 6 = _
    rw [H]
    simpa [resetGoodState] using ih hlt.le

open V5ForestDriverRAM in
private theorem repeat_cols {I : Instance} {a : Cells I} {m : Mem}
    (sites : ∀ j < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m m j)))
    {j : ℕ} (hj : j ≤ I.n+I.m) : (repeatState I.n I.m m j).index 6 = m.index 6 := by
  induction j with
  | zero => simp [repeatState]
  | succ j ih =>
    have hlt : j < I.n+I.m := by omega
    exact (table_cols (sites j hlt) le_rfl).trans (ih hlt.le)

open V5ForestDriverRAM in
private theorem driver_cols {I : Instance} {a : Cells I} {m : Mem} (layout : Layout I a m)
    (sites : Sites I a m) {j : ℕ} (hj : j ≤ I.n) : (driverState I m j).index 6 = I.m := by
  induction j with
  | zero => exact (clear_cols layout _).trans layout.cols
  | succ j ih =>
    have hlt : j < I.n := by omega
    change (rootWork I.n I.m (driverState I m j)).index 6 = I.m
    unfold rootWork
    split
    · exact ih hlt.le
    · rename_i hn
      exact (repeat_cols (sites j hlt hn) le_rfl).trans (ih hlt.le)

private theorem walk_seen {I : Instance} {s : V5ForestBuild.State I} (h : s.Valid)
    {x y : Vertex I} (hne : x ≠ y) (r : s.graph.Reachable x y) : s.seen x := by
  obtain ⟨p⟩ := r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons v w z hstep p =>
    cases x with
    | inl i =>
      cases w with
      | inl j => simp [V5ForestBuild.State.graph,SimpleGraph.fromRel] at hstep
      | inr g => exact (h.2.2.2 i g (by simpa [V5ForestBuild.State.graph,SimpleGraph.fromRel] using hstep)).1
    | inr g =>
      cases w with
      | inl i => exact (h.2.2.2 i g (by simpa [V5ForestBuild.State.graph,SimpleGraph.fromRel] using hstep)).2.1
      | inr h' => simp [V5ForestBuild.State.graph,SimpleGraph.fromRel] at hstep

private theorem live_seen {I : Instance} {i : I.Agent} {g : I.Good} (h : 0 < I.v i g) :
    (V5ForestBuild.build I).seen (.inl i) ∧ (V5ForestBuild.build I).seen (.inr g) := by
  have r : (V5ForestBuild.build I).graph.Reachable (.inl i) (.inr g) := by
    rw [(V5ForestBuild.build_spanning I).2.2]
    exact ((retainedGraph_adj i g).2 h).reachable
  exact ⟨walk_seen (V5ForestBuild.build_valid I) (by simp) r,
    walk_seen (V5ForestBuild.build_valid I) (by simp) r.symm⟩

private theorem seen_decode {I : Instance} {a : Cells I} {m : Mem} {s : V5ForestBuild.State I}
    (h : Rep a m s) {x : Vertex I} (hx : s.seen x) :
    V5ForestDriverRAM.decodedFactor a m x = m.data (a.weight x) := by
  cases e : s.scale x with
  | none => simp [V5ForestBuild.State.seen,e] at hx
  | some q => simp [V5ForestDriverRAM.decodedFactor,h.1 x,e]

theorem driver_input {I : Instance} {a : Cells I} {m : Mem}
    (layout : V5ForestDriverRAM.Layout I a m) (sites : V5ForestDriverRAM.Sites I a m)
    (align : Alignment I a m) : Input (V5ForestBuild.factors I) (V5ForestDriverRAM.result I m) := by
  let t := V5ForestDriverRAM.result I m
  have h8 : t.index 8 = m.index 8 := V5ForestDriverRAM.driver_header_frame layout sites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h10 : t.index 10 = m.index 10 := V5ForestDriverRAM.driver_header_frame layout sites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h11 : t.index 11 = m.index 11 := V5ForestDriverRAM.driver_header_frame layout sites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h13 : t.index 13 = m.index 13 := V5ForestDriverRAM.driver_header_frame layout sites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hb := V5ForestDriverRAM.driver_rep layout sites
  have hf := V5ForestDriverRAM.driver_factors layout sites
  have hbase := layout.factors_high
  have hgood : 24 ≤ t.index 10 := by rw [h10,align.goodBase]; omega
  refine ⟨driver_cols layout sites le_rfl, h8.trans layout.rows, h11.symm ▸ align.valuationHigh,
    h13.symm ▸ hbase, hgood, ?_, ?_, ?_⟩
  · intro i g
    change t.data (t.index 11+i.val*I.m+g.val) = _
    rw [h11]
    have H := align.valuationHigh
    exact (V5ForestDriverRAM.driver_data_frame layout sites (by omega) (align.disjoint i g)).trans (align.valuations i g)
  · intro i g hv
    change t.data (t.index 13+i.val) = _
    rw [h13, ← layout.agent_factors i]
    exact (seen_decode hb (live_seen hv).1).symm.trans (hf.1 i)
  · intro i g hv
    change t.data (t.index 10+g.val) = _
    rw [h10, align.goodBase, ← layout.good_factors g]
    exact (seen_decode hb (live_seen hv).2).symm.trans (hf.2 g)

private theorem widen {F : Fragment} {P Q : ℚ → Prop} {u t : Mem} {k : ℕ}
    (h : F.Run P u k t) (sub : ∀ q, P q → Q q) : F.Run Q u k t := by
  intro p pc code
  obtain ⟨j,hj,e⟩ := h p pc code
  obtain ⟨tr, htr, hend, hsafe⟩ := e.to_trace
  have run := Execution.of_trace (safe := fun s => ∀ i, Q (s.data i)) htr
    (fun l i => sub _ (hsafe l i))
  rw [hend] at run
  exact ⟨j, hj, run⟩

theorem combined_correct {I : Instance} {a : Cells I} {m : Mem} {A L : ℕ}
    (layout : V5ForestDriverRAM.Layout I a m) (sites : V5ForestDriverRAM.Sites I a m) (align : Alignment I a m)
    (safe : m.AllData (V5RamSize.Height A)) (valHeight : ∀ i g, V5RamSize.Height L (I.v i g)) :
    ∃ t, combined.Run (fun q => RAM.ratBits q ≤ 3+2*combinedHeight I A L) m
      (V5ForestDriverRAM.driverCost I.n I.m + cost I.n I.m) t ∧
      Frame (V5ForestDriverRAM.result I m) t ∧ t.data phiSlot = (V5ForestBuild.factors I).phi := by
  have h := V5ForestDriverRAM.driver_height layout sites safe valHeight
  have size : (V5ForestDriverRAM.result I m).AllData (Height (3+2*V5ForestDriverRAM.heightBudget I A L)) :=
    fun r => height_of_ratBits (h.safe_end r)
  obtain ⟨t,run,frame,value⟩ := scan_height (driver_input layout sites align) size valHeight
  have sub (q : ℚ) (hq : RAM.ratBits q ≤ 3+2*V5ForestDriverRAM.heightBudget I A L) :
      RAM.ratBits q ≤ 3+2*combinedHeight I A L := by
    unfold combinedHeight scanHeight
    omega
  exact ⟨t,(widen h sub).seq run,frame,value⟩

instance : Fragment.FixedAccess combined := by
  unfold combined
  infer_instance

theorem scan_polyCost (n m : ℕ) : cost n m ≤ RAM.polyBound 34 2 (n+m) := by
  let t := n+m+1
  have ht : 0 < t := by dsimp [t]; omega
  have h0 : 1 ≤ t^2 := by simpa using (Nat.pow_le_pow_right ht (by decide : 0 ≤ 2))
  have h1 : t ≤ t^2 := by simpa using (Nat.pow_le_pow_right ht (by decide : 1 ≤ 2))
  calc
    cost n m = n*(21*m+7)+6 := by unfold cost rowCost; ring
    _ ≤ t*(21*t+7)+6 := by gcongr <;> dsimp [t] <;> omega
    _ ≤ 34*t^2 := by nlinarith

end EF1FPO.V5ImbalanceRAM
