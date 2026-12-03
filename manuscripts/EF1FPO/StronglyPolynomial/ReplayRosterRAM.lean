import EF1FPO.StronglyPolynomial.Exact
import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Streaming RAM roster for exact replay. Comparison and path encoding are caller services. -/

set_option autoImplicit false

namespace EF1FPO.V5ReplayRosterRAM

open OAI.Optimization.LinearProgramming.RAM
open OAI.Optimization.LinearProgramming.RAM.Callable

abbrev Mem := Memory ℚ
abbrev Names (D : ℕ) := List (Fin D)
abbrev Event (D : ℕ) := Names D × Names D

structure Ports where
  base : ℕ
  len : ℕ
  tmp : ℕ
  word : ℕ
  prim : ℕ
  coord : ℕ
  primEnd : ℕ
  coordEnd : ℕ

def left (a : ℕ) : Ports := ⟨a, a+1, a+9, a+10, a+11, a+12, a+13, a+14⟩
def right (a : ℕ) : Ports := ⟨a+2, a+3, a+15, a+16, a+17, a+18, a+13, a+19⟩

def Ports.direct (r : Ports) : Set ℕ := {r.base, r.len, r.tmp, r.word, r.prim, r.coord}

def IdxFrame (W : Set ℕ) (s t : Mem) : Prop := ∀ i ∉ W, t.index i = s.index i

def ScalarFrame (W : Set ℕ) (s t : Mem) : Prop := ∀ i ∉ W, t.data i = s.data i

def Slice {D : ℕ} (enc : Fin D → ℕ) (r : Ports) (xs : Names D) (m : Mem) : Prop :=
  m.index r.len = xs.length ∧ ∀ j (hj : j < xs.length),
    m.index (m.index r.base + j) = enc xs[j]

structure Tape (n D : ℕ) where
  primitive : ℕ
  directory : Bool → ℕ
  header : Bool → Fin n → ℕ
  head : Bool → Fin n → ℕ
  encode : Fin D → ℕ

def ports (a : ℕ) (side : Bool) : Ports := if side then right a else left a

def Tape.heads {n D : ℕ} (t : Tape n D) (side : Bool) : Set ℕ :=
  Set.range (t.head side)

def Tape.writes {n D : ℕ} (t : Tape n D) (a : ℕ) (side : Bool) : Set ℕ :=
  (ports a side).direct ∪ t.heads side

def serviceSlots (a : ℕ) : Set ℕ := {a+6, a+7, a+8}

def Tape.static {n D : ℕ} (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) : Set ℕ :=
  { (left a).primEnd, (left a).coordEnd, (right a).coordEnd } ∪
  Set.range (fun e : Fin D => t.primitive + e.val) ∪
  (⋃ side, Set.range (fun i : Fin n => t.directory side + i.val)) ∪
  (⋃ side, Set.range (t.header side) ∪ Set.range (fun i : Fin n => t.header side i + 1)) ∪
  (⋃ side, ⋃ i : Fin n, Set.range (fun j : Fin (p i).length => t.head side i + 1 + j.val))

structure Resident {n D : ℕ} (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) (m : Mem) : Prop where
  pe : m.index (left a).primEnd = t.primitive + D
  ce : ∀ side, m.index (ports a side).coordEnd = t.directory side + n
  primitives : ∀ e : Fin D, m.index (t.primitive + e.val) = t.encode e
  directory : ∀ side (i : Fin n), m.index (t.directory side + i.val) = t.header side i
  base : ∀ side (i : Fin n), m.index (t.header side i) = t.head side i
  length : ∀ side (i : Fin n), m.index (t.header side i + 1) = (p i).length
  tail : ∀ side (i : Fin n) (j : ℕ) (hj : j < (p i).length),
    m.index (t.head side i + 1 + j) = t.encode (p i)[j]

structure Layout {n D : ℕ} (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) : Prop where
  readOnly : ∀ side, Disjoint (t.writes a side) (t.static a p)
  separated : Disjoint (t.writes a false) (t.writes a true)
  serviceRead : Disjoint (serviceSlots a) (t.static a p)
  serviceLeft : Disjoint (serviceSlots a) (t.writes a false)
  serviceRight : Disjoint (serviceSlots a) (t.writes a true)
  headControl : ∀ side, Disjoint (t.heads side) (ports a side).direct
  namesHigh : ∀ side (i : Fin n), a+8 < t.head side i
  primHigh : a+8 < t.primitive

inductive Kind | primitive | translate | coordinate

def pathLoad (r : Ports) : List Instr :=
  [.addrLoad r.tmp r.coord, .addrLoad r.base r.tmp, .incr r.tmp r.tmp, .addrLoad r.len r.tmp]

def prepare (r : Ports) (kind : Kind) : Block := Block.straight <|
  match kind with
  | .primitive => [.addrCopy r.base r.prim, .addrConst r.len 1]
  | .translate => pathLoad r ++ [.incr r.len r.len, .addrLoad r.word r.prim, .addrStore r.base r.word]
  | .coordinate => pathLoad r ++ [.incr r.base r.base]

private inductive StartAddress
  | literal (value : ℕ)
  | slot (register : ℕ)

private def StartAddress.instr (c : ℕ) : StartAddress → Instr
  | .literal lo => .addrConst c lo
  | .slot src => .addrCopy c src

private def StartAddress.value (m : Mem) : StartAddress → ℕ
  | .literal lo => lo
  | .slot src => m.index src

private def spanWith (start : StartAddress) (cursor hi : ℕ) (body : Block) : Block :=
  .seq (.op (start.instr cursor))
    (.loop (.addrLT cursor hi) (.seq body (.op (.incr cursor cursor))))

def span (cursor lo hi : ℕ) (body : Block) : Block := spanWith (.literal lo) cursor hi body

private structure Starts where
  primitive : StartAddress
  directory : Bool → StartAddress

private def Starts.At {n D : ℕ} (r : Starts) (t : Tape n D) (m : Mem) : Prop :=
  r.primitive.value m = t.primitive ∧ ∀ side, (r.directory side).value m = t.directory side

private def fixedStarts {n D : ℕ} (t : Tape n D) : Starts :=
  ⟨.literal t.primitive, fun side => .literal (t.directory side)⟩

private def rosterWith (bases : Starts) (a : ℕ) (side : Bool) (body : Block) : Block :=
  let r := ports a side
  let e := spanWith bases.primitive r.prim r.primEnd
  let j := spanWith (bases.directory side) r.coord r.coordEnd
  .seq (e (.seq (prepare r .primitive) body))
    (.seq (j (e (.seq (prepare r .translate) body))) (j (.seq (prepare r .coordinate) body)))

def roster {n D : ℕ} (t : Tape n D) (a : ℕ) (side : Bool) (body : Block) : Block :=
  rosterWith (fixedStarts t) a side body

def block {n D : ℕ} (t : Tape n D) (a : ℕ) (service : Block) : Block :=
  roster t a false (roster t a true service)

def fragment {n D : ℕ} (t : Tape n D) (a : ℕ) (service : Block) : Fragment :=
  .ofBlock (block t a service)

/-- These address registers hold the primitive start and the two directory starts. -/
structure RuntimePorts where
  primitive : ℕ
  directory : Bool → ℕ

def RuntimePorts.At {n D : ℕ} (r : RuntimePorts) (t : Tape n D) (m : Mem) : Prop :=
  m.index r.primitive = t.primitive ∧ ∀ side, m.index (r.directory side) = t.directory side

def RuntimePorts.Protected (r : RuntimePorts) (W : Set ℕ) : Prop :=
  r.primitive ∉ W ∧ ∀ side, r.directory side ∉ W

private def runtimeStarts (bases : RuntimePorts) : Starts :=
  ⟨.slot bases.primitive, fun side => .slot (bases.directory side)⟩

def runtimeSpan (cursor source hi : ℕ) (body : Block) : Block :=
  spanWith (.slot source) cursor hi body

def runtimeRoster (bases : RuntimePorts) (a : ℕ) (side : Bool) (body : Block) : Block :=
  rosterWith (runtimeStarts bases) a side body

def runtimeFragment (bases : RuntimePorts) (a : ℕ) (service : Block) : Fragment :=
  .ofBlock (runtimeRoster bases a false (runtimeRoster bases a true service))

instance (bases : RuntimePorts) (a : ℕ) (b : Block) : (runtimeFragment bases a b).FixedAccess := by
  unfold runtimeFragment
  infer_instance

def rosterCost (n D B : ℕ) : ℕ :=
  (D * (B + 5) + 2) + (n * (D * (B + 10) + 5) + 2) + (n * (B + 8) + 2)

def cost (n D B : ℕ) : ℕ := rosterCost n D (rosterCost n D B)

def schedule {n D : ℕ} (p : V5Exact.Paths n D) : List (Event D) :=
  (V5Exact.forms p) ×ˢ (V5Exact.forms p)


inductive Form (n D : ℕ)
  | primitive (e : Fin D)
  | translate (i : Fin n) (e : Fin D)
  | coordinate (i : Fin n)

def Kind.cost : Kind → ℕ
  | .primitive => 2
  | .translate => 7
  | .coordinate => 5

def Form.kind {n D : ℕ} : Form n D → Kind
  | .primitive _ => .primitive
  | .translate _ _ => .translate
  | .coordinate _ => .coordinate

def Form.names {n D : ℕ} (p : V5Exact.Paths n D) : Form n D → Names D
  | .primitive e => [e]
  | .translate i e => e :: p i
  | .coordinate i => p i

def Ports.prep (r : Ports) : Set ℕ := {r.base, r.len, r.tmp, r.word}

def Tape.prepareWrites {n D : ℕ} (t : Tape n D) (a : ℕ) (side : Bool) : Set ℕ :=
  (ports a side).prep ∪ t.heads side

def Ready {n D : ℕ} (t : Tape n D) (a : ℕ) (side : Bool) (f : Form n D) (m : Mem) : Prop :=
  let r := ports a side
  match f with
  | .primitive e => m.index r.prim = t.primitive + e.val
  | .translate i e => m.index r.coord = t.directory side + i.val ∧ m.index r.prim = t.primitive + e.val
  | .coordinate i => m.index r.coord = t.directory side + i.val

structure Prepared {n D : ℕ} (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (side : Bool) (xs : Names D) (m : Mem) : Prop where
  names : Slice t.encode (ports a side) xs m
  high : a + 8 < m.index (ports a side).base
  footprint : ∀ j < xs.length,
    m.index (ports a side).base + j ∈ t.static a p ∪ t.writes a side

def Stable {n D : ℕ} (t : Tape n D) (a : ℕ) (H : List (Event D) → Mem → Prop) : Prop :=
  ∀ pre (m u : Mem), IdxFrame (t.writes a false ∪ t.writes a true) m u → u.data = m.data →
    H pre m → H pre u

def PairService {n D : ℕ} (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (service : Block) (P : ℚ → Prop) (B : ℕ) (S : Set ℕ) (H : List (Event D) → Mem → Prop) : Prop :=
  ∀ pre xs ys m, m.AllData P → Resident t a p m → Prepared t a p false xs m →
    Prepared t a p true ys m → xs.length ≤ n+1 → ys.length ≤ n+1 → H pre m →
    ∃ u k, k ≤ B ∧ Block.Eval (Memory.AllData P) service m k u ∧ H (pre ++ [(xs, ys)]) u ∧
      IdxFrame (serviceSlots a) m u ∧ ScalarFrame S m u


open Block.Eval
variable {n D : ℕ}

private theorem IdxFrame.refl (W : Set ℕ) (m : Mem) : IdxFrame W m m := fun _ _ => rfl

private theorem IdxFrame.mono {U W : Set ℕ} {m u : Mem} (h : IdxFrame U m u)
    (hUW : U ⊆ W) : IdxFrame W m u := fun i hi => h i fun hm => hi (hUW hm)

private theorem IdxFrame.trans {W : Set ℕ} {m u v : Mem} (h : IdxFrame W m u)
    (g : IdxFrame W u v) : IdxFrame W m v := fun i hi => (g i hi).trans (h i hi)

private theorem IdxFrame.put {W : Set ℕ} {m u : Mem} (h : IdxFrame W m u) {i : ℕ}
    (hi : i ∈ W) (x : ℕ) : IdxFrame W m (u.putIndex i x) := by
  intro j hj
  have hne : j ≠ i := fun e => hj (by simpa [e] using hi)
  rw [Memory.putIndex_ne u hne, h j hj]

private theorem IdxFrame.protect {U W : Set ℕ} {m u : Mem} (h : IdxFrame U m u)
    (d : Disjoint U W) {i : ℕ} (hi : i ∈ W) : u.index i = m.index i :=
  h i fun e => Set.disjoint_left.mp d e hi

private theorem Tape.prep_subset (t : Tape n D) (a : ℕ) (side : Bool) :
    t.prepareWrites a side ⊆ t.writes a side := by
  intro i
  simp [Tape.prepareWrites, Tape.writes, Ports.prep, Ports.direct]
  tauto

private theorem Tape.prim_mem (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) (e : Fin D) :
    t.primitive + e.val ∈ t.static a p := by
  unfold Tape.static
  simp only [Set.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, rfl⟩)))

private theorem Tape.tail_mem (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (side : Bool) (i : Fin n) (j : Fin (p i).length) :
    t.head side i + 1 + j.val ∈ t.static a p := by
  unfold Tape.static
  exact Or.inr (Set.mem_iUnion.mpr ⟨side, Set.mem_iUnion.mpr ⟨i, ⟨j, rfl⟩⟩⟩)

private theorem Tape.dir_mem (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (side : Bool) (i : Fin n) : t.directory side + i.val ∈ t.static a p := by
  unfold Tape.static
  exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨side, ⟨i,rfl⟩⟩)))

private theorem Tape.header_mem (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (side : Bool) (i : Fin n) : t.header side i ∈ t.static a p := by
  unfold Tape.static
  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨side, Or.inl ⟨i,rfl⟩⟩))

private theorem Tape.length_mem (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (side : Bool) (i : Fin n) : t.header side i + 1 ∈ t.static a p := by
  unfold Tape.static
  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨side, Or.inr ⟨i,rfl⟩⟩))

private theorem Tape.end_mem (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) (side : Bool) :
    (ports a side).primEnd ∈ t.static a p ∧ (ports a side).coordEnd ∈ t.static a p := by
  cases side <;> simp [Tape.static, ports, left, right]

private theorem Resident.frame {t : Tape n D} {a : ℕ} {p : V5Exact.Paths n D} {m u : Mem}
    {W : Set ℕ} (res : Resident t a p m) (h : IdxFrame W m u) (hw : Disjoint W (t.static a p)) :
    Resident t a p u := by
  have keep : ∀ {i : ℕ}, i ∈ t.static a p → u.index i = m.index i := fun {_} => h.protect hw
  refine ⟨?_, fun side => (keep (t.end_mem a p side).2).trans (res.ce side),
    fun e => (keep (t.prim_mem a p e)).trans (res.primitives e),
    fun side i => (keep (t.dir_mem a p side i)).trans (res.directory side i),
    fun side i => (keep (t.header_mem a p side i)).trans (res.base side i),
    fun side i => (keep (t.length_mem a p side i)).trans (res.length side i),
    fun side i j hj => (keep (t.tail_mem a p side i ⟨j,hj⟩)).trans (res.tail side i j hj)⟩
  exact (keep (t.end_mem a p false).1).trans res.pe

/-- The path tape remains resident when its static address cells are unchanged. -/
theorem Resident.frame_on {t : Tape n D} {a : ℕ} {p : V5Exact.Paths n D} {m u : Mem}
    (res : Resident t a p m) (kept : ∀ i ∈ t.static a p, u.index i = m.index i) :
    Resident t a p u := by
  apply res.frame (W := (t.static a p)ᶜ)
  · intro i hi
    exact kept i (by simpa using hi)
  · exact Set.disjoint_left.mpr (fun _ h hn => h hn)

private theorem Prepared.frame {t : Tape n D} {a : ℕ} {p : V5Exact.Paths n D} {m u : Mem}
    {W : Set ℕ} {side : Bool} {xs : Names D} (pr : Prepared t a p side xs m)
    (h : IdxFrame W m u) (hs : Disjoint W (t.static a p))
    (hw : Disjoint W (t.writes a side)) : Prepared t a p side xs u := by
  have keep : ∀ {i : ℕ}, i ∈ t.writes a side → u.index i = m.index i := fun {_} => h.protect hw
  have hb : u.index (ports a side).base = m.index (ports a side).base :=
    keep (by simp [Tape.writes, Ports.direct])
  have hl : u.index (ports a side).len = m.index (ports a side).len :=
    keep (by simp [Tape.writes, Ports.direct])
  refine ⟨⟨hl.trans pr.names.1, ?_⟩, hb ▸ pr.high, ?_⟩
  · intro j hj
    rw [hb]
    exact ((pr.footprint j hj).elim (h.protect hs) keep).trans (pr.names.2 j hj)
  · simpa only [hb] using pr.footprint

private theorem pathLoad_correct (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) (side : Bool)
    (i : Fin n) (P : ℚ → Prop) (m : Mem) (hm : m.AllData P)
    (lay : Layout t a p) (res : Resident t a p m)
    (hi : m.index (ports a side).coord = t.directory side + i.val) :
    let r := ports a side
    ∃ u, Block.Eval (Memory.AllData P) (.straight (pathLoad r)) m 4 u ∧
      u.index r.base = t.head side i ∧ u.index r.len = (p i).length ∧
      IdxFrame (t.prepareWrites a side) m u ∧ u.data = m.data := by
  let r := ports a side
  let u₁ := m.putIndex r.tmp (t.header side i)
  let u₂ := u₁.putIndex r.base (t.head side i)
  let u₃ := u₂.putIndex r.tmp (t.header side i + 1)
  let u₄ := u₃.putIndex r.len (p i).length
  have f₁ := (IdxFrame.refl (t.prepareWrites a side) m).put (i := r.tmp)
    (by simp [r, Tape.prepareWrites, Ports.prep]) (t.header side i)
  have f₂ := f₁.put (i := r.base) (by simp [r, Tape.prepareWrites, Ports.prep]) (t.head side i)
  have f₃ := f₂.put (i := r.tmp) (by simp [r, Tape.prepareWrites, Ports.prep]) (t.header side i + 1)
  have f₄ := f₃.put (i := r.len) (by simp [r, Tape.prepareWrites, Ports.prep]) (p i).length
  have hv : Disjoint (t.prepareWrites a side) (t.static a p) :=
    (lay.readOnly side).mono_left (t.prep_subset a side)
  have v₁ := res.frame f₁ hv
  have v₃ := res.frame f₃ hv
  have bt : r.tmp ≠ r.base := by cases side <;> simp [r, ports, left, right]
  have bl : r.base ≠ r.len := by cases side <;> simp [r, ports, left, right]
  have hs₁ : u₁.AllData P := hm
  have hs₂ : u₂.AllData P := hm
  have hs₃ : u₃.AllData P := hm
  have hs₄ : u₄.AllData P := hm
  have e₁ : Block.Eval (Memory.AllData P) (.op (.addrLoad r.tmp r.coord)) m 1 u₁ := by
    have hh : m.index (m.index r.coord) = t.header side i := by
      rw [show m.index r.coord = _ from hi, res.directory side i]
    simpa only [hh,u₁] using (op_addrLoad m r.tmp r.coord hm hm)
  have e₂ : Block.Eval (Memory.AllData P) (.op (.addrLoad r.base r.tmp)) u₁ 1 u₂ := by
    have hh : u₁.index (u₁.index r.tmp) = t.head side i := by
      rw [show u₁.index r.tmp = t.header side i by simp [u₁], v₁.base]
    simpa only [hh] using (op_addrLoad u₁ r.base r.tmp hs₁ (by rw [hh]; exact hs₂))
  have e₃ : Block.Eval (Memory.AllData P) (.op (.incr r.tmp r.tmp)) u₂ 1 u₃ := by
    have hh : u₂.index r.tmp = t.header side i := by simp [u₂, u₁, Memory.putIndex_ne _ bt]
    simpa only [hh] using (op_incr u₂ r.tmp r.tmp hs₂ (by rw [hh]; exact hs₃))
  have e₄ : Block.Eval (Memory.AllData P) (.op (.addrLoad r.len r.tmp)) u₃ 1 u₄ := by
    have hh : u₃.index (u₃.index r.tmp) = (p i).length := by
      rw [show u₃.index r.tmp = t.header side i + 1 by simp [u₃], v₃.length]
    simpa only [hh] using (op_addrLoad u₃ r.len r.tmp hs₃ (by rw [hh]; exact hs₄))
  exact ⟨u₄,e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip hs₄)))),
    by change u₄.index r.base = _
       simp [u₄,u₃,u₂,Memory.putIndex_ne _ bl,Memory.putIndex_ne _ bt.symm],
    by change u₄.index r.len = _
       simp [u₄], f₄, rfl⟩

private theorem straight_append_eval {P : ℚ → Prop} {l r : List Instr} {m u v : Mem}
    {k j : ℕ} (hl : Block.Eval (Memory.AllData P) (.straight l) m k u)
    (hr : Block.Eval (Memory.AllData P) (.straight r) u j v) :
    Block.Eval (Memory.AllData P) (.straight (l ++ r)) m (k+j) v := by
  induction l generalizing m k with
  | nil =>
    cases hl
    simpa using hr
  | cons i l ih =>
    cases hl with
    | seq first rest =>
      simpa only [Block.straight, List.cons_append, Nat.add_assoc] using first.seq (ih rest)

private theorem cursors_not_prep (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) (side : Bool)
    (lay : Layout t a p) :
    (ports a side).prim ∉ t.prepareWrites a side ∧ (ports a side).coord ∉ t.prepareWrites a side := by
  have ne (j : ℕ) (hd : j ∈ (ports a side).direct) : j ∉ t.heads side :=
    fun hh => Set.disjoint_left.mp (lay.headControl side) hh hd
  refine ⟨?_, ?_⟩
  · rw [Tape.prepareWrites, Set.mem_union, not_or]
    exact ⟨by cases side <;> simp [ports,left,right,Ports.prep], ne _ (by simp [Ports.direct])⟩
  · rw [Tape.prepareWrites, Set.mem_union, not_or]
    exact ⟨by cases side <;> simp [ports,left,right,Ports.prep], ne _ (by simp [Ports.direct])⟩

theorem prepare_correct (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) (side : Bool)
    (form : Form n D) (P : ℚ → Prop) (m : Mem) (hm : m.AllData P)
    (lay : Layout t a p) (res : Resident t a p m) (hready : Ready t a side form m) :
    ∃ u, Block.Eval (Memory.AllData P) (prepare (ports a side) form.kind) m form.kind.cost u ∧
      Prepared t a p side (form.names p) u ∧ IdxFrame (t.prepareWrites a side) m u ∧ u.data = m.data := by
  let r := ports a side
  let W := t.prepareWrites a side
  have wbase : r.base ∈ W := by simp [W,r,Tape.prepareWrites,Ports.prep]
  have wlen : r.len ∈ W := by simp [W,r,Tape.prepareWrites,Ports.prep]
  have wword : r.word ∈ W := by simp [W,r,Tape.prepareWrites,Ports.prep]
  have hs : Disjoint W (t.static a p) := (lay.readOnly side).mono_left (t.prep_subset a side)
  have bl : r.base ≠ r.len := by cases side <;> simp [r,ports,left,right]
  have bw : r.base ≠ r.word := by cases side <;> simp [r,ports,left,right]
  have lw : r.len ≠ r.word := by cases side <;> simp [r,ports,left,right]
  cases form with
  | primitive e =>
    have h : m.index r.prim = t.primitive + e.val := hready
    let u₁ := m.putIndex r.base (m.index r.prim)
    let u₂ := u₁.putIndex r.len 1
    have f := ((IdxFrame.refl W m).put wbase (m.index r.prim)).put wlen 1
    have hb : u₂.index r.base = t.primitive + e.val := by simp [u₂,u₁,Memory.putIndex_ne _ bl,h]
    refine ⟨u₂, (op_addrCopy m r.base r.prim hm hm).seq ((op_addrConst u₁ r.len 1 hm hm).seq (.skip hm)),
      ⟨⟨by simp [u₂,r,Form.names], ?_⟩, ?_, ?_⟩, f, rfl⟩
    · intro j hj
      have hj' : j = 0 := by simpa [Form.names] using hj
      subst j
      rw [hb]
      simpa [Form.names] using ((res.frame f hs).primitives e)
    · rw [hb]
      have := lay.primHigh
      omega
    · intro j hj
      have hj' : j = 0 := by simpa [Form.names] using hj
      apply Or.inl
      change u₂.index r.base + j ∈ _
      simpa only [hb,hj',Nat.add_zero] using t.prim_mem a p e
  | coordinate i =>
    obtain ⟨u,he,hb,hl,hf,hd⟩ := pathLoad_correct t a p side i P m hm lay res hready
    let v := u.putIndex r.base (u.index r.base + 1)
    have f := hf.put wbase (u.index r.base + 1)
    have hb' : v.index r.base = t.head side i + 1 := by simp [v,hb,r]
    have hl' : v.index r.len = (p i).length := by simp [v,Memory.putIndex_ne _ bl.symm,hl,r]
    have htail := (res.frame f hs).tail side i
    have ev := op_incr u r.base r.base he.safe_end he.safe_end
    have er := straight_append_eval (r := [.incr r.base r.base]) he (ev.seq (.skip ev.safe_end))
    refine ⟨v, er, ⟨⟨hl', ?_⟩, ?_, ?_⟩, f, hd⟩
    · intro j hj
      rw [hb']
      exact htail j hj
    · rw [hb']
      exact (lay.namesHigh side i).trans (Nat.lt_succ_self _)
    · intro j hj
      rw [hb']
      exact Or.inl (t.tail_mem a p side i ⟨j,hj⟩)
  | translate i e =>
    have h : m.index r.coord = t.directory side + i.val ∧ m.index r.prim = t.primitive + e.val := hready
    obtain ⟨u,he,hb,hl,hf,hd⟩ := pathLoad_correct t a p side i P m hm lay res h.1
    let u₁ := u.putIndex r.len (u.index r.len + 1)
    have f₁ := hf.put wlen (u.index r.len + 1)
    have hp : u₁.index (u₁.index r.prim) = t.encode e := by
      have hp' := (f₁ r.prim (cursors_not_prep t a p side lay).1).trans h.2
      rw [hp', (res.frame f₁ hs).primitives]
    let u₂ := u₁.putIndex r.word (t.encode e)
    have f₂ := f₁.put wword (t.encode e)
    have hb₂ : u₂.index r.base = t.head side i := by
      simp [u₂,u₁,Memory.putIndex_ne _ bl,Memory.putIndex_ne _ bw,hb,r]
    have hpfx : t.head side i ∈ t.heads side := ⟨i,rfl⟩
    have hbne : r.base ≠ t.head side i := fun h => Set.disjoint_left.mp (lay.headControl side) hpfx
      (by rw [← h]; simp [r,Ports.direct])
    have hlne : r.len ≠ t.head side i := fun h => Set.disjoint_left.mp (lay.headControl side) hpfx
      (by rw [← h]; simp [r,Ports.direct])
    let v := u₂.putIndex (t.head side i) (t.encode e)
    have f := f₂.put (Or.inr hpfx) (t.encode e)
    have hb' : v.index r.base = t.head side i := by simp [v, Memory.putIndex_ne _ hbne,hb₂]
    have hl' : v.index r.len = (p i).length + 1 := by
      simp [v,u₂,u₁,Memory.putIndex_ne _ hlne,Memory.putIndex_ne _ lw,hl,r]
    have htail := (res.frame f hs).tail side i
    have e₁ := op_incr u r.len r.len he.safe_end he.safe_end
    have e₂ : Block.Eval (Memory.AllData P) (.op (.addrLoad r.word r.prim)) u₁ 1 u₂ := by
      simpa only [hp] using op_addrLoad u₁ r.word r.prim e₁.safe_end (by rw [hp]; exact e₁.safe_end)
    have e₃ : Block.Eval (Memory.AllData P) (.op (.addrStore r.base r.word)) u₂ 1 v := by
      have hh : u₂.index r.word = t.encode e := by simp [u₂]
      simpa only [hb₂,hh] using op_addrStore u₂ r.base r.word e₂.safe_end (by rw [hb₂,hh]; exact e₂.safe_end)
    have er := straight_append_eval (r := [.incr r.len r.len, .addrLoad r.word r.prim, .addrStore r.base r.word])
      he (e₁.seq (e₂.seq (e₃.seq (.skip e₃.safe_end))))
    refine ⟨v, er, ⟨⟨hl',?_⟩,by rw [hb']; exact lay.namesHigh side i,?_⟩,f,hd⟩
    · intro j hj
      rw [hb']
      cases j with
      | zero => simp [Form.names,v]
      | succ j =>
        have hj' : j < (p i).length := by simpa [Form.names] using hj
        have hj'' : t.head side i + (j+1) = t.head side i + 1 + j := by omega
        rw [hj'']
        simpa [Form.names] using htail j hj'
    · intro j hj
      rw [hb']
      cases j with
      | zero => simpa using (Or.inr (Or.inr hpfx) : t.head side i ∈ t.static a p ∪ t.writes a side)
      | succ j =>
        have hj' : j < (p i).length := by simpa [Form.names] using hj
        exact Or.inl (by simpa [Nat.add_comm j 1,Nat.add_assoc] using t.tail_mem a p side i ⟨j,hj'⟩)

private def Walk {α : Type} (P : ℚ → Prop) (W S : Set ℕ) (I : List α → Mem → Prop)
    (b : Block) (xs : List α) (B : ℕ) : Prop :=
  ∀ pre m, m.AllData P → I pre m →
    ∃ u k, k ≤ B ∧ Block.Eval (Memory.AllData P) b m k u ∧ I (pre ++ xs) u ∧
      IdxFrame W m u ∧ ScalarFrame S m u

private theorem ScalarFrame.trans {S : Set ℕ} {m u v : Mem} (h : ScalarFrame S m u)
    (g : ScalarFrame S u v) : ScalarFrame S m v := fun i hi => (g i hi).trans (h i hi)

private theorem Walk.mono {α : Type} {P : ℚ → Prop} {W W' S : Set ℕ} {I : List α → Mem → Prop}
    {b : Block} {xs : List α} {B B' : ℕ} (h : Walk P W S I b xs B) (hw : W ⊆ W') (hb : B ≤ B') :
    Walk P W' S I b xs B' := by
  intro pre m hm hi
  obtain ⟨u,k,hk,e,inv,f,g⟩ := h pre m hm hi
  exact ⟨u,k,hk.trans hb,e,inv,f.mono hw,g⟩

private theorem Walk.seq {α : Type} {P : ℚ → Prop} {W S : Set ℕ} {I : List α → Mem → Prop}
    {b c : Block} {xs ys : List α} {B C : ℕ} (h : Walk P W S I b xs B)
    (g : Walk P W S I c ys C) : Walk P W S I (.seq b c) (xs ++ ys) (B + C) := by
  intro pre m hm hi
  obtain ⟨u,k,hk,e,inv,f,d⟩ := h pre m hm hi
  obtain ⟨v,l,hl,e',inv',f',d'⟩ := g _ u e.safe_end inv
  exact ⟨v,k+l,Nat.add_le_add hk hl,e.seq e',by simpa [List.append_assoc] using inv',f.trans f',d.trans d'⟩

private theorem span_walk {α : Type} {P : ℚ → Prop} {W S : Set ℕ} {I : List α → Mem → Prop}
    {b : Block} (start : StartAddress) (c lo hi B : ℕ) (L : List (List α))
    (hsource : ∀ pre m, I pre m → start.value m = lo)
    (hend : ∀ pre m, I pre m → m.index hi = lo + L.length)
    (hput : ∀ pre m x, I pre m → I pre (m.putIndex c x))
    (hstep : ∀ j (hj : j < L.length),
      Walk P W S (fun pre m => I pre m ∧ m.index c = lo+j) b L[j] B) :
    Walk P (insert c W) S I (spanWith start c hi b) L.flatten (L.length*(B+3)+2) := by
  intro pre m hm inv
  let J (j : ℕ) (u : Mem) := u.AllData P ∧ u.index c = lo+j ∧ I (pre ++ (L.take j).flatten) u ∧
    IdxFrame (insert c W) m u ∧ ScalarFrame S m u
  let u := m.putIndex c lo
  have hinit : J 0 u := ⟨hm, by simp [u], by simpa using hput pre m lo inv,
    (IdxFrame.refl (insert c W) m).put (by simp) lo, fun _ _ => rfl⟩
  obtain ⟨v,k,hk,ev,hs,_,hv,hf,hd⟩ := loop_invariant (safe := Memory.AllData P)
    (c := .addrLT c hi) (body := .seq b (.op (.incr c c))) J u L.length (B+1) hinit (by
      intro j hj x ⟨hx,hci,hv,hfr,hsr⟩
      obtain ⟨y,l,hl,eb,hy,hf',hd'⟩ := hstep j hj _ x hx ⟨hv,hci⟩
      have ey := op_incr y c c eb.safe_end eb.safe_end
      refine ⟨by simp [Cond.test,hci,hend _ x hv,hj], y.putIndex c (y.index c+1), l+1,
        Nat.add_le_add_right hl 1, eb.seq ey, eb.safe_end, by simp [hy.2,Nat.add_assoc], ?_, ?_, hsr.trans hd'⟩
      · rw [List.take_succ_eq_append_getElem hj, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, ← List.append_assoc]
        exact hput _ y _ hy.1
      · exact (hfr.trans (hf'.mono (by intro i h; exact Set.mem_insert_of_mem _ h))).put (by simp) _) (by
      intro x ⟨hx,hci,hv,_,_⟩
      exact ⟨by simp [Cond.test,hci,hend _ x hv],hx⟩)
  change k ≤ L.length*(B+3)+1 at hk
  have init : Block.Eval (Memory.AllData P) (.op (start.instr c)) m 1 u := by
    have h := hsource pre m inv
    cases start with
    | literal value =>
      change value = lo at h
      simpa [StartAddress.instr, u, h] using op_addrConst m c value hm hm
    | slot register =>
      change m.index register = lo at h
      simpa [StartAddress.instr, u, h] using op_addrCopy m c register hm hm
  refine ⟨v,1+k,by omega,init.seq ev, ?_,hf,hd⟩
  simpa using hv

private theorem span_ofFn {α : Type} {P : ℚ → Prop} {W S : Set ℕ} {I : List α → Mem → Prop}
    {b : Block} {N : ℕ} (start : StartAddress) (c lo hi B : ℕ) (L : Fin N → List α)
    (hsource : ∀ pre m, I pre m → start.value m = lo)
    (hend : ∀ pre m, I pre m → m.index hi = lo + N)
    (hput : ∀ pre m x, I pre m → I pre (m.putIndex c x))
    (hstep : ∀ j : Fin N, Walk P W S (fun pre m => I pre m ∧ m.index c = lo+j.val) b (L j) B) :
    Walk P (insert c W) S I (spanWith start c hi b) (List.ofFn L).flatten (N*(B+3)+2) := by
  have h := span_walk (P := P) (W := W) (S := S) (I := I) (b := b) start c lo hi B (List.ofFn L)
    hsource (by simpa only [List.length_ofFn] using hend) hput (by
      intro j hj
      simpa only [List.getElem_ofFn] using hstep ⟨j, by simpa only [List.length_ofFn] using hj⟩)
  simpa only [List.length_ofFn] using h

private theorem forms_flatMap {α : Type} (p : V5Exact.Paths n D) (X : Names D → List α) :
    (V5Exact.forms p).flatMap X =
      (List.ofFn (fun e : Fin D => X [e])).flatten ++
      ((List.ofFn (fun i : Fin n => (List.ofFn (fun e : Fin D => X (e :: p i))).flatten)).flatten ++
       (List.ofFn (fun i : Fin n => X (p i))).flatten) := by
  simp [V5Exact.forms, SProd.sprod, List.product, List.flatMap_def, List.finRange,
    List.map_ofFn, List.flatten_flatten, Function.comp_def, List.append_assoc]

private theorem Form.names_length (p : V5Exact.Paths n D) (hp : ∀ i, (p i).length ≤ n)
    (f : Form n D) : (f.names p).length ≤ n + 1 := by
  cases f with
  | primitive e => simp [Form.names]
  | translate i e => exact Nat.succ_le_succ (hp i)
  | coordinate i => exact (hp i).trans (Nat.le_succ n)

private theorem IdxFrame.put_single (m : Mem) (i x : ℕ) : IdxFrame ({i} : Set ℕ) m (m.putIndex i x) :=
  (IdxFrame.refl {i} m).put (by simp) x

private def Visit {α : Type} (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D) (side : Bool)
    (b : Block) (P : ℚ → Prop) (B : ℕ) (W S : Set ℕ) (I : List α → Mem → Prop)
    (X : Names D → List α) : Prop :=
  ∀ pre xs m, m.AllData P → Resident t a p m → Prepared t a p side xs m → xs.length ≤ n+1 → I pre m →
    ∃ u k, k ≤ B ∧ Block.Eval (Memory.AllData P) b m k u ∧ I (pre ++ X xs) u ∧
      IdxFrame W m u ∧ ScalarFrame S m u

private theorem Ready.frame {t : Tape n D} {a : ℕ} {side : Bool} {f : Form n D}
    {m u : Mem} {W : Set ℕ} (hr : Ready t a side f m) (h : IdxFrame W m u)
    (hp : (ports a side).prim ∉ W) (hc : (ports a side).coord ∉ W) : Ready t a side f u := by
  have he := h _ hp
  have hj := h _ hc
  cases f <;> simpa only [Ready,he,hj] using hr

private theorem roster_walk {α : Type} (bases : Starts) (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (side : Bool) (b : Block) (P : ℚ → Prop) (B : ℕ) (W S : Set ℕ)
    (I : List α → Mem → Prop) (X : Names D → List α)
    (lay : Layout t a p) (hp : ∀ i, (p i).length ≤ n)
    (hw : Disjoint W (t.writes a side)) (hst : Disjoint W (t.static a p))
    (stable : ∀ pre m u, IdxFrame (t.writes a side) m u → u.data = m.data → I pre m → I pre u)
    (starts : ∀ pre m, I pre m → bases.At t m)
    (visit : Visit t a p side b P B W S I X) :
    Walk P (t.writes a side ∪ W) S (fun pre m => I pre m ∧ Resident t a p m)
      (rosterWith bases a side b) ((V5Exact.forms p).flatMap X) (rosterCost n D B) := by
  let r := ports a side
  let J : List α → Mem → Prop := fun pre m => I pre m ∧ Resident t a p m
  let V := t.prepareWrites a side ∪ W
  have eown : r.prim ∈ t.writes a side := by simp [r,Tape.writes,Ports.direct]
  have jown : r.coord ∈ t.writes a side := by simp [r,Tape.writes,Ports.direct]
  have ep : r.prim ∉ W := fun h => Set.disjoint_left.mp hw h eown
  have jp : r.coord ∉ W := fun h => Set.disjoint_left.mp hw h jown
  have ed : r.coord ≠ r.prim := by cases side <;> simp [r,ports,left,right]
  have wr (pre : List α) (m : Mem) (k x : ℕ) (hk : k ∈ t.writes a side) (h : J pre m) :
      J pre (m.putIndex k x) := by
    have hframe : IdxFrame (t.writes a side) m (m.putIndex k x) :=
      (IdxFrame.refl _ m).put hk x
    exact ⟨stable pre m _ hframe rfl h.1,h.2.frame hframe (lay.readOnly side)⟩
  have he (pre : List α) (m : Mem) (h : J pre m) : m.index r.primEnd = t.primitive + D := by
    cases side <;> exact h.2.pe
  have se (pre : List α) (m : Mem) (h : J pre m) : bases.primitive.value m = t.primitive :=
    (starts pre m h.1).1
  have sj (pre : List α) (m : Mem) (h : J pre m) : (bases.directory side).value m = t.directory side :=
    (starts pre m h.1).2 side
  have hj (pre : List α) (m : Mem) (h : J pre m) : m.index r.coordEnd = t.directory side + n :=
    h.2.ce side
  have one (f : Form n D) : Walk P V S (fun pre m => J pre m ∧ Ready t a side f m)
      (.seq (prepare r f.kind) b) (X (f.names p)) (B + f.kind.cost) := by
    intro pre m hm h
    obtain ⟨u,e,pr,fr,da⟩ := prepare_correct t a p side f P m hm lay h.1.2 h.2
    have fr' := fr.mono (t.prep_subset a side)
    have hr := h.1.2.frame fr' (lay.readOnly side)
    obtain ⟨v,k,hk,e',qi,fr₂,da₂⟩ := visit pre _ u e.safe_end hr pr (f.names_length p hp)
      (stable pre m u fr' da h.1.1)
    obtain ⟨ec,jc⟩ := cursors_not_prep t a p side lay
    refine ⟨v,f.kind.cost+k,by omega,e.seq e', ⟨⟨qi,hr.frame fr₂ hst⟩, ?_⟩, ?_, ?_⟩
    · exact (h.2.frame fr ec jc).frame fr₂ ep jp
    · exact (fr.mono (fun _ g => Or.inl g)).trans (fr₂.mono (fun _ g => Or.inr g))
    · intro k hk
      rw [da₂ k hk,da]
  have w₀ : V ⊆ t.writes a side ∪ W := by
    intro j hj'
    exact hj'.elim (fun h => Or.inl (t.prep_subset a side h)) Or.inr
  have we : insert r.prim V ⊆ t.writes a side ∪ W := by
    intro j hj'
    rcases Set.mem_insert_iff.mp hj' with h | h
    · exact Or.inl (h.symm ▸ eown)
    · exact w₀ h
  have wi : insert r.coord V ⊆ t.writes a side ∪ W := by
    intro j hj'
    rcases Set.mem_insert_iff.mp hj' with h | h
    · exact Or.inl (h.symm ▸ jown)
    · exact w₀ h
  have wt : insert r.coord (insert r.prim V) ⊆ t.writes a side ∪ W := by
    intro j hj'
    rcases Set.mem_insert_iff.mp hj' with h | h
    · exact Or.inl (h.symm ▸ jown)
    · exact we h
  have hprim := span_ofFn (P := P) (W := V) (S := S) (I := J) (b := .seq (prepare r .primitive) b)
    bases.primitive r.prim t.primitive r.primEnd (B+2)
    (fun e : Fin D => X [e]) se he (fun pre m x => wr pre m r.prim x eown) (by
      intro e
      exact one (.primitive e))
  have hcoord := span_ofFn (P := P) (W := V) (S := S) (I := J) (b := .seq (prepare r .coordinate) b)
    (bases.directory side) r.coord (t.directory side) r.coordEnd (B+5)
    (fun i : Fin n => X (p i)) sj hj (fun pre m x => wr pre m r.coord x jown) (by
      intro i
      exact one (.coordinate i))
  have htrans := span_ofFn (P := P) (W := insert r.prim V) (S := S) (I := J)
    (b := spanWith bases.primitive r.prim r.primEnd (.seq (prepare r .translate) b))
    (bases.directory side) r.coord (t.directory side) r.coordEnd (D*(B+10)+2)
    (fun i : Fin n => (List.ofFn (fun e : Fin D => X (e :: p i))).flatten)
    sj hj (fun pre m x => wr pre m r.coord x jown) (by
      intro i
      let Ji := fun pre m => J pre m ∧ m.index r.coord = t.directory side + i.val
      have u := span_ofFn (P := P) (W := V) (S := S) (I := Ji) (b := .seq (prepare r .translate) b)
        bases.primitive r.prim t.primitive r.primEnd (B+7) (fun e : Fin D => X (e :: p i))
        (fun pre m h => se pre m h.1) (fun pre m h => he pre m h.1)
        (fun pre m x h => ⟨wr pre m _ x eown h.1, by simpa [Memory.putIndex_ne _ ed] using h.2⟩) (by
          intro e pre m hm h
          obtain ⟨u,k,hk,ev,qi,ifr,dfr⟩ := one (.translate i e) pre m hm ⟨h.1.1,h.1.2,h.2⟩
          exact ⟨u,k,hk,ev,⟨⟨qi.1,qi.2.1⟩,qi.2.2⟩,ifr,dfr⟩)
      exact u)
  have combined := (hprim.mono we le_rfl).seq ((htrans.mono wt le_rfl).seq (hcoord.mono wi le_rfl))
  rw [forms_flatMap]
  simpa only [J, r, rosterWith, rosterCost, Nat.add_assoc] using combined

/-- The contiguous address tape uses the same indirection as the native sparse sign product. -/
theorem Prepared.factor_read {t : Tape n D} {a : ℕ} {p : V5Exact.Paths n D} {side : Bool}
    {xs : Names D} {m : Mem} (pr : Prepared t a p side xs m) (r : Fin D → ℚ)
    (stored : ∀ e, m.data (t.encode e) = r e) (j : ℕ) (hj : j < xs.length) :
    m.data (m.index (m.index (ports a side).base + j)) = r xs[j] := by
  rw [pr.names.2 j hj, stored]

theorem schedule_rows (p : V5Exact.Paths n D) :
    ((schedule p).map (fun uv => V5Replay.comparison uv.1 uv.2)) = V5Exact.record p ∧
      (schedule p).length = V5Exact.recordCap n D := by
  refine ⟨rfl, ?_⟩
  rw [← V5Exact.record_length p]
  simp [V5Exact.record, schedule]

instance {t : Tape n D} {a : ℕ} {service : Block} : (fragment t a service).FixedAccess := by
  unfold fragment
  infer_instance

/-- ABI-shaped `Sparse` input without importing or executing the sign service. -/
theorem Prepared.sign_input {t : Tape n D} {a : ℕ} {p : V5Exact.Paths n D} {side : Bool}
    {xs : Names D} {m : Mem} (pr : Prepared t a p side xs m) (r : Fin D → ℚ) (s : ℕ)
    (stored : ∀ e, m.data (t.encode e) = r e) (high : ∀ e, s+5 < t.encode e) :
    m.index (ports a side).len = (xs.map r).length ∧ a+8 < m.index (ports a side).base ∧
      ∀ j (hj : j < (xs.map r).length),
        s+5 < m.index (m.index (ports a side).base+j) ∧
          m.data (m.index (m.index (ports a side).base+j)) = (xs.map r)[j] := by
  refine ⟨by simpa using pr.names.1,pr.high,?_⟩
  intro j hj
  have hj' : j < xs.length := by simpa using hj
  exact ⟨by rw [pr.names.2 j hj']; exact high xs[j],
    by simpa only [List.getElem_map] using pr.factor_read r stored j hj'⟩

/-- Separate the one service charge per ordered pair from the actual loop/setup overhead. -/
theorem cost_eq (n D B : ℕ) :
    cost n D B = V5Exact.recordCap n D * B +
      (D + n * D + n + 1) * (5 * D + 10 * n * D + 13 * n + 6) := by
  unfold cost rosterCost V5Exact.recordCap
  ring

private theorem union_disjoint {U V W : Set ℕ} (hu : Disjoint U W) (hv : Disjoint V W) :
    Disjoint (U ∪ V) W := Set.disjoint_left.mpr fun _ h hw =>
  h.elim (fun h' => Set.disjoint_left.mp hu h' hw) (fun h' => Set.disjoint_left.mp hv h' hw)

private theorem map_pair {α β : Type} (l : List β) (x : α) :
    l.flatMap (fun y => [(x,y)]) = l.map (fun y => (x,y)) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [ih]

private theorem fragmentWith_correct (bases : Starts) (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (service : Block) (P : ℚ → Prop) (B : ℕ) (S : Set ℕ)
    (H : List (Event D) → Mem → Prop) (m : Mem) (hm : m.AllData P)
    (lay : Layout t a p) (res : Resident t a p m) (hp : ∀ i, (p i).length ≤ n) (hinit : H [] m)
    (hstable : Stable t a H) (hservice : PairService t a p service P B S H)
    (hbase : bases.At t m) (hprotect : ∀ s u, IdxFrame (t.writes a false ∪ t.writes a true ∪ serviceSlots a) s u →
      bases.At t s → bases.At t u) :
    ∃ u k, k ≤ cost n D B ∧
      (Fragment.ofBlock (rosterWith bases a false (rosterWith bases a true service))).Run P m k u ∧
      H (schedule p) u ∧ Resident t a p u ∧
      IdxFrame (t.writes a false ∪ t.writes a true ∪ serviceSlots a) m u ∧ ScalarFrame S m u := by
  let W := t.writes a true ∪ serviceSlots a
  let X := fun xs : Names D => (V5Exact.forms p).map (fun ys => (xs,ys))
  let I : List (Event D) → Mem → Prop := fun pre z => H pre z ∧ bases.At t z
  have wLeft : Disjoint W (t.writes a false) := union_disjoint lay.separated.symm lay.serviceLeft
  have wStatic : Disjoint W (t.static a p) := union_disjoint (lay.readOnly true) lay.serviceRead
  have stableI (pre : List (Event D)) (s u : Mem) (fr : IdxFrame (t.writes a false ∪ t.writes a true) s u)
      (ha : u.data = s.data) (h : I pre s) : I pre u :=
    ⟨hstable pre s u fr ha h.1, hprotect s u (fr.mono (fun _ e => Or.inl e)) h.2⟩
  have visitLeft : Visit t a p false (rosterWith bases a true service) P (rosterCost n D B) W S I X := by
    intro pre xs start safe resident lx lxlen log
    let HX : List (Event D) → Mem → Prop := fun hist z => I hist z ∧ Prepared t a p false xs z
    have stable : ∀ hist u v, IdxFrame (t.writes a true) u v → v.data = u.data → HX hist u → HX hist v := by
      intro hist u v fr da h
      exact ⟨stableI hist u v (fr.mono (fun _ e => Or.inr e)) da h.1,
        h.2.frame fr (lay.readOnly true) lay.separated.symm⟩
    have visitRight : Visit t a p true service P B (serviceSlots a) S HX (fun ys => [(xs,ys)]) := by
      intro hist ys u us ur ry rylen h
      obtain ⟨v,k,hk,e,h',fr,da⟩ := hservice hist xs ys u us ur h.2 ry lxlen rylen h.1.1
      exact ⟨v,k,hk,e,⟨⟨h', hprotect u v (fr.mono (fun _ e => Or.inr e)) h.1.2⟩,
        h.2.frame fr lay.serviceRead lay.serviceLeft⟩,fr,da⟩
    obtain ⟨v,k,hk,e,post,fr,da⟩ :=
      roster_walk bases t a p true service P B (serviceSlots a) S HX (fun ys => [(xs,ys)])
        lay hp lay.serviceRight lay.serviceRead stable (fun _ _ h => h.1.2) visitRight
        pre start safe ⟨⟨log,lx⟩,resident⟩
    exact ⟨v,k,hk,e,by simpa only [map_pair,X] using post.1.1,fr,da⟩
  have run := roster_walk bases t a p false (rosterWith bases a true service) P (rosterCost n D B) W S I X lay hp
    wLeft wStatic (fun hist u v fr da => stableI hist u v (fr.mono (fun _ e => Or.inl e)) da)
    (fun _ _ h => h.2) visitLeft
  obtain ⟨u,k,hk,e,h,fr,da⟩ := run [] m hm ⟨⟨hinit,hbase⟩,res⟩
  refine ⟨u,k,hk,Fragment.Run.ofBlock e,?_,h.2,?_,da⟩
  · simpa [schedule,X,SProd.sprod,List.product] using h.1.1
  · simpa only [W,Set.union_assoc] using fr

/-- Runs the service once per ordered pair, preserving the input tape and the declared frame. -/
theorem fragment_correct (t : Tape n D) (a : ℕ) (p : V5Exact.Paths n D)
    (service : Block) (P : ℚ → Prop) (B : ℕ) (S : Set ℕ)
    (H : List (Event D) → Mem → Prop) (m : Mem) (hm : m.AllData P)
    (lay : Layout t a p) (res : Resident t a p m) (hp : ∀ i, (p i).length ≤ n) (hinit : H [] m)
    (hstable : Stable t a H)
    (hservice : PairService t a p service P B S H) :
    ∃ u k, k ≤ cost n D B ∧ (fragment t a service).Run P m k u ∧ H (schedule p) u ∧
      Resident t a p u ∧ IdxFrame (t.writes a false ∪ t.writes a true ∪ serviceSlots a) m u ∧
      ScalarFrame S m u :=
  fragmentWith_correct (fixedStarts t) t a p service P B S H m hm lay res hp hinit hstable hservice
    ⟨rfl, fun _ => rfl⟩ (fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩)

/-- Runtime base registers select the same paths and the same ordered-pair schedule. -/
theorem runtimeFragment_correct (bases : RuntimePorts) (t : Tape n D)
    (a : ℕ) (p : V5Exact.Paths n D) (service : Block) (P : ℚ → Prop) (B : ℕ) (S : Set ℕ)
    (H : List (Event D) → Mem → Prop) (m : Mem) (hm : m.AllData P)
    (lay : Layout t a p) (res : Resident t a p m) (hp : ∀ i, (p i).length ≤ n) (hinit : H [] m)
    (hstable : Stable t a H) (hservice : PairService t a p service P B S H)
    (hbase : bases.At t m) (hprotect : bases.Protected (t.writes a false ∪ t.writes a true ∪ serviceSlots a)) :
    ∃ u k, k ≤ cost n D B ∧ (runtimeFragment bases a service).Run P m k u ∧ H (schedule p) u ∧
      Resident t a p u ∧ IdxFrame (t.writes a false ∪ t.writes a true ∪ serviceSlots a) m u ∧
      ScalarFrame S m u :=
  fragmentWith_correct (runtimeStarts bases) t a p service P B S H m hm lay res hp hinit hstable hservice
    hbase (fun _ _ fr h => ⟨(fr _ hprotect.1).trans h.1,
      fun side => (fr _ (hprotect.2 side)).trans (h.2 side)⟩)

end EF1FPO.V5ReplayRosterRAM
