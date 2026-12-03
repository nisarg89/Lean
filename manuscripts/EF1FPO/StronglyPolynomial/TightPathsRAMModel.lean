import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.Loops
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Closed native roster scan and two-sided path emission. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) (m : Mem) := ∀ j, ratBits (m.data j) ≤ W
abbrev Eval (W : ℕ) := Block.Eval (Safe W)

structure Ports where
  scratch : ℕ
  scalar : ℕ
  forest : ℕ
  edges : ℕ
  edgeCount : ℕ
  left : ℕ
  right : ℕ

/-- The transparent `V5TrialOutputRAM.TightInput` ABI. -/
def Values {n : ℕ} (m : Mem) (y : Fin n → ℤ) : Prop :=
  m.index 76 = n ∧ ∀ i : Fin n, m.data (m.index 74 + i.val) = (y i : ℚ)

def width (B : ℕ) : ℕ := 3 + 2 * (B + 1)

def row (R : Ports) (m : Mem) (i : ℕ) : ℕ := m.index R.forest + 3 * i

def directory (R : Ports) (m : Mem) (side : Bool) : ℕ := m.index (if side then R.right else R.left)
def header (R : Ports) (m : Mem) (side : Bool) (i : ℕ) : ℕ := m.index (directory R m side + i)
def head (R : Ports) (m : Mem) (side : Bool) (i : ℕ) : ℕ := m.index (header R m side i)

/-- `none` points to the initial terminal row; coordinate zero is row one. -/
def vertex {n : ℕ} (R : Ports) (m : Mem) : Option (Fin n) → ℕ
  | none => row R m 0
  | some i => row R m (i.val + 1)

def valueAddr {n : ℕ} (R : Ports) (m : Mem) : Option (Fin n) → ℕ
  | none => R.scalar
  | some i => m.index 74 + i.val

structure WireEdge (n D : ℕ) where
  source : Fin n
  target : Option (Fin n)
  name : Fin D

/-- Six prewired address words per edge, in tie order within each source.
Cost addresses are signed **scaled** costs; emitted names are the separate,
unscaled positive factor addresses. -/
def wire {n D : ℕ} (R : Ports) (m : Mem) (costAddr encode : Fin D → ℕ)
    (e : WireEdge n D) : List ℕ :=
  [vertex R m (some e.source), vertex R m e.target, valueAddr R m (some e.source),
   valueAddr R m e.target, costAddr e.name, encode e.name]

def RosterInput {n D : ℕ} (R : Ports) (m : Mem) (xs : List (WireEdge n D))
    (costAddr encode : Fin D → ℕ) (c : Fin D → ℤ) : Prop :=
  m.index R.edgeCount = xs.length ∧ (∀ e, m.data (costAddr e) = (c e : ℚ)) ∧
  let ws := xs.flatMap (wire R m costAddr encode)
  ∀ j (hj : j < ws.length), m.index (m.index R.edges + j) = ws[j]

/-- Forest triples: discovery epoch, parent row address, factor scalar address. -/
def commit (a : ℕ) : Block := .straight
  [.addrStore (a+9) (a+5), .incr (a+15) (a+9), .addrStore (a+15) (a+10),
   .incr (a+15) (a+15), .addrStore (a+15) (a+14)]

def arithmetic (s a : ℕ) : Block := .straight
  [.load (s+1) (a+11), .load (s+2) (a+12), .load (s+3) (a+13), .add (s+2) (s+2) (s+3)]

def compareCommit (s a : ℕ) : Block := .branch (.scalarLT (s+1) (s+2)) .skip
  (.branch (.scalarLT (s+2) (s+1)) .skip (commit a))

def probe (s a : ℕ) : Block := .seq (.op (.addrLoad (a+15) (a+9)))
  (.branch (.addrLT a (a+15)) .skip (.seq (.op (.addrLoad (a+16) (a+10)))
    (.branch (.addrLT a (a+16))
      (.branch (.addrLT (a+16) (a+5)) (.seq (arithmetic s a) (compareCommit s a)) .skip) .skip)))

def word (a d : ℕ) : List Instr := [.addrLoad d (a+7), .incr (a+7) (a+7)]
def edge (s a : ℕ) : Block := .seq (Block.straight
  (word a (a+9) ++ word a (a+10) ++ word a (a+11) ++ word a (a+12) ++
    word a (a+13) ++ word a (a+14))) (probe s a)

def nextRow (i : ℕ) : List Instr := [.incr i i, .incr i i, .incr i i]

def setup (R : Ports) : Block :=
  let a := R.scratch
  .seq (.straight [.const R.scalar 0, .addrConst a 0, .addrConst (a+1) 1,
    .addrCopy (a+2) R.forest, .addrStore (a+2) (a+1), .addrCopy (a+3) (a+2),
    .addrConst (a+5) 2])
  (.forRange (a+4) 76 (.straight (nextRow (a+3) ++ [.addrStore (a+3) a])))

def pass (R : Ports) : Block :=
  let a := R.scratch
  .seq (.op (.addrCopy (a+7) R.edges))
    (.seq (.forRange (a+8) R.edgeCount (edge R.scalar a)) (.op (.incr (a+5) (a+5))))

def discover (R : Ports) : Block := .seq (setup R) (.forRange (R.scratch+6) 76 (pass R))

def emitName (a : ℕ) : Block := .straight
  [.incr (a+15) (a+17), .addrLoad (a+17) (a+15), .incr (a+15) (a+15),
   .addrLoad (a+14) (a+15), .addrStore (a+20) (a+14), .addrStore (a+21) (a+14),
   .incr (a+20) (a+20), .incr (a+21) (a+21), .incr (a+24) (a+24)]

def emitStep (a : ℕ) : Block := .seq (.op (.addrLoad (a+16) (a+17)))
  (.branch (.addrLT (a+1) (a+16)) (emitName a) .skip)

def emitRow (a : ℕ) : Block := .seq (.straight
  [.addrCopy (a+17) (a+3), .addrLoad (a+22) (a+18), .addrLoad (a+20) (a+22),
   .incr (a+22) (a+22), .incr (a+20) (a+20), .addrLoad (a+23) (a+19),
   .addrLoad (a+21) (a+23), .incr (a+23) (a+23), .incr (a+21) (a+21),
   .addrConst (a+24) 0])
  (.seq (.forRange (a+25) 76 (emitStep a)) (.straight
    ([.addrStore (a+22) (a+24), .addrStore (a+23) (a+24),
      .incr (a+18) (a+18), .incr (a+19) (a+19)] ++ nextRow (a+3))))

def emit (R : Ports) : Block :=
  let a := R.scratch
  .seq (.straight ([.addrCopy (a+18) R.left, .addrCopy (a+19) R.right,
    .addrCopy (a+3) (a+2)] ++ nextRow (a+3))) (.forRange (a+26) 76 (emitRow a))

def block (R : Ports) : Block := .seq (discover R) (emit R)
def fragment (R : Ports) : Fragment := .ofBlock (block R)

/-- Instruction envelope: initialization + n roster scans + n bounded walks. -/
def clock (n E : ℕ) : ℕ := 19 + n * (7 + (E * 33 + 7) + (15 * n + 22))

/-- Execute the actual emitted native instructions. Success means the program
reached its end, not merely that the clock expired. -/
def runProgram (p : Program) : ℕ → State ℚ → Option (State ℚ × ℕ)
  | 0, s => if s.pc = p.length then some (s, 0) else none
  | k+1, s => if s.pc = p.length then some (s, 0) else do
      let t ← RAM.step p s
      let (u, l) ← runProgram p k t
      pure (u, l+1)

def run (R : Ports) (m : Mem) : Option (Mem × ℕ) := do
  let (s,k) ← runProgram ((block R).compile 0) (clock (m.index 76) (m.index R.edgeCount)) (m.atPC 0)
  pure (s.memory,k)

/-- Setup descriptors are prewired; only length and name words are outputs. -/
def NamesAt {n D : ℕ} (R : Ports) (before after : Mem) (encode : Fin D → ℕ)
    (paths : Fin n → List (Fin D)) : Prop :=
  (∀ i, (paths i).length ≤ n) ∧ ∀ b (i : Fin n),
    directory R after b = directory R before b ∧
    header R after b i.val = header R before b i.val ∧
    head R after b i.val = head R before b i.val ∧
    after.index (header R before b i.val + 1) = (paths i).length ∧
    ∀ (j : ℕ) (hj : j < (paths i).length),
      after.index (head R before b i.val + 1 + j) = encode (paths i)[j]

def IndexWrite (R : Ports) (m : Mem) (i : ℕ) : Prop :=
  (R.scratch ≤ i ∧ i ≤ R.scratch + 26) ∨
  (row R m 0 ≤ i ∧ i < row R m (m.index 76 + 1)) ∨
  ∃ (b : Bool) (j : Fin (m.index 76)), i = header R m b j.val + 1 ∨
    head R m b j.val < i ∧ i ≤ head R m b j.val + m.index 76

def ScalarWrite (R : Ports) (i : ℕ) : Prop := R.scalar ≤ i ∧ i ≤ R.scalar + 3

def Framed (R : Ports) (m t : Mem) : Prop :=
  (∀ j, ¬ IndexWrite R m j → t.index j = m.index j) ∧
  (∀ j, ¬ ScalarWrite R j → t.data j = m.data j)

end EF1FPO.V5TightPathsRAM
