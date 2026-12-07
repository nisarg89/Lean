import ArithmeticPrograms.WordPrograms.UniformNatTable
import Std.Sat.AIG.Basic

/-!
# Finite-word presentation of the actual Std AIG cache

A row has four scalar fields: declaration kind, first argument, second
argument, and a cache-membership flag. Flag one at row i means exactly that
the upstream cache maps that declaration to i. This also represents incomplete
caches and duplicate declarations: it does not assume a cache invariant that
Std does not provide.

The executable lookup scans this finite table. Insertion clears any previous
flag for the same key and marks the appended declaration. This mirrors the
actual HashMap.insert semantics while using only previously certified finite
word operations. All functions specify outputs on malformed words as well.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Complexity.Tactic.PolyTime Std.Sat
open UniformNatTable

variable {K : ℕ}

def kind : AIG.Decl (Fin K) → ℕ
  | .false => 0
  | .atom _ => 1
  | .gate _ _ => 2

def first : AIG.Decl (Fin K) → ℕ
  | .false => 0
  | .atom j => j.val
  | .gate a _ => a.val

def second : AIG.Decl (Fin K) → ℕ
  | .false | .atom _ => 0
  | .gate _ b => b.val

def cacheFlag (aig : AIG (Fin K)) (i : Fin aig.decls.size) : ℕ :=
  if aig.cache.val[aig.decls[i.val]]? = some i.val then 1 else 0

/-- Total scalar view of the actual declaration/cache arrays. -/
def scalar (aig : AIG (Fin K)) (j : ℕ) : ℕ :=
  if j = 0 then aig.decls.size
  else if hi : (j - 1) / 4 < aig.decls.size then
    let i : Fin aig.decls.size := ⟨(j - 1) / 4, hi⟩
    if (j - 1) % 4 = 0 then kind aig.decls[i.val]
    else if (j - 1) % 4 = 1 then first aig.decls[i.val]
    else if (j - 1) % 4 = 2 then second aig.decls[i.val]
    else cacheFlag aig i
  else 0

def fields (aig : AIG (Fin K)) : List ℕ :=
  List.ofFn (fun j : Fin (1 + 4 * aig.decls.size) => scalar aig j.val)

def encode (W : ℕ) (aig : AIG (Fin K)) : List Bool := UniformNatTable.encode W (fields aig)

def Fits (W : ℕ) (aig : AIG (Fin K)) : Prop := ∀ v ∈ fields aig, v ≤ W

/-- A request pairs a graph table with the three-field declaration key. -/
def request (W : ℕ) (aig : AIG (Fin K)) (d : AIG.Decl (Fin K)) : List Bool :=
  Complexity.pair (encode W aig) (UniformNatTable.encode W [kind d, first d, second d])

def graph (z : List Bool) : List Bool := pairFst z

def args (z : List Bool) : List Bool := pairSnd z

def nodeCount (z : List Bool) : ℕ := slot (graph z) 0

def queryKind (z : List Bool) : ℕ := slot (args z) 0

def queryFirst (z : List Bool) : ℕ := slot (args z) 1

def querySecond (z : List Bool) : ℕ := slot (args z) 2

def rowKind (z : List Bool) (i : ℕ) : ℕ := slot (graph z) (1 + 4 * i)
def rowFirst (z : List Bool) (i : ℕ) : ℕ := slot (graph z) (2 + 4 * i)
def rowSecond (z : List Bool) (i : ℕ) : ℕ := slot (graph z) (3 + 4 * i)
def rowFlag (z : List Bool) (i : ℕ) : ℕ := slot (graph z) (4 + 4 * i)

def Matches (z : List Bool) (i : ℕ) : Prop :=
  rowKind z i = queryKind z ∧ rowFirst z i = queryFirst z ∧ rowSecond z i = querySecond z

instance matchesDecidable (z : List Bool) (i : ℕ) : Decidable (Matches z i) := by
  unfold Matches
  infer_instance

def hitIndex (z : List Bool) : ℕ :=
  (List.range (nodeCount z)).findIdx fun i => decide (Matches z i ∧ rowFlag z i = 1)

/-- Zero encodes a cache miss; a hit at i is encoded as i+1. -/
def lookup (z : List Bool) : ℕ :=
  if hitIndex z < nodeCount z then hitIndex z + 1 else 0

/-- Rule for one scalar field of the graph after actual cache insertion. -/
def insertionField (u : List Bool) : ℕ :=
  let z := pairFst u
  let f := (pairSnd u).length
  let i := (f - 1) / 4
  let c := (f - 1) % 4
  if f = 0 then nodeCount z + 1
  else if i = nodeCount z then
    if c = 0 then queryKind z else if c = 1 then queryFirst z
    else if c = 2 then querySecond z else 1
  else if c = 3 ∧ Matches z i then 0 else slot (graph z) f

def insert (z : List Bool) : List Bool :=
  produce (fun z => width (graph z)) (fun z => 1 + 4 * (nodeCount z + 1)) insertionField z

/-- Cache lookup/append before the gate-specific simplification cases. -/
def cachedNode (z : List Bool) : List Bool :=
  if lookup z = 0 then
    pair (List.replicate (2 * nodeCount z) true) (insert z)
  else pair (List.replicate (2 * (lookup z - 1)) true) (graph z)

/-- Return an existing raw fanin without modifying the graph table. -/
def returnWire (z : List Bool) (r : ℕ) : List Bool :=
  pair (List.replicate r true) (graph z)

end FairDivision.Optimization.UniformAIG
