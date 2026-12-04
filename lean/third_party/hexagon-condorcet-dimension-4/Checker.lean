import CertifiedRows
import Lean.Data.Json.Parser

namespace PairBound

def numerator : Nat := 351449648252133
def denominator : Nat := 512000000000000
def mass : Nat := 1000000000000
def width : Nat := 80 * 64 * mass
def den : Nat := (width+1)*denominator
def num : Nat := (width+1)*numerator - 1
def raw : String := include_str "pair-menus.json"

abbrev Word := Array Nat
inductive OptionWord where
  | fixed (v : Word)
  | band (initial marked count : Nat)
deriving Inhabited, Repr
structure Row where
  id : Nat
  mode : String
  weight : Nat
  menus : Array (Array OptionWord)
deriving Inhabited
structure Joined where
  weight : Nat
  u : Nat
  menus : Array (Array (Word × Word))
deriving Inhabited
structure Data where
  rows : List Row := []
  joined : List Joined := []
deriving Inhabited

/-- The appendix uses ASCII order. Refuse characters outside its stated alphabet. -/
def readGrades (s : String) : Except String Word := do
  let w := s.toList.map Char.toNat
  unless w.all (fun c => (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 74)) do
    throw "expected a grade in 0-9 or A-J"
  return w.toArray

def readWord (j : Lean.Json) : Except String Word := do
  let w ← readGrades (← j.getStr?)
  unless w.size == 64 do throw "a grade word must have 64 positions"
  return w

def readGrade (j : Lean.Json) : Except String Nat := do
  let w ← readGrades (← j.getStr?)
  match w.toList with
  | [g] => return g
  | _ => throw "expected a single grade"

def readOption (mode : String) (j : Lean.Json) : Except String OptionWord := do
  if mode == "fixed" then return .fixed (← readWord j)
  let #[g,h,n] ← j.getArr? | throw "expected a grade band"
  let n ← n.getNat?
  unless n ≤ 64 do throw "too many marked positions"
  return .band (← readGrade g) (← readGrade h) n

def readJoined (j : Lean.Json) : Except String (Word × Word) := do
  let #[l,r] ← j.getArr? | throw "expected both halves of a joined option"
  return (← readWord l, ← readWord r)

def readMenus {α} (parseOption : Lean.Json → Except String α) (j : Lean.Json) :
    Except String (Array (Array α)) := do
  let menus ← j.getArr?
  unless menus.size == 21 do throw "expected 21 candidate types"
  menus.mapM fun m => do
    let opts ← m.getArr?
    unless !opts.isEmpty do throw "empty menu"
    opts.mapM parseOption

/-- Decode exactly the positive-weight rows printed in the current appendix. -/
def decode (s : String) : Except String Data := do
  let rows ← (← Lean.Json.parse s).getArr?
  let mut d : Data := {}
  for (row,id) in rows.zipIdx do
    let #[mode,w,u,m] ← row.getArr? | throw "expected a grade row"
    let mode ← mode.getStr?
    let w ← w.getNat?
    let u ← u.getNat?
    unless w > 0 && u ≤ 80 do throw "invalid row weight or split"
    if mode == "joined" then
      let menus ← readMenus readJoined m
      d := { d with joined := ⟨w,u,menus⟩ :: d.joined }
    else
      unless (["free","prefix","fixed"].contains mode) && u == 80 do
        throw "invalid ordinary row"
      let menus ← readMenus (readOption mode) m
      d := { d with rows := ⟨id,mode,w,menus⟩ :: d.rows }
  return d

def parse (s : String) : Data := (decode s).toOption.getD {}

def asWord : OptionWord → Word
  | .fixed w => w
  | .band g h n => Array.replicate n h ++ Array.replicate (64-n) g

def credit (h a b : Nat) : Nat :=
  if h > min a b then 0 else if h == a && h == b then num else den

def fixedScore (h a b : Word) : Nat := Id.run do
  let mut sum := 0
  for i in [:64] do sum := sum + credit h[i]! a[i]! b[i]!
  return sum

-- Among marked positions it is optimal to take the largest gains first.
def freeScore (g h p a0 a1 b0 b1 : Nat) (sizes : List Nat) : Nat := Id.run do
  let cells := [(a0,b0),(a0,b1),(a1,b0),(a1,b1)]
  let gains := (cells.zip sizes).map fun ((a,b),s) =>
    ((credit h a b : Int) - (credit g a b : Int), s, s*credit g a b)
  let mut value : Int := gains.foldl (fun s e => s + e.2.2) 0
  let mut remaining := p
  for (gain,s,_) in gains.mergeSort (fun e f => e.1 ≥ f.1) do
    let used := min remaining s
    value := value + gain * used
    remaining := remaining - used
  return value.toNat

def bands (o : OptionWord) : Nat × Nat × Nat := match o with
  | .band a b p => (a,b,p)
  | .fixed _ => panic! "free shape expected"

def rowVectors (row : Row) (i j : Nat) (targets : List Nat) : List (List Nat) := Id.run do
  let mut out := []
  for a in row.menus[i]! do
    for b in row.menus[j]! do
      if row.mode == "free" then
        let (a0,a1,p) := bands a
        let (b0,b1,q) := bands b
        for m in [(p+q-64):(min p q+1)] do
          let sizes := [64+m-p-q,q-m,p-m,m]
          let v := targets.map fun t =>
            row.menus[t]!.foldl (fun z ho =>
              let (g,h,r) := bands ho
              max z (freeScore g h r a0 a1 b0 b1 sizes)) 0
          out := v :: out
      else
        let aw := asWord a
        let bw := asWord b
        let v := targets.map fun t =>
          row.menus[t]!.foldl (fun z h => max z (fixedScore (asWord h) aw bw)) 0
        out := v :: out
  return out.eraseDups

def joinedVectors (row : Joined) (i j h g : Nat) : List (Nat × Nat) := Id.run do
  let mut out := []
  for a in row.menus[i]! do
    for b in row.menus[j]! do
      let f := fun t => row.menus[t]!.foldl (fun z p => max z
        (row.u * fixedScore p.1 a.1 b.1 + (80-row.u)*fixedScore p.2 a.2 b.2)) 0
      out := (f h, f g) :: out
  return out.eraseDups

def inspect : Nat → List Nat
  | 5 => [8]
  | 16 => [1,4,5]
  | 10 => [0,2,3,6,1000,1001,1002]
  | _ => []

-- BEGIN GENERATED ORDINAL DATA
private def word (s : String) : Word := (s.toList.map Char.toNat).toArray

private def physicalRow0 : Row := ⟨0, "free", 624381043, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 54 6, .band 48 51 56],
  #[.band 52 52 1, .band 54 48 6, .band 53 48 5],
  #[.band 48 48 60, .band 48 48 59],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 50 50 32, .band 48 48 32]
]⟩

private def physicalRow1 : Row := ⟨1, "free", 44297913160, #[
  #[.band 51 51 32],
  #[.band 53 53 32],
  #[.band 52 66 56, .band 53 53 32],
  #[.band 56 50 2, .band 53 53 32],
  #[.band 56 50 2, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 51 65 56, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32, .band 57 57 32],
  #[.band 54 49 2, .band 57 57 32, .band 53 53 32],
  #[.band 54 49 3, .band 65 53 56, .band 55 49 10],
  #[.band 49 66 56],
  #[.band 49 48 8, .band 49 49 32],
  #[.band 51 51 32, .band 49 49 32],
  #[.band 49 49 32, .band 65 65 32]
]⟩

private def physicalRow2 : Row := ⟨2, "free", 630106677, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 55 6, .band 49 52 56],
  #[.band 53 53 1, .band 55 49 6, .band 54 49 5],
  #[.band 48 49 58, .band 48 49 59, .band 49 49 60],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 51 51 32, .band 49 49 32]
]⟩

private def physicalRow3 : Row := ⟨3, "free", 2758580428, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 49 53 61],
  #[.band 54 49 11, .band 53 51 56, .band 49 52 55],
  #[.band 49 55 56],
  #[.band 49 48 8, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow4 : Row := ⟨4, "free", 11652436044, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 52 16, .band 51 55 15],
  #[.band 48 53 57, .band 52 51 32, .band 53 49 6],
  #[.band 51 55 60, .band 54 52 32],
  #[.band 56 56 32],
  #[.band 48 48 32]
]⟩

private def physicalRow5 : Row := ⟨5, "free", 26551638309, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 2, .band 52 52 32],
  #[.band 51 51 2, .band 52 52 32],
  #[.band 55 51 56, .band 49 53 56],
  #[.band 54 49 7, .band 49 56 56],
  #[.band 48 49 56, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32, .band 55 55 32]
]⟩

private def physicalRow6 : Row := ⟨6, "free", 408539391, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 53 20, .band 52 48 7],
  #[.band 55 48 20, .band 54 48 19],
  #[.band 48 48 32, .band 51 51 32],
  #[.band 48 48 32, .band 51 52 1],
  #[.band 51 52 4, .band 48 48 32],
  #[.band 49 49 32, .band 48 48 32],
  #[.band 49 49 32, .band 48 48 32],
  #[.band 48 48 32, .band 54 54 32],
  #[.band 48 48 32, .band 49 49 32],
  #[.band 48 48 32, .band 49 49 32],
  #[.band 48 48 32, .band 49 48 32],
  #[.band 48 48 32, .band 49 48 32]
]⟩

private def physicalRow7 : Row := ⟨7, "free", 162575859, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 49 4],
  #[.band 53 49 13, .band 51 54 8, .band 52 49 8],
  #[.band 54 49 8],
  #[.band 48 49 56],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow8 : Row := ⟨8, "fixed", 164149644, #[
  #[.fixed (word "1111111111111111111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222332222223322222233222222332222223322222233222222332222223322"), .fixed (word "6622222266222222662222226622222266222222662222226622222266222222"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "0066556600665566006655660066556600665566006655660066556600665566"), .fixed (word "5555005555550055555500555555005555550055555500555555005555550055")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")]
]⟩

private def physicalRow9 : Row := ⟨9, "prefix", 79778184, #[
  #[.band 50 50 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 53 53 32],
  #[.band 52 57 49, .band 54 54 32, .band 52 65 44],
  #[.band 66 52 20, .band 54 54 32],
  #[.band 54 54 32, .band 49 67 44],
  #[.band 66 54 20, .band 54 54 32],
  #[.band 54 56 63, .band 54 54 32],
  #[.band 48 56 63, .band 54 54 32, .band 54 56 63],
  #[.band 51 56 63, .band 54 54 32, .band 54 56 63],
  #[.band 48 55 63, .band 54 54 32, .band 54 55 63],
  #[.band 48 55 63, .band 54 54 32],
  #[.band 54 54 32, .band 48 55 63],
  #[.band 56 56 32]
]⟩

private def physicalRow10 : Row := ⟨10, "free", 46657786, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 51 48 6, .band 50 51 24],
  #[.band 52 48 24],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow11 : Row := ⟨11, "free", 249944402, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 52 51 56, .band 53 49 12],
  #[.band 49 54 56],
  #[.band 49 48 8, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow12 : Row := ⟨12, "free", 17884112700, #[
  #[.band 51 51 32],
  #[.band 53 53 32],
  #[.band 52 65 56, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32, .band 56 56 32],
  #[.band 53 53 32, .band 56 56 32],
  #[.band 53 53 32, .band 56 56 32],
  #[.band 54 49 9, .band 57 53 56],
  #[.band 49 65 56],
  #[.band 49 48 8, .band 49 49 32],
  #[.band 51 51 32, .band 49 49 32],
  #[.band 51 51 32, .band 49 49 32],
  #[.band 49 49 32, .band 57 57 32],
  #[.band 49 49 32, .band 57 57 32]
]⟩

private def physicalRow13 : Row := ⟨13, "free", 1714913496, #[
  #[.band 52 52 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 48 56 56, .band 55 54 60],
  #[.band 57 66 32, .band 49 65 60],
  #[.band 48 50 60],
  #[.band 52 52 32, .band 50 50 32],
  #[.band 53 53 32, .band 50 50 32],
  #[.band 53 53 32, .band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32, .band 48 51 56]
]⟩

private def physicalRow14 : Row := ⟨14, "free", 5676151756, #[
  #[.band 52 52 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 57 54 52, .band 50 57 56],
  #[.band 50 65 52],
  #[.band 50 49 12],
  #[.band 50 50 32],
  #[.band 50 50 32]
]⟩

private def physicalRow15 : Row := ⟨15, "prefix", 6186894, #[
  #[.band 50 50 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 52 53 8],
  #[.band 52 52 32, .band 52 53 12],
  #[.band 52 55 44, .band 53 53 32, .band 52 54 52],
  #[.band 57 52 20, .band 53 53 32],
  #[.band 53 53 32, .band 51 66 44],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 56 44, .band 53 53 32, .band 53 56 63],
  #[.band 53 66 44, .band 53 53 32, .band 53 56 63],
  #[.band 53 53 32],
  #[.band 53 56 44, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 52 56 44, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 52 56 44, .band 53 53 32],
  #[.band 52 56 44, .band 53 53 32],
  #[.band 52 56 44, .band 53 53 32],
  #[.band 65 57 32]
]⟩

private def physicalRow16 : Row := ⟨16, "free", 36609535973, #[
  #[.band 50 50 32],
  #[.band 54 51 1, .band 52 52 32],
  #[.band 55 51 4, .band 52 52 32],
  #[.band 57 51 8, .band 52 52 32],
  #[.band 51 65 52, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 54 11],
  #[.band 52 54 15],
  #[.band 52 54 15],
  #[.band 65 65 32]
]⟩

private def physicalRow17 : Row := ⟨17, "prefix", 78052138, #[
  #[.band 48 48 32],
  #[.band 54 50 19, .band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32, .band 51 51 32],
  #[.band 50 50 20, .band 52 52 32],
  #[.band 50 57 44, .band 52 52 32],
  #[.band 65 49 20, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 52 55 63],
  #[.band 54 52 20, .band 52 52 32, .band 54 49 19],
  #[.band 54 49 19, .band 52 52 32, .band 54 50 19],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 54 49 19, .band 52 52 32],
  #[.band 56 56 32]
]⟩

private def physicalRow18 : Row := ⟨18, "free", 28849732674, #[
  #[.band 49 49 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 50 57 56, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 53 4],
  #[.band 52 53 5, .band 52 53 4],
  #[.band 54 65 1, .band 55 55 32]
]⟩

private def physicalRow19 : Row := ⟨19, "free", 29178576078, #[
  #[.band 49 49 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 49 57 56, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 53 4],
  #[.band 52 53 5, .band 52 53 4],
  #[.band 54 65 1, .band 55 55 32]
]⟩

private def physicalRow20 : Row := ⟨20, "free", 29393496371, #[
  #[.band 49 49 32],
  #[.band 51 53 61, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 48 56 56, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 53 4],
  #[.band 52 53 4],
  #[.band 55 55 32]
]⟩

private def physicalRow21 : Row := ⟨21, "free", 69626212, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 53 6, .band 49 52 55],
  #[.band 53 49 6],
  #[.band 48 49 60, .band 49 49 60],
  #[.band 49 49 60, .band 49 49 59],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 51 51 32, .band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow22 : Row := ⟨22, "free", 7580029317, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 53 51 52, .band 48 52 56],
  #[.band 48 53 52],
  #[.band 54 48 63, .band 48 48 32],
  #[.band 48 48 63]
]⟩

private def physicalRow23 : Row := ⟨23, "free", 336765856, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 48 52 59, .band 51 50 32],
  #[.band 48 53 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow24 : Row := ⟨24, "free", 822099257, #[
  #[.band 48 48 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 50 16],
  #[.band 49 50 16, .band 51 50 32],
  #[.band 52 52 32, .band 50 54 48],
  #[.band 52 52 32],
  #[.band 49 53 60, .band 52 52 32],
  #[.band 49 53 56, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 49 53 56],
  #[.band 55 55 32]
]⟩

private def physicalRow25 : Row := ⟨25, "free", 4326512956, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 48, .band 51 50 48],
  #[.band 50 50 52, .band 52 48 1],
  #[.band 51 50 43, .band 50 52 60],
  #[.band 51 50 43],
  #[.band 54 54 32]
]⟩

private def physicalRow26 : Row := ⟨26, "free", 720911472, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 52 6, .band 48 51 55],
  #[.band 52 48 6],
  #[.band 48 48 60, .band 48 48 59],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow27 : Row := ⟨27, "free", 252702924, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 52 6, .band 48 51 55],
  #[.band 52 48 6],
  #[.band 48 48 60, .band 48 48 59],
  #[.band 48 48 59],
  #[.band 48 48 59],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow28 : Row := ⟨28, "free", 152171311, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 52 6, .band 48 51 55],
  #[.band 52 48 6],
  #[.band 48 48 60, .band 48 48 59],
  #[.band 48 48 60, .band 48 48 59],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 50 50 32, .band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow29 : Row := ⟨29, "free", 51112323, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 51 1, .band 50 50 32],
  #[.band 50 50 32, .band 50 51 2],
  #[.band 51 50 52, .band 48 51 56],
  #[.band 48 52 52],
  #[.band 48 48 56],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow30 : Row := ⟨30, "free", 59456324803, #[
  #[.band 50 50 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 49 48 60],
  #[.band 49 48 60]
]⟩

private def physicalRow31 : Row := ⟨31, "free", 1908895208, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 53 49 9, .band 52 51 56],
  #[.band 49 54 56],
  #[.band 49 48 8],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow32 : Row := ⟨32, "free", 513402351, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 53 49 9, .band 52 51 56],
  #[.band 49 54 56],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow33 : Row := ⟨33, "free", 8874674220, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 2, .band 52 52 32],
  #[.band 51 51 2, .band 52 52 32],
  #[.band 53 51 56, .band 49 52 55],
  #[.band 49 54 56],
  #[.band 48 49 56, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32, .band 53 53 32],
  #[.band 49 49 32]
]⟩

private def physicalRow34 : Row := ⟨34, "free", 4369294029, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 2, .band 52 52 32],
  #[.band 54 51 56, .band 49 53 55],
  #[.band 49 55 56],
  #[.band 48 49 56, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32, .band 54 54 32],
  #[.band 49 49 32]
]⟩

private def physicalRow35 : Row := ⟨35, "free", 132884400, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 53 6, .band 49 52 55],
  #[.band 53 49 6],
  #[.band 48 49 60, .band 48 49 59],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow36 : Row := ⟨36, "free", 116457284325, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 52 1, .band 51 51 32],
  #[.band 51 51 32, .band 51 53 2],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 53 6, .band 53 48 9],
  #[.band 54 48 6],
  #[.band 49 48 12]
]⟩

private def physicalRow37 : Row := ⟨37, "free", 14256195231, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 53 49 6, .band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 53 48 9, .band 53 51 56],
  #[.band 48 54 56],
  #[.band 48 48 8, .band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow38 : Row := ⟨38, "prefix", 44666445587, #[
  #[.band 50 51 1, .band 50 57 24],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 54 52 32],
  #[.band 52 52 32, .band 54 52 32],
  #[.band 52 52 32, .band 54 52 32],
  #[.band 54 56 32, .band 55 52 16],
  #[.band 48 53 16],
  #[.band 48 65 15, .band 49 49 32]
]⟩

private def physicalRow39 : Row := ⟨39, "free", 16320543523, #[
  #[.band 51 51 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 54 53 8, .band 53 53 32],
  #[.band 57 52 6, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 55 2, .band 53 53 32],
  #[.band 53 53 32, .band 54 51 6],
  #[.band 54 48 6, .band 53 55 24],
  #[.band 56 48 24],
  #[.band 50 48 24]
]⟩

private def physicalRow40 : Row := ⟨40, "free", 1354650536, #[
  #[.band 52 52 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 48 56 56, .band 55 54 60],
  #[.band 49 65 60],
  #[.band 48 50 60, .band 50 50 32],
  #[.band 50 50 32],
  #[.band 53 53 32, .band 50 50 32],
  #[.band 53 53 32, .band 50 50 32],
  #[.band 50 50 32, .band 53 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32, .band 48 51 56],
  #[.band 50 50 32, .band 48 51 56]
]⟩

private def physicalRow41 : Row := ⟨41, "free", 312889502, #[
  #[.band 48 48 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 50 16, .band 49 56 11],
  #[.band 49 50 16, .band 51 50 32],
  #[.band 52 52 32, .band 50 54 48],
  #[.band 52 52 32],
  #[.band 49 53 60, .band 52 52 32],
  #[.band 49 53 56, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 49 53 56],
  #[.band 55 55 32]
]⟩

private def physicalRow42 : Row := ⟨42, "free", 99343501428, #[
  #[.band 49 49 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 51 52 1],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 52 1, .band 51 51 32],
  #[.band 51 52 1],
  #[.band 51 52 4],
  #[.band 51 52 4, .band 52 48 5],
  #[.band 53 53 32]
]⟩

private def physicalRow43 : Row := ⟨43, "free", 29519323368, #[
  #[.band 49 49 32],
  #[.band 50 54 56, .band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 51 52 1],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 52 1],
  #[.band 51 52 4],
  #[.band 51 52 4],
  #[.band 53 53 32]
]⟩

private def physicalRow44 : Row := ⟨44, "free", 136780185, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 51 50 52, .band 48 51 56],
  #[.band 48 52 52],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow45 : Row := ⟨45, "free", 77042812745, #[
  #[.band 50 49 1],
  #[.band 49 49 32, .band 49 53 2],
  #[.band 52 48 3, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 52 48 3, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 1, .band 49 51 1],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow46 : Row := ⟨46, "free", 221485368040, #[
  #[.band 50 49 1, .band 49 51 32],
  #[.band 49 49 32, .band 49 53 2],
  #[.band 52 48 3, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 52 48 3, .band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 1],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow47 : Row := ⟨47, "prefix", 18121222, #[
  #[.band 48 48 32],
  #[.band 54 51 19, .band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 56 51 20, .band 53 53 32],
  #[.band 51 57 44, .band 53 53 32],
  #[.band 65 50 20, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 65 50 20, .band 53 53 32],
  #[.band 65 50 20, .band 53 53 32],
  #[.band 56 51 20, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 54 50 19, .band 53 53 32],
  #[.band 54 50 19, .band 53 53 32],
  #[.band 55 55 32]
]⟩

private def physicalRow48 : Row := ⟨48, "prefix", 45691479, #[
  #[.band 48 48 32],
  #[.band 54 51 19, .band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 56 51 20, .band 53 53 32],
  #[.band 51 57 44, .band 53 53 32],
  #[.band 65 50 20, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 65 50 20, .band 53 53 32],
  #[.band 65 50 20, .band 53 53 32],
  #[.band 56 51 20, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 54 50 19, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 54 50 19, .band 53 53 32],
  #[.band 55 55 32]
]⟩

private def physicalRow49 : Row := ⟨49, "prefix", 14323469, #[
  #[.band 50 50 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 52 53 8],
  #[.band 52 52 32, .band 52 53 12],
  #[.band 52 55 44, .band 53 53 32],
  #[.band 56 52 20, .band 53 53 32],
  #[.band 50 56 55, .band 53 53 32],
  #[.band 51 65 55, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32, .band 48 55 52],
  #[.band 56 52 20, .band 53 53 32],
  #[.band 55 52 8, .band 53 53 32],
  #[.band 52 55 56, .band 53 53 32],
  #[.band 52 55 56, .band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32, .band 52 55 54],
  #[.band 57 56 32]
]⟩

private def physicalRow50 : Row := ⟨50, "prefix", 1630551668, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 60],
  #[.band 54 54 32, .band 57 51 20],
  #[.band 51 65 44, .band 54 54 32],
  #[.band 54 54 32, .band 66 49 20],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 55 48 1, .band 54 54 32],
  #[.band 54 54 32],
  #[.band 55 48 1, .band 54 54 32],
  #[.band 56 56 32]
]⟩

private def physicalRow51 : Row := ⟨51, "prefix", 24820939, #[
  #[.band 48 48 32],
  #[.band 53 50 19, .band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32, .band 51 51 32],
  #[.band 56 50 20, .band 52 52 32],
  #[.band 50 57 44, .band 52 52 32],
  #[.band 65 49 20, .band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 52 54 63],
  #[.band 52 52 32, .band 52 54 63],
  #[.band 52 52 32, .band 52 54 63],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 65 49 20],
  #[.band 52 52 32, .band 53 49 19],
  #[.band 52 52 32],
  #[.band 53 49 19, .band 52 52 32],
  #[.band 53 49 19, .band 52 52 32],
  #[.band 55 55 32]
]⟩

private def physicalRow52 : Row := ⟨52, "prefix", 352611844, #[
  #[.band 48 51 32, .band 51 51 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32, .band 53 53 32],
  #[.band 52 57 44, .band 54 54 32],
  #[.band 65 52 20, .band 54 54 32],
  #[.band 54 54 32, .band 50 66 44],
  #[.band 65 54 20, .band 54 54 32],
  #[.band 54 56 63, .band 54 54 32],
  #[.band 54 54 32],
  #[.band 49 55 48, .band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32, .band 49 55 48],
  #[.band 56 56 32]
]⟩

private def physicalRow53 : Row := ⟨53, "free", 2078794586, #[
  #[.band 51 51 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 53 53 32],
  #[.band 49 55 56, .band 54 53 60],
  #[.band 56 65 32, .band 49 57 60],
  #[.band 48 49 60, .band 49 49 32],
  #[.band 51 51 32, .band 49 49 32],
  #[.band 52 52 32, .band 49 49 32],
  #[.band 52 52 32, .band 49 49 32],
  #[.band 49 49 32, .band 52 49 32],
  #[.band 49 49 32, .band 49 50 56],
  #[.band 49 49 32]
]⟩

private def physicalRow54 : Row := ⟨54, "fixed", 4384089, #[
  #[.fixed (word "2222222222222222222220000000000000000000000000000000000000000000")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "3444444444444444444499999999999999999999999999999999999999999999"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "BBBBBBBBBBBBBBBBBBBBBBBBBBBAAAAAAAABBBBBBBBBBBBBBBBB333333333333"), .fixed (word "BBBBBBBBB9BBBBBBBDBBBBBBBBBAAAAAAAABBBBBBBBBBBBBBBBB333333333333")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "1111111177777777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "7777777777111111117777777777777777777777777777777777777777777777")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "BBBBBBBB88888888888888888888888888888888888888888888000000000000"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "8888888888888888888888888888888888888747777778888888884444444444")],
  #[.fixed (word "99999999999999999999999999999999AAABBAAAAAAAAAAAAAAAAA99AAAAAAAA"), .fixed (word "99999999999999999AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA999999999999999")]
]⟩

private def physicalRow55 : Row := ⟨55, "fixed", 21994712, #[
  #[.fixed (word "2222222222222222222220000000000000000000000000000000000000000000")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "8888888888888888888888888888888888888888888844444444444444444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "3444444444444444444499999999999999999999999999999999999999999999"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "BBBBBBBBBBBBBBBBBBBBBBBBBBBAAAAAAAABBBBBBBBBBBBBBBBB333333333333"), .fixed (word "BBBBBBBBB9BBBBBBBDBBBBBBBBBAAAAAAAABBBBBBBBBBBBBBBBB333333333333")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "1111111177777777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "BBBBBBBB88888888888888888888888888888888888888888888000000000000"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "8888888886666888888888888888888888888888888888888888888844444444")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888898888888888888844444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "8888888888888888888888888888888888888747777778888888884444444444")],
  #[.fixed (word "99999999999999999999999999999999AAABBAAAAAAAAAAAAAAAAA99AAAAAAAA")]
]⟩

private def physicalRow56 : Row := ⟨56, "fixed", 174610311, #[
  #[.fixed (word "0003333333300000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444499999999999999998999999999C999999999999999A9"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44444444444444444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44444444444442266444")],
  #[.fixed (word "000000000AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "11111111111111111111DDDDDDDDDDDDDDDDDBBBBDDDDDDDDDDDDDDDDDDDDDDD")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "111111111BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "3337777777777777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "333777777777777778AA99AAAAAAAAAAA9777777777777777777777777777777")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "3337777777777777777777777777777777777777777776677777777777777777")],
  #[.fixed (word "8888888888888888888888888888899999999999999999999999999BBBBBBAA8")]
]⟩

private def physicalRow57 : Row := ⟨57, "fixed", 145428657, #[
  #[.fixed (word "2222222233222222221123333333333333333222222222200000000000000002")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "4444444444444444444499999999999999999999999999999999999997799999"), .fixed (word "4444444444477444444466999999999999999999999999999999999997799999")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44424444433334444444")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "21100000000000000000CCCCCCCCCCCCCDDEEEEEEEEEEEEEEEEEEEEEEEEEEEEE"), .fixed (word "000000000AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA7AA")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "441111111BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB9999BBBBBBBBBEEEEEE")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "11111111333333342222EEEEEEEEEEEEEEEEDDDDDDBDDDDDDDDDEEEE88888888")],
  #[.fixed (word "3337444444777777777777777776666668888666666666666666999999677777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "DDBBAAAAAACCCCCCCCCCCCBBBBBBBBC9CCAAAACCCCCCCCCCCCCCCCCCCCCCDDDD"), .fixed (word "AAAAAAAAAAAAABBBBBB99888888AAAAAAAAAAAA9999999977AA8888DAAAAAAAA")]
]⟩

private def physicalRow58 : Row := ⟨58, "fixed", 150013577, #[
  #[.fixed (word "2222222233222222221123333333333333333222222222200000000000000002")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "6666666666166666666666666644477777777444446666666666441666444444")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "4444444444444444444499999999999999999999999999999999999997799999"), .fixed (word "6666666666666666444499999999999966666666666666666666666666666666"), .fixed (word "4444444444477444444466999999999999999999999999999999999997799999")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44424444433334444444")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "21100000000000000000CCCCCCCCCCCCCDDEEEEEEEEEEEEEEEEEEEEEEEEEEEEE"), .fixed (word "000000000AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA7AA")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "441111111BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB9999BBBBBBBBBEEEEEE")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "3337444444777777777777777776666668888666666666666666999999677777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "DDBBAAAAAACCCCCCCCCCCCBBBBBBBBC9CCAAAACCCCCCCCCCCCCCCCCCCCCCDDDD"), .fixed (word "AAAAAAAAAAAAABBBBBB99888888AAAAAAAAAAAA9999999977AA8888DAAAAAAAA")]
]⟩

private def physicalRow59 : Row := ⟨59, "fixed", 209632267, #[
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666688888888"), .fixed (word "6666666666666666666888888886666666666666666666666666666666666666")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "3333333333333333333333333333333388888888888888888888888888888888"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "4444144444474444444444444444444433333333333333333333333333333333")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555533333333"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "4444444444444444444444444444444433333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333377777777777777777777777777777777777777777777"), .fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "8888888888888888888888888888888888888888888822222222222222222222"), .fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "33333333333333333333CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC"), .fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")]
]⟩

private def physicalRow60 : Row := ⟨60, "fixed", 78969917, #[
  #[.fixed (word "1111111221111111111111110011111441111111111111111111111111111111"), .fixed (word "1222200000023322211114444441111100000000000000001111100000011111"), .fixed (word "1222223333223322211111111111111100000000011000001111100000011100"), .fixed (word "1222223222111111111111332233311100000000011000001111100000011100")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "7777777777778888777777777777777777777777666644444444444444444444"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "4444444444444444444488888888888888888888888888888888888888888888"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888888222222222"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "77777788888888888888888888888888CCCCCC88888888888888888222222222"), .fixed (word "6666666666888888AAAAAAAAAA88888888888888888884888888888222222222")],
  #[.fixed (word "AAAAAAAAAAAAAAAAAAAAAAAAAA9999BBBBAAAAAAAAAAAAAAAAAAAAA333333333"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "AAAAAAAAAAAAAAABAAAAAAAAAAAAA9AAAAAAAAAAAAAAA9999BBBBAA333333333")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "77777777777777277777777777777777777777777777774477A7777777444444"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "7777777777777777777777777777777777777669999999779999999777444444")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "6666666666666666666666666666666666666666644666666666666633333343")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "7777777777777777777777777777777777775555555555555555774444444444")],
  #[.fixed (word "CCCCCCBBBBBBBBDDDDDDDDDBBBBBBBBBBBBBBBBBBBBBBBBDDCCCCCCCCCB9997B"), .fixed (word "CCCCCCBBBBBBBBDDDDDDDDDBBB88BBEEBBBBBBBBBBBBBBBDDCCCCCCCCCB9997B")]
]⟩

private def physicalRow61 : Row := ⟨61, "fixed", 530217651, #[
  #[.fixed (word "6664466666889BBB228222222664444444466686666222267777666466666666"), .fixed (word "555555555553355555889BBB2282222225533333333555855552222577775523"), .fixed (word "B8884433333333333333333322778AAA22228222233333333333339444433667"), .fixed (word "66666663366666889BBB22822222266333333336668666622226777766636666")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000"), .fixed (word "2222000000000200002331111111111122211322211122211154241011111111"), .fixed (word "2220000000002000022200000000000222003222000222000553521222222222")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000"), .fixed (word "7777744111000000000033333333330000000000000000000011143333333345")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000"), .fixed (word "0001000111111111111100111111111112111110000000001100000000111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111"), .fixed (word "1111111111111111333333333333333333333330302210112233333322223333")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111"), .fixed (word "4555544424242224553444004444443333444444447555202000000000000000")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")]
]⟩

private def physicalRow62 : Row := ⟨62, "fixed", 788198352, #[
  #[.fixed (word "6664466666889BBB228222222664444444466686666222267777666466666666"), .fixed (word "555555555553355555889BBB2282222225533333333555855552222577775523"), .fixed (word "B8884433333333333333333322778AAA22228222233333333333339444433667"), .fixed (word "66666663366666889BBB22822222266333333336668666622226777766636666")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000"), .fixed (word "0000000355511555002220002222000002200200511135533388685555557774"), .fixed (word "0000211000000088685555555533000355511555533350555222220000022002")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000"), .fixed (word "0001000111111111111100111111111112111110000000001100000000111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111"), .fixed (word "1111111111111111333333333333333333333330302210112233333322223333")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111"), .fixed (word "4555544424242224553444004444443333444444447555202000000000000000")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")]
]⟩

private def physicalRow63 : Row := ⟨63, "fixed", 252016362, #[
  #[.fixed (word "0000000000000000000000000000000000000011000000000000000000000000")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "AAAAAAAAA7788AAAAAAAACC88AAAAAAAAAAAAAAAAAAA33333333333333333333"), .fixed (word "AAAAAAAAA7788AAAAA9AAAAAAAAAAAAAAAAAAAAAAAAA44444444444444454444")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "33222233333333333333DDDDDDDDDDDDDDDDDDDDDCCDDD9999DBBDDDEEDDDD88"), .fixed (word "33335333333333333333DDDDDDDDDDDDDDDDDDDDDCCDDD9999DDDDDDEEDDBD88")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "1111111177777777777777777777777777777777B88BBB999CEBBBBBBBBBBB88"), .fixed (word "0001100000000000777777777777777777777777BBBBBB99979BBBBBBBBBBB88")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "0001100000000000777777777767777777777777777677007777777777777777")],
  #[.fixed (word "CGE8888CCCCFA9998888AAAABBBBBBBBBBBBBGJJFFFBBFFFBFIIIBBBHAAA8CCC")]
]⟩

private def physicalRow64 : Row := ⟨64, "fixed", 75220463, #[
  #[.fixed (word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333399999999999999999999999999997777777777777788"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "AAAAAAAAA8888AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "11111111111111111111BBBBBBBBBBBBBBDBBBBBBBBBBB9999BBBBBBBBBBBB88")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "0777777777777777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "1111111177777777777777777777777777777777BBBBBB9999BBBBBBBBBBBB88")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "0000000000000000777777777766777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "999999BBB9888BDAADDDGJGGGGDDDDBBBBEGJGGEBBBCCCCFFFBBBF9999AAA999")]
]⟩

private def physicalRow65 : Row := ⟨65, "fixed", 211990988, #[
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "3333333333333333333399999999999999999999999999999999999999999999")],
  #[.fixed (word "3333333333333333333399999999999999999999999999999999999999999999"), .fixed (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "11111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA")],
  #[.fixed (word "3333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "7777777777777777777777777777777777777777777777777777777777777775"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666660"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666660"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "6666666662666666666666666666666666666666666666666666666666666660")],
  #[.fixed (word "9999999999999999999999999999999999999999999999999999999999999999")]
]⟩

private def physicalRow66 : Row := ⟨66, "fixed", 1911084752, #[
  #[.fixed (word "66666776677666CB9CCEG247666C2EGEC666CCCC7788686678CC897788CCBB89"), .fixed (word "8976875666CB9CCEG245666C2EGEC666CCCC5588686678AA8977AACCBB896688"), .fixed (word "7865555666CB9CC7G245666C2EGEC666CCCC569979E789BB9A88B9BBAA785577"), .fixed (word "8876875666CB9CCEG245666C2EGEC666CCCC5588696678AA8977CCEEBB896688")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000"), .fixed (word "1111111033333003333333330000000000000000000000000000000000001111")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111"), .fixed (word "44BB333333656633BB2000000000004084444004443542604222330000057334")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111"), .fixed (word "2222222222222222668888686666668896666B88066A8AAA66666666666A2886"), .fixed (word "00000000000000110066665666666688A8886B88077AAAAA6666666666660665")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222111111111111111111111111111111111111111111111111")]
]⟩

private def physicalRow67 : Row := ⟨67, "fixed", 77560589, #[
  #[.fixed (word "2233333333333333333333333333333333333333333333333333333333222222")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "8888888888888888888888888888888888888888888844444444444444444444"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "4444444444444444444499999999999999999999999999999999999999999999")],
  #[.fixed (word "4444444444444444444499999999999999999999999999999999999999999999"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "9999999999999999999999999999999999999999999999999999999111111111"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "DDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDD444444444"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555"), .fixed (word "3333333333377777777777777777777777777777777777777777777777777777")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888888844444444"), .fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[.fixed (word "999999999999999999999999999AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA99999")]
]⟩

private def physicalRow68 : Row := ⟨68, "fixed", 3002141, #[
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "6666666644444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "6666666666664444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "8888888888888888888888888888888888888888888844444444444444444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "4444444444444444444499999999999999999999999999999999999999999999"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "9999999999999999999999999999999999999999999999999999999222222222"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB333333333333")],
  #[.fixed (word "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC333333333"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "1111111177777777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888000000000000"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888888855555555"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888888844444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888886666666666"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "8888888888888888888888888888888888888888888888888888884444444444")],
  #[.fixed (word "99999999999999999999999999999999AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA")]
]⟩

private def physicalRow69 : Row := ⟨69, "fixed", 2076357, #[
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "6666666644444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "6666666666664444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "8888888888888888888888888888888888888888888844444444444444444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "4444444444444444444499999999999999999999999999999999999999999999"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "9999999999999999999999999999999999999999999999999999999222222222"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB333333333333")],
  #[.fixed (word "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC333333333"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "1111111177777777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "1111111111117777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888000000000000"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888888844444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888886666666666"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "8888888888888888888888888888888888888888888888888888884444444444")],
  #[.fixed (word "99999999999999999999999999999999AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA")]
]⟩

private def physicalRow70 : Row := ⟨70, "fixed", 37760351, #[
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "6666666644444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "4444444444444444444444444444444444444444444444444444444444444444"), .fixed (word "6666666666664444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "8888888888888888888888888888888888888888888844444444444444444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "4444444444444444444499999999999999999999999999999999999999999999"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "9999999999999999999999999999999999999999999999999999999222222222"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB333333333333")],
  #[.fixed (word "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC333333333"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "1111111177777777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "1111111111117777777777777777777777777777777777777777777777777777"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888000000000000"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "8888888888888888888888888888888888888888888888888888888844444444")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888888844444444"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "8888888888888888888888888888888888888888888888888888886666666666"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[.fixed (word "6666666666666666666666666666666666666666666666666666666666666666"), .fixed (word "8888888888888888888888888888888888888888888888888888884444444444")],
  #[.fixed (word "99999999999999999999999999999999AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA")]
]⟩

private def physicalRow71 : Row := ⟨71, "fixed", 252387667, #[
  #[.fixed (word "1111111111111111111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "7777777777777777777777777777777777777777777777777777222222222222"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "0000000044444444444444444444444444444444444444444444444444444444"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "0000000000000000888888888888888888888888888888888888888888888888")],
  #[.fixed (word "0000000000000000444444444444444444444444444444444444444444444444"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "0000000044444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "5555555555553333333333333333333333333333333333333333333333333333"), .fixed (word "0000000000000000444444444444444444444444444444444444444444444444"), .fixed (word "7777777777777777777777777777777777777777777777777777222222222222")],
  #[.fixed (word "0000000000008888888888888888888888888888888888888888888888888888")]
]⟩

private def physicalRow72 : Row := ⟨72, "fixed", 5118972890, #[
  #[.fixed (word "1111111111111111111111111111111111111111111111111111111111111111")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[.fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "2222222222222222222266666666666666666666666666666666666666666666")],
  #[.fixed (word "7777777777777777777777777777777777777777777777777777222222222222"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[.fixed (word "0000000044444444444444444444444444444444444444444444444444444444"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "0000000000000000888888888888888888888888888888888888888888888888")],
  #[.fixed (word "0000000000000000444444444444444444444444444444444444444444444444"), .fixed (word "3333333333333333333333333333333333333333333333333333333333333333"), .fixed (word "0000000044444444444444444444444444444444444444444444444444444444")],
  #[.fixed (word "5555555555553333333333333333333333333333333333333333333333333333"), .fixed (word "0000000000000000444444444444444444444444444444444444444444444444"), .fixed (word "7777777777777777777777777777777777777777777777777777222222222222")],
  #[.fixed (word "0000000000008888888888888888888888888888888888888888888888888888"), .fixed (word "6666666666666666666666666666666666666666666666666666666666666666")]
]⟩

private def physicalRow73 : Row := ⟨73, "free", 7666241, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32, .band 51 50 46],
  #[.band 51 50 42],
  #[.band 51 50 44],
  #[.band 51 50 42],
  #[.band 53 52 48],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow74 : Row := ⟨74, "free", 23087205, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 51 48 2, .band 52 48 8, .band 53 50 56],
  #[.band 53 48 8],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow75 : Row := ⟨75, "free", 11055264, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 56 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 52 51 48, .band 55 51 49],
  #[.band 53 48 7, .band 53 49 6, .band 52 51 32],
  #[.band 55 51 4, .band 54 52 32],
  #[.band 56 56 32],
  #[.band 48 48 32]
]⟩

private def physicalRow76 : Row := ⟨76, "free", 11864460, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 53 49 6, .band 51 51 32],
  #[.band 51 51 32],
  #[.band 52 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 51 51 32, .band 52 52 32],
  #[.band 53 48 9, .band 53 51 56],
  #[.band 54 48 8],
  #[.band 48 48 32],
  #[.band 48 48 32, .band 53 53 32]
]⟩

private def physicalRow77 : Row := ⟨77, "free", 108645495, #[
  #[.band 52 52 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 56 48 8, .band 56 50 8, .band 55 54 60],
  #[.band 65 49 4, .band 65 50 4, .band 66 57 32],
  #[.band 50 48 4, .band 50 50 32],
  #[.band 50 50 32, .band 52 52 32],
  #[.band 50 50 32, .band 53 53 32],
  #[.band 50 50 32, .band 53 53 32],
  #[.band 50 50 32, .band 53 50 32],
  #[.band 50 50 32, .band 51 50 8],
  #[.band 50 50 32, .band 51 50 8]
]⟩

private def physicalRow78 : Row := ⟨78, "free", 10954622, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 52 52 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 49 48 54, .band 49 48 62],
  #[.band 49 48 54],
  #[.band 49 48 54]
]⟩

private def physicalRow79 : Row := ⟨79, "free", 98572093, #[
  #[.band 48 48 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 54 49 32],
  #[.band 50 49 32],
  #[.band 52 50 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 65 53 5]
]⟩

private def physicalRow80 : Row := ⟨80, "free", 64901968, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 51 50 44],
  #[.band 51 50 42],
  #[.band 52 52 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow81 : Row := ⟨81, "free", 65906842, #[
  #[.band 50 50 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 56 54 52],
  #[.band 57 54 38],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 54 54 32],
  #[.band 55 54 44],
  #[.band 55 54 44],
  #[.band 57 57 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow82 : Row := ⟨82, "free", 5006576, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 54 50 54],
  #[.band 57 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 53 50 52],
  #[.band 53 50 52],
  #[.band 57 56 61],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow83 : Row := ⟨83, "free", 98435353, #[
  #[.band 49 49 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 52 51 22],
  #[.band 54 48 42],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow84 : Row := ⟨84, "free", 11042241, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 51 50 46],
  #[.band 51 50 42],
  #[.band 51 50 44],
  #[.band 51 50 42],
  #[.band 56 55 48],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow85 : Row := ⟨85, "free", 110393424, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 51 50 44],
  #[.band 51 50 44],
  #[.band 51 50 44],
  #[.band 53 52 35],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow86 : Row := ⟨86, "free", 5323260, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 53 50 25],
  #[.band 54 48 39],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow87 : Row := ⟨87, "free", 45154216, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 53 53 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow88 : Row := ⟨88, "free", 69711857, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 52 50 50],
  #[.band 52 50 46],
  #[.band 52 50 46],
  #[.band 53 53 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow89 : Row := ⟨89, "free", 7688853, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 51 50 45],
  #[.band 51 50 45],
  #[.band 52 52 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow90 : Row := ⟨90, "free", 5282145707, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 52 51 43],
  #[.band 52 51 43],
  #[.band 55 53 31],
  #[.band 49 48 17]
]⟩

private def physicalRow91 : Row := ⟨91, "free", 27678401, #[
  #[.band 51 50 53],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 54 54 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow92 : Row := ⟨92, "free", 18379607844, #[
  #[.band 52 50 34],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 49 48 56],
  #[.band 49 48 54],
  #[.band 49 48 54]
]⟩

private def physicalRow93 : Row := ⟨93, "free", 79800920, #[
  #[.band 49 49 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 50 50 32],
  #[.band 53 50 43],
  #[.band 53 50 43],
  #[.band 57 54 24],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32],
  #[.band 48 48 32]
]⟩

private def physicalRow94 : Row := ⟨94, "free", 9993250, #[
  #[.band 50 50 32],
  #[.band 51 51 32],
  #[.band 51 51 32],
  #[.band 53 51 32],
  #[.band 54 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32]
]⟩

private def physicalRow95 : Row := ⟨95, "free", 85126004, #[
  #[.band 56 56 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 49 49 32],
  #[.band 53 49 32],
  #[.band 50 49 32],
  #[.band 51 50 32],
  #[.band 52 51 32],
  #[.band 52 52 32],
  #[.band 52 52 32],
  #[.band 55 52 48],
  #[.band 55 52 48]
]⟩

private def physicalRow96 : Joined := ⟨326106766, 10, #[
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333300000000000000000000000000000000"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "9999999999999999999999999999999999999999999999999444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "44444444444444444444BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB", word "9999999999999999999999999999999999999999999944444444444444444444"), (word "44444444444444444444BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "9999999999999999999999999999999999999999999944444444444444444444"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "44444444444444444444AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC11111111111111111111", word "44444444444444444444AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC11111111111111111111", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "66666666666666666666BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB", word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22222222222222222222"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22222222222222222222")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888886", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "66666666666666666666AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888880", word "8888888888888888888888888888888888888888888888888888888888888886"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "8888888888888888888888888888888888888888888888888888888888888886"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "8888888888888888888888888888888888888888888888888888888888888886"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888883", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "8888888888888888888888888888888888888888888888888888888888888883", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "7777777777777777777777777777777777777777777777777777777777777776", word "7777777777777777777777777777777777777777777777771111111111111111")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "7777777777777777777777777777777777777777777777777777777777777770", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "7777777777777777777777777777777777777777777777777777777777777770", word "7777777777777777777777777777777777777777777777771111111111111111")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888888", word "8888888888888888888888888888888888888888888888888888888888888888")]
]⟩

private def physicalRow97 : Joined := ⟨325942902, 75, #[
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333300000000000000000000000000000000"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "9999999999999999999999999999999999999999999999999444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "9999999999999999999999999999999999999999999999999444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "44444444444444444444BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "9999999999999999999999999999999999999999999944444444444444444444"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "44444444444444444444AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC11111111111111111111", word "44444444444444444444AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC11111111111111111111", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "66666666666666666666BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "66666666666666666666BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB", word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22222222222222222222"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22222222222222222222")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888886", word "66666666666666666666AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "66666666666666666666AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888880", word "8888888888888888888888888888888888888888888888888888888888888886"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "8888888888888888888888888888888888888888888888888888888888888886"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "8888888888888888888888888888888888888888888888888888888888888886"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888883", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "7777777777777777777777777777777777777777777777771111111111111111")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "7777777777777777777777777777777777777777777777777777777777777776", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "7777777777777777777777777777777777777777777777777777777777777770", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "7777777777777777777777777777777777777777777777777777777777777770", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "7777777777777777777777777777777777777777777777771111111111111111"), (word "7777777777777777777777777777777777777777777777777777777777777770", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "7777777777777777777777777777777777777777777777777777777777777770", word "7777777777777777777777777777777777777777777777771111111111111111")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888888", word "8888888888888888888888888888888888888888888888888888888888888888")]
]⟩

private def physicalRow98 : Joined := ⟨166543313, 75, #[
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[(word "2222222222222222222777777777777777777777777777777777777777777777", word "2222222222222222222666666666666666666666666666666666666666666666"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "2222222222222222222777777777777777777777777777777777777777777777", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "2222222222222222222777777777777777777777777777777777777777777777", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "2222222222222222222266666666666666666666666666666666666666666666", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "2222222222222222222266666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "8888888888888888888888888888888888888888888888888222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "8888888888888888888888888888888888888888888888888222222222222222", word "2222222222222222222255555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222255555555555555555555555555555555555555555555"), (word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22222222222222222222", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB22222222222222222222", word "2222222222222222222255555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC", word "9999999999999999999999999999999999999999999922222222222222222222"), (word "11111111111111111111CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "9999999999999999999999999999999999999999999922222222222222222222"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "9999999999999999999999999999999999999999999999999999999999999994", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111155555555555555555555555555555555555555555555", word "7777777777777777777777777777777777777777777777777777777777777774"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111777777777777777777777777777777777777777777777", word "7777777777777777777777777777777777777777777777777777777777777774")],
  #[(word "1111111111111111111777777777777777777777777777777777777777777777", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111777777777777777777777777777777777777777777777", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "2222222222222222222777777777777777777777777777777777777777777777", word "2222222222222222222666666666666666666666666666666666666666666666"), (word "2222222222222222222777777777777777777777777777777777777777777777", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111777777777777777777777777777777777777777777777", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "1111111111111111111777777777777777777777777777777777777777777777", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "8888888888888888888888888888888888888888888888888888888888888888")]
]⟩

private def physicalRow99 : Joined := ⟨41043921, 65, #[
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "6666666666666666666666666666666666666666666666666666666666666666")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777722222222222222222222")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "9999999999999999999999999999999999999999999922222222222222222222")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222244444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555522222222222222222222"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "22222222222222222222999999999999B99999888899999997777777799AAAA9"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "9999999999999999999999999999999999999999999999999444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA44444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "44444444444444444444BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC11111111111111111111", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "66666666666666666666BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888886", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "0000000000000000000044444444444444444444444444444444444444444444")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888883", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "8888888888888888888888888888888888888888888888888888888888888886", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "7777777777777777777777777777777777777777777777777777777777777776", word "2222222222222222222244444444444444444444444444444444444444444444")],
  #[(word "7777777777777777777777777777777777777777777777777777777777777770", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "6666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "7777777777777777777777777777777777777777777777777777777777777770", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "8888888888888888888888888888888888888888888888888888888888888888", word "2222222222222222222244444444444444444444444444444444444444444444"), (word "8888888888888888888888888888888888888888888888888888888888888888", word "3333333333333333333333333333333333333333333333333333333333333333")]
]⟩

private def physicalRow100 : Joined := ⟨6087383576, 55, #[
  #[(word "5555555555555555555555555555555555555555555555555555555577777777", word "3222222222222222222222222222222222222222222222222222222222222222"), (word "5555555555555555555555555555555555555555555555555555555577777777", word "9999999999999999999999992222222222222222222222222222222222222222")],
  #[(word "5000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000077777777777777777777777777777777", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000077777777777777777777777777777777", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111100000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "3333333333333333333333333333333333333333333333333333333300000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111100000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000000000000000000000000000000000000000000000000", word "4444444444444444444444444444444466666666666666666666666666666666"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444466666666666666666666666666666666"), (word "0000000000000000000022222222222222222222222222222222222222222222", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000000000000000000022222222222222222222222222222222222222222222", word "4444444444444444444444444444444466666666666666666666666666666666")],
  #[(word "4444444444444444444444444444444444444444444444440000000000000000", word "4444444444444444444444444444444466666666666666666666666666666666"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "6666666666666666666666666666666666666666666600000000000000000000", word "4444444444444444444444444444444466666666666666666666666666666666")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444444444444444444466666666666666666666666666666666"), (word "0000888888888888888888888888888888888888888888888888888888888888", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "0000888888888888888888888888888888888888888888888888888888888888", word "4444444444444444444444444444444466666666666666666666666666666666")],
  #[(word "4444444444444444444444444444444444444444444444440000000000000000", word "8888888888888888888888888888888866666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444440000000000000000", word "4444444444444444777777777777777777777777777777777777777777777777"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "8888888888888888888888888888888866666666666666666666666666666666"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "4444444444444444777777777777777777777777777777777777777777777777")],
  #[(word "1111111111111111111133333333333333333333333333333333333333333333", word "9999999999999999999999999999999999999999999999999999999999999999"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "5555555555555555000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444440000000000000000", word "AAAAAAAAAAAAAAA0000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444440000000000000000", word "1111111111111111111111111111111111111111111111111111111111111111"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "AAAAAAAAAAAAAAA0000000000000000000000000000000000000000000000000"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "1111111111111111111111111111111111111111111111111111111111111111")]
]⟩

private def physicalRow101 : Joined := ⟨9435620, 5, #[
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "1111111111111111111111111111111111111111111111111111111111111111")],
  #[(word "2222222222222222222555555555555555555555555555555555555555555555", word "3333333333333333333666666666666666666666666666666666666666666666"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222288888888888888888888888888888888888888888888", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "2222222222222222222288888888888888888888888888888888888888888888", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "9999999999999999999999999999999999999999999922222222222222222222", word "22222222222222222222CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC"), (word "9999999999999999999999999999999999999999999922222222222222222222", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "2222222222222222222288888888888888888888888888888888888888888888", word "3333333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "7777777777777777777777777777777777777777777777777777777777777777", word "8888888888888888888888888888888888888888888888888888888888888888")]
]⟩

private def physicalRow102 : Joined := ⟨60426863, 10, #[
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "1111111111111111111111111111111111111111111111111111111111111111")],
  #[(word "2222222222222222222555555555555555555555555555555555555555555555", word "3333333333333333333666666666666666666666666666666666666666666666"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333399999999999999999999999999999999999999999999")],
  #[(word "2222222222222222222288888888888888888888888888888888888888888888", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "2222222222222222222288888888888888888888888888888888888888888888", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "9999999999999999999999999999999999999999999922222222222222222222", word "22222222222222222222CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC"), (word "9999999999999999999999999999999999999999999922222222222222222222", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "7777777777777777777777777777777777777777777777777777777777777777", word "8888888888888888888888888888888888888888888888888888888888888888")]
]⟩

private def physicalRow103 : Joined := ⟨10094693, 70, #[
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "1111111111111111111111111111111111111111111111111111111111111111")],
  #[(word "2222222222222222222555555555555555555555555555555555555555555555", word "3333333333333333333666666666666666666666666666666666666666666666"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333399999999999999999999999999999999999999999999")],
  #[(word "2222222222222222222288888888888888888888888888888888888888888888", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "2222222222222222222288888888888888888888888888888888888888888888", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "9999999999999999999999999999999999999999999922222222222222222222", word "22222222222222222222CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC"), (word "9999999999999999999999999999999999999999999922222222222222222222", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "2222222222222222222288888888888888888888888888888888888888888888", word "3333333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "7777777777777777777777777777777777777777777777777777777777777777", word "8888888888888888888888888888888888888888888888888888888888888888")]
]⟩

private def physicalRow104 : Joined := ⟨14240438, 0, #[
  #[(word "6666666666666666666666666666666666666666666666666666666688888888", word "0000000000000000000000000000000000000000000000000000000000000000")],
  #[(word "6333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222666666666666666666666666666666666666666666666"), (word "6333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "3333333333333333333333333333333388888888888888888888888888888888", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "4444444444444444444444444444444433333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "5555555555555555555555555555555555555555555555555555555533333333", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "5555555555555555555555555555555555555555555555555555555533333333", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222255555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "8888888888888888888888888888888888888888888822222222222222222222"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111111199999999999999999999999999999999999999999999")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "3333333333333333333377777777777777777777777777777777777777777777", word "1111111111111111111166666666666666666666666666666666666666666666"), (word "3333333333333333333377777777777777777777777777777777777777777777", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "3333333333333333333377777777777777777777777777777777777777777777", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111111166666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111111666666666666666666666666666666666666666666666")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111111166666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111111666666666666666666666666666666666666666666666")],
  #[(word "0000000000000000000099999999999999999999999999999999999999999999", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222222666666666666666666666666666666666666666666666")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111155555555555555555555555555555555555555555555", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111155555555555555555555555555555555555555555555", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "1111111111111111111155555555555555555555555555555555555555555555", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111111666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "1111111111111111111155555555555555555555555555555555555555555555", word "7777777777777777777777777777777777777777777777777777777777777777"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777777")]
]⟩

private def physicalRow105 : Joined := ⟨82204003, 10, #[
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555544444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555554444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "7777777777777777777777777777777777777777777744444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444488888888888888888888888888888888888888888888", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "8888888888888888888888888888888888888888888888888888888222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA333333333", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "1666666666666666666666666666666666666666666666666666666666666666", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "1666666666666666666666666666666666666666666666666666666666666666", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "1666666666666666666666666666666666666666666666666666666666666666", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333399999999999999999999999999999999999999999999")],
  #[(word "1111111111116666666666666666666666666666666666666666666666666666", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "1111111111116666666666666666666666666666666666666666666666666666", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "1111111111116666666666666666666666666666666666666666666666666666", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "11111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "7777777777777777777777777777777777777777777777777777000000000000", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "7777777777777777777777777777777777777777777777777777000000000000", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444488888888888888888888888888888888888888888888", word "3333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "7777777777777777777777777777777777777777777777777777777744444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "7777777777777777777777777777777777777777777777777777777744444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "6666666666666666666666666666666666666666666666666666666666666660"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "6666666666666666666666666666666666666666666666666666666666666660"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "6666666662666666666666666666666666666666666666666666666666666660"), (word "7777777777777777777777777777777777777777777777777777774444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "8888888888888888888888888888888899999999999999999999999999999999", word "9999999999999999999999999999999999999999999999999999999999999999")]
]⟩

private def physicalRow106 : Joined := ⟨10179811, 5, #[
  #[(word "0000000000000000000000000000000000000000000000000000000000000000", word "1111111111111111111111111111111111111111111111111111111111111111")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "4444444444444444444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "4444444444444444444444444444444444444444444444444444444444444444")],
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "2222222222222222222222222222222222222222222222222222222222222222", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333399999999999999999999999999999999999999999999")],
  #[(word "2222222222222222222288888888888888888888888888888888888888888888", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "2222222222222222222288888888888888888888888888888888888888888888", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "9999999999999999999999999999999999999999999922222222222222222222", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "6666666666666666666666666666666666666666666666666666666666666664", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000099999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "11111111111111111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "2222222222222222222288888888888888888888888888888888888888888888", word "3333333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "2222222222222222222666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "1111111111111111111555555555555555555555555555555555555555555555", word "2222222222222222222666666666666666666666666666666666666666666666"), (word "1111111111111111111555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "7777777777777777777777777777777777777777777777777777777777777777", word "8888888888888888888888888888888888888888888888888888888888888888")]
]⟩

private def physicalRow107 : Joined := ⟨213297679, 10, #[
  #[(word "2222222222222222222222222222222222222222222222222222222222222222", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555544444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "7777777777777777777777777777777777777777777744444444444444444444", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "4444444444444444444488888888888888888888888888888888888888888888", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "8888888888888888888888888888888888888888888888888888888222222222", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA333333333", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333399999999999999999999999999999999999999999999")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333333399999999999999999999999999999999999999999999"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "11111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"), (word "7777777777777777777777777777777777777777777777777777000000000000", word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333"), (word "7777777777777777777777777777777777777777777777777777000000000000", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "7777777777777777777777777777777777777777777777777777000000000000", word "11111111AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "3333333333333333BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "7777777777777777777777777777777777777777777777777777777744444444", word "7777777777777777777777777777777777777777777777777777777777777775"), (word "7777777777777777777777777777777777777777777777777777777744444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555")],
  #[(word "5555555555555555555555555555555555555555555555555555555555555555", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "5555555555555555555555555555555555555555555555555555555555555555", word "6666666662666666666666666666666666666666666666666666666666666660"), (word "7777777777777777777777777777777777777777777777777777774444444444", word "5555555555555555555555555555555555555555555555555555555555555555"), (word "7777777777777777777777777777777777777777777777777777774444444444", word "6666666662666666666666666666666666666666666666666666666666666660")],
  #[(word "8888888888888888888888888888888899999999999999999999999999999999", word "9999999999999999999999999999999999999999999999999999999999999999")]
]⟩

private def physicalRow108 : Joined := ⟨925421546, 25, #[
  #[(word "6666666666666666666666666666666666666666666666666666666688888888", word "7777777777777777777777777777878557777755557777777777777777777777")],
  #[(word "6333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333388888888888888888888888888888888", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000111111111111000000000000000111111111111111100000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333377777777777777777777777777777777777777777777", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "8888888888888888888888888888888888888888888822222222222222222222", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "0000000000000000000099999999999999999999999999999999999999999999", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000022222222222222224444444444666666666666666644")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000330000000333333333333333333333333333333333333333333333333"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000022222222223322222222222222223332233333333433"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000330000000333333333333333333333333333333323433333333333333")],
  #[(word "1111111111111111111155555555555555555555555555555555555555555555", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "1111111111111111111155555555555555555555555555555555555555555555", word "0000000000000000000022222222222222222222222222222222222222222222"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000022222222222222222222222222222222222222222222")]
]⟩

private def physicalRow109 : Joined := ⟨2192737018, 70, #[
  #[(word "6666666666666666666666666666666666666666666666666666666688888888", word "7777777777777777777777777777878557777755557777777777777777777777")],
  #[(word "6333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333388888888888888888888888888888888", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "5555555555555555555555555555555555555555555555555555555533333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "0000111111111111000000000000000111111111111111100000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333377777777777777777777777777777777777777777777", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "8888888888888888888888888888888888888888888822222222222222222222", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "0000000000000000000099999999999999999999999999999999999999999999", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000022222222222222224444444444666666666666666644")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000022222222223322222222222222223332233333333433"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000330000000333333333333333333333333333333323433333333333333")],
  #[(word "1111111111111111111155555555555555555555555555555555555555555555", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "1111111111111111111155555555555555555555555555555555555555555555", word "0000000000000000000022222222222222222222222222222222222222222222"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "0000000000000000000022222222222222222222222222222222222222222222")]
]⟩

private def physicalRow110 : Joined := ⟨1014052, 10, #[
  #[(word "7777777777777777777777777777777777777777777777777777777788888888", word "1111111111111111111111111111111111111111111111111111111111111111")],
  #[(word "7111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111188888888888888888888888888888888", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "5555555555555555555555555555555555555555555555555555555511111111", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "3333333333333333333333333333333311111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "2222222222222222222222222222222222222222222222222222222222222222"), (word "1111111111119999999999999999999999999999999999999999999999999999", word "2222222222222222222222222222222222222222222222222222222222222222")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA33333333333333333333", word "2222222222222222222266666666666666666666666666666666666666666666")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "7777777777777777777777777777777777777777777777777777222222222222"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "7777777777777777777777777777777777777777777777777777222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333333333333333333333333333333333333333333333333")],
  #[(word "1111111111111111111111111111111111111111111111111111111111111111", word "0000000044444444444444444444444444444444444444444444444444444444"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "1111111111111111111111111111111111111111111111111111111111111111", word "0000000000000000888888888888888888888888888888888888888888888888"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "0000000044444444444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "0000000000000000888888888888888888888888888888888888888888888888")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "0000000000000000444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "3333333333333333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "0000000044444444444444444444444444444444444444444444444444444444")],
  #[(word "4444444444444444444444444444444444444444444400000000000000000000", word "5555555555553333333333333333333333333333333333333333333333333333"), (word "4444444444444444444444444444444444444444444400000000000000000000", word "0000000000000000444444444444444444444444444444444444444444444444"), (word "4444444444444444444444444444444444444444444400000000000000000000", word "7777777777777777777777777777777777777777777777777777222222222222"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "5555555555553333333333333333333333333333333333333333333333333333"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "0000000000000000444444444444444444444444444444444444444444444444"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "7777777777777777777777777777777777777777777777777777222222222222"), (word "6666666666666666666666666666666666666666666660000000000000000000", word "5555555555553333333333333333333333333333333333333333333333333333"), (word "6666666666666666666666666666666666666666666660000000000000000000", word "0000000000000000444444444444444444444444444444444444444444444444"), (word "6666666666666666666666666666666666666666666660000000000000000000", word "7777777777777777777777777777777777777777777777777777222222222222")],
  #[(word "6666666666666666666666666666666666666666666660000000000000000000", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "0000000000008888888888888888888888888888888888888888888888888888"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "6666666666666666666666666666666666666666666666666666666666666666"), (word "4444444444444444444444444444444444444444444400000000000000000000", word "0000000000008888888888888888888888888888888888888888888888888888"), (word "4444444444444444444444444444444444444444444400000000000000000000", word "6666666666666666666666666666666666666666666666666666666666666666")]
]⟩

private def physicalRow111 : Joined := ⟨54461501, 70, #[
  #[(word "6666666666666666666666666666666666666666666666666666666688888888", word "8876875666CB9CCEG245666C2EGEC666CCCC5588696678AA8977CCEEBB896688"), (word "6666666666666666666888888886666666666666666666666666666666666666", word "66666776677666CB9CCEG247666C2EGEC666CCCC7788686678CC897788CCBB89"), (word "6666666666666666666888888886666666666666666666666666666666666666", word "8976875666CB9CCEG245666C2EGEC666CCCC5588686678AA8977AACCBB896688"), (word "6666666666666666666888888886666666666666666666666666666666666666", word "8876875666CB9CCEG245666C2EGEC666CCCC5588696678AA8977CCEEBB896688")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333388888888888888888888888888888888", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444144444474444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "5555555555555555555555555555555555555555555555555555555533333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333377777777777777777777777777777777777777777777", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "8888888888888888888888888888888888888888888822222222222222222222", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "44BB333333656633BB2000000000004084444004443542604222330000057334")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "00000000000000110066665666666688A8886B88077AAAAA6666666666660665")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[(word "1111111111111111111155555555555555555555555555555555555555555555", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111")]
]⟩

private def physicalRow112 : Joined := ⟨3168606786, 70, #[
  #[(word "6666666666666666666666666666666666666666666666666666666688888888", word "8876875666CB9CCEG245666C2EGEC666CCCC5588696678AA8977CCEEBB896688"), (word "6666666666666666666888888886666666666666666666666666666666666666", word "66666776677666CB9CCEG247666C2EGEC666CCCC7788686678CC897788CCBB89"), (word "6666666666666666666888888886666666666666666666666666666666666666", word "8976875666CB9CCEG245666C2EGEC666CCCC5588686678AA8977AACCBB896688"), (word "6666666666666666666888888886666666666666666666666666666666666666", word "8876875666CB9CCEG245666C2EGEC666CCCC5588696678AA8977CCEEBB896688")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333388888888888888888888888888888888", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444144444474444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "5555555555555555555555555555555555555555555555555555555533333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444433333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333333333333333333333333333333333333333333333333", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "3333333333333333333377777777777777777777777777777777777777777777", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "8888888888888888888888888888888888888888888822222222222222222222", word "1111111111111111000000000000000000000000000000000000000000000000"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "1111111111111111000000000000000000000000000000000000000000000000")],
  #[(word "33333333333333333333CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "33333333333333333333CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC", word "44BB333333656633BB2000000000004084444004443542604222330000057334"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "44BB333333656633BB2000000000004084444004443542604222330000057334")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "00000000000000004466665666666688A8886B88077AAAAA6666666666660665"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222668888686666668896666B88066A8AAA66666666666A2886"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "00000000000000110066665666666688A8886B88077AAAAA6666666666660665")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[(word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111")],
  #[(word "1111111111111111111155555555555555555555555555555555555555555555", word "2222222222222222111111111111111111111111111111111111111111111111"), (word "4444444444444444444444444444444444444444444444444444444444444444", word "2222222222222222111111111111111111111111111111111111111111111111")]
]⟩

def saved : Data :=
  ⟨[physicalRow95, physicalRow94, physicalRow93, physicalRow92, physicalRow91, physicalRow90, physicalRow89, physicalRow88, physicalRow87, physicalRow86, physicalRow85, physicalRow84, physicalRow83, physicalRow82, physicalRow81, physicalRow80, physicalRow79, physicalRow78, physicalRow77, physicalRow76, physicalRow75, physicalRow74, physicalRow73, physicalRow72, physicalRow71, physicalRow70, physicalRow69, physicalRow68, physicalRow67, physicalRow66, physicalRow65, physicalRow64, physicalRow63, physicalRow62, physicalRow61, physicalRow60, physicalRow59, physicalRow58, physicalRow57, physicalRow56, physicalRow55, physicalRow54, physicalRow53, physicalRow52, physicalRow51, physicalRow50, physicalRow49, physicalRow48, physicalRow47, physicalRow46, physicalRow45, physicalRow44, physicalRow43, physicalRow42, physicalRow41, physicalRow40, physicalRow39, physicalRow38, physicalRow37, physicalRow36, physicalRow35, physicalRow34, physicalRow33, physicalRow32, physicalRow31, physicalRow30, physicalRow29, physicalRow28, physicalRow27, physicalRow26, physicalRow25, physicalRow24, physicalRow23, physicalRow22, physicalRow21, physicalRow20, physicalRow19, physicalRow18, physicalRow17, physicalRow16, physicalRow15, physicalRow14, physicalRow13, physicalRow12, physicalRow11, physicalRow10, physicalRow9, physicalRow8, physicalRow7, physicalRow6, physicalRow5, physicalRow4, physicalRow3, physicalRow2, physicalRow1, physicalRow0],
    [physicalRow112, physicalRow111, physicalRow110, physicalRow109, physicalRow108, physicalRow107, physicalRow106, physicalRow105, physicalRow104, physicalRow103, physicalRow102, physicalRow101, physicalRow100, physicalRow99, physicalRow98, physicalRow97, physicalRow96]⟩
-- END GENERATED ORDINAL DATA

def dataValid : Bool := Id.run do
  let d := saved
  if d.rows.length != 96 || (d.rows.filter (fun r => r.weight>0)).length != 96 ||
      d.joined.length != 17 || (d.joined.filter (fun r => r.weight>0)).length != 17 then return false
  if !d.rows.all (fun r => r.menus.size==21 && r.menus.all (fun v => !v.isEmpty)) then
    return false
  if !d.joined.all (fun r => r.u≤80 && r.menus.size==21 &&
      r.menus.all (fun v => !v.isEmpty)) then return false
  if (d.rows.map (·.weight)).sum + (d.joined.map (·.weight)).sum != mass then
    return false
  return true

def rawRows (d : Data) (i j : Nat) : List Rectangle.Row := Id.run do
  let h := if i>0 then j-1 else if 1≤j && j≤15 then 0 else 20
  let g := if i==j && [5,10,16].contains i then i else h
  let observed := if h==g then [] else inspect i
  let mut rows := []
  for r in d.rows do
    if r.weight>0 then
      let vs := rowVectors r i j (if h==g then [h] else [h,g])
      let w := 80*r.weight
      let ps := vs.map fun v =>
        (w*v[0]!, w*(if h==g then v[0]! else v[1]!))
      rows := (observed.contains r.id,ps)::rows
  for (r,k) in d.joined.reverse.zipIdx do
    let ps := (joinedVectors r i j h g).map fun p => (r.weight*p.1,r.weight*p.2)
    rows := (observed.contains (1000+k), ps)::rows
  return rows


def rowTest (i j : Fin 21) : Bool :=
  Rectangle.excludes (width*den) (width*num) (certifiedRows i j)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem all_rows_pass : ∀ i j : Fin 21, i ≤ j → rowTest i j = true := by decide +kernel

/-- Every actual combination of one of the listed pure response vectors
in every row has at least one coordinate strictly above the cutoff. -/
theorem every_row_selection {i j : Fin 21} (ij : i ≤ j) {v}
    (hv : Rectangle.Reach ((certifiedRows i j).map Prod.snd) v) :
    width*num < v.1 ∨ width*num < v.2 :=
  Rectangle.excludes_sound (all_rows_pass i j ij) hv

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem data_valid : dataValid = true := by decide +kernel

#print axioms every_row_selection
end PairBound
