import SantaClaus.Gap.MatrixPlan
import SantaClaus.Gap.RawDigits
import Algorithms.SC.CodeReader

/-! Direct field access for query rows and the local matrix. -/
noncomputable section
namespace SantaClaus.MatrixPlan

open QueryNetwork FFE

variable (A : MatrixPlan) (c : CodeData) (cap : ℕ)

def sizesOnly : RawFields where
  stages := A.J
  width := A.d + 2
  length := c.r
  rows := c.l
  cap := cap
  count := A.count
  right := c.right
  localX := 0
  u := 0
  v := 0

def padded (first : CodeField) (j : ℕ) (f : ℕ → CodeField) :=
  if j = 0 then first else if j < A.d+1 then f (j-1) else 0

def localEntry (i a t j l : ℕ) :=
  A.padded 0 j fun y => A.padded 0 l fun z =>
    c.encode (A.cell i a (A.row i y) (A.col i z)) t

variable (e : Alphabet) (u : CodeFieldˣ ≃ Fin 16383)

def readCoeff (tag side g k : ℕ) :=
  let r := A.sizesOnly c cap
  let z := Index.readDigit cap r.tokenBase tag (g / (A.d+2))
  r.seed e z k (u 1) side (g % (A.d+2))

def queryEntry (axis : ℕ → ℕ → ℕ) (side : ℕ) (first : CodeField) (tag i t j : ℕ) :=
  A.padded first j fun y => c.encode (A.readCoeff c cap e u tag side (axis i y)) t

def raw : RawFields :=
  { A.sizesOnly c cap with
    localX := A.localEntry c
    u := A.queryEntry c cap e u A.row 0 0
    v := A.queryEntry c cap e u A.col 1 1 }

variable {A c cap} {p : CodePair}
  (ha : A.Correct) (hc : c.Fits p) (hp : p.Good)

private theorem pad_eq {f : ℕ → CodeField} {g : Symbols A.d}
    (h : ∀ j : Fin A.d, f j = g j) (b : CodeField) (i : Fin (A.d+2)) :
    A.padded b i f = SparseLayout.pad b g i := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun l => ?_) j) i
  · simp [padded,SparseLayout.pad]
  · simp [padded,SparseLayout.pad]
  · simp [padded,SparseLayout.pad,h l,l.isLt]

include hc in
private theorem local_eq (i : Fin A.J) (a : Fin (A.count i)) (t : Fin p.r)
    (j l : Fin (A.d+2)) :
    A.localEntry c i a t j l = (layout p ha).localMatrix i a t j l := by
  refine Fin.cases ?_ (fun b => Fin.lastCases ?_ (fun y => ?_) b) j
  · simp [localEntry,padded,SparseLayout.localMatrix]
  · simp [localEntry,padded,SparseLayout.localMatrix]
  · unfold localEntry
    rw [padded,ite_eq_right (by simp),ite_eq_left (by simpa using y.isLt)]
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.add_sub_cancel,SparseLayout.localMatrix,
      Matrix.of_apply,Fin.cons_succ,Fin.snoc_castSucc]
    apply pad_eq
    intro z
    exact hc.encode_eq t _ (fun b => A.cell i a (A.row i y) (A.col i z) b) (fun _ => rfl)

variable [NeZero A.J] (hcap : ((layout p ha).network hp).D^(4*A.J) ≤ cap)
    (hd : 1 < ((layout p ha).network hp).D)

include hc hcap hd in
private theorem read_eq (d : Fin A.J → Seed p.r (A.d+1)) (g : Fin A.P)
    (side : Fin 4) (k : Fin p.k) :
    A.readCoeff c cap e u (((layout p ha).network hp).digitNumbers e u d) side g k =
      QueryTag.coeff (p.rankBounds hp).1 ha.upper d side g k := by
  let G := (layout p ha).network hp
  let r := A.sizesOnly c cap
  have hs : r.Shape G := ⟨rfl,rfl,hc.length,hcap⟩
  let b := QueryTag.index ha.upper g
  have htoken : r.tokenBase = G.D := (RawFields.bases hs hd).2.2.2.1
  have he := Index.readDigit_exact (G.tokenNumbers e u) (RawFields.sizes hs hd).digits d b.1
  change r.seed e (Index.readDigit r.cap r.tokenBase (G.digitNumbers e u d)
    b.1.val) (Fin.castLE (p.rankBounds hp).1 k).val (u 1) side b.2.val = _
  rw [htoken]
  erw [he]
  exact RawFields.seed_exact e u hs hd (d b.1) (Fin.castLE (p.rankBounds hp).1 k) 1 side b.2

include hc hcap hd in
theorem rawFits :
    (A.raw c cap e u).Fits ((layout p ha).network hp) e u := by
  let G := (layout p ha).network hp
  have hs : (A.sizesOnly c cap).Shape G := ⟨rfl,rfl,hc.length,hcap⟩
  have hb := (Nat.pow_le_pow_right (by decide : 0 < 16384) (p.rankBounds hp).2).trans
    (RawFields.sizes hs hd).single
  refine ⟨rfl,rfl,hc.length,hc.rightRows,hcap,hb,fun _ => rfl,
    local_eq ha hc,?_,?_,hc.right⟩
  · intro d i t j
    change A.queryEntry c cap e u A.row 0 0 (G.digitNumbers e u d) i t j =
      SparseLayout.pad 0 (fun y => ((G.tag d).1 (ha.rows.coord i y)).val t) j
    apply pad_eq
    intro y
    let g := ha.rows.coord i y
    exact hc.encode_eq t _ (QueryTag.coeff (p.rankBounds hp).1 ha.upper d 0 g)
      (read_eq e u ha hc hp hcap hd d g 0)
  · intro d i t j
    change A.queryEntry c cap e u A.col 1 1 (G.digitNumbers e u d) i t j =
      SparseLayout.pad 1 (fun y => ((G.tag d).2 (ha.cols.coord i y)).val t) j
    apply pad_eq
    intro y
    let g := ha.cols.coord i y
    exact hc.encode_eq t _ (QueryTag.coeff (p.rankBounds hp).1 ha.upper d 1 g)
      (read_eq e u ha hc hp hcap hd d g 1)

end SantaClaus.MatrixPlan
