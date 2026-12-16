import SantaClaus.Gap.RankOps

/-! Natural-number operations on numbered gates, slots and their targets.
Index zero in a returned target is reserved for absent candidates. -/
noncomputable section
namespace SantaClaus.QueryNetwork
open Index

structure RowData where
  stages : ℕ
  base : ℕ
  hist : ℕ
  digits : ℕ
  claims : ℕ
  zeroH : ℕ
  zeroD : ℕ
  count : ℕ → ℕ
  accept : ℕ → ℕ
  response : ℕ → ℕ → ℕ → ℕ
  projection : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

namespace RowData
variable (R : RowData)

def offset (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, R.hist*(R.base*R.count j)
def ordinary := R.stages*R.hist + (R.offset R.stages + R.stages*(R.hist*R.digits))
def cut := R.stages*(R.hist*R.base)
def gates := R.cut + R.hist*R.digits
def goods := R.ordinary + (R.gates + R.digits*(R.digits*R.digits))

def rowCount (g : ℕ) : ℕ :=
  (if g < R.cut then R.count (g / (R.hist*R.base)) else R.claims) + 1

def block (h i : ℕ) := readDigit R.hist (R.base*(R.base*R.base)) h i

def copies (h : ℕ) := assemble R.digits R.base R.stages
  (fun i => R.block h i / (R.base*R.base))

def projections (h t k : ℕ) := assemble R.digits R.base R.stages (fun i =>
  let z := R.block h i % (R.base*R.base)
  R.projection i t k (z / R.base) (z % R.base))

def leafIndex (h t k : ℕ) : ℕ :=
  R.ordinary + (R.gates + ((R.projections h t k + R.digits*R.copies h) +
    R.digits*R.digits*t))

def choiceIndex (i h a k : ℕ) :=
  R.stages * R.hist + (R.offset i + ((k + R.count i * a) + R.base * R.count i * h))

def alternativeIndex (g k : ℕ) : ℕ :=
  if g < R.cut then
    let x := g % (R.hist*R.base)
    R.choiceIndex (g / (R.hist*R.base)) (x / R.base) (x % R.base) k + 1
  else if R.accept k = 1 then
    R.leafIndex ((g-R.cut) / R.digits) ((g-R.cut) % R.digits) k + 1
  else 0

def rowEntry (g k : ℕ) :=
  if k = 0 then R.ordinary + g + 1 else R.alternativeIndex g (k-1)

/-- Locate the first block whose right endpoint is strictly beyond x. -/
def locate (x : ℕ) : ℕ :=
  (List.range R.stages).findIdx (fun i => decide (x < R.offset (i+1)))

def nextState (i h : ℕ) :=
  if i+1 < R.stages then h + R.hist*(i+1)
  else R.stages*R.hist + (R.offset R.stages + (R.zeroD + R.digits*h))

def nextDigits (i h t : ℕ) :=
  if i+1 < R.stages then
    R.stages*R.hist + (R.offset R.stages + ((t + R.digits*h) + R.hist*R.digits*(i+1)))
  else R.ordinary + (R.cut + (t + R.digits*h))

def choiceNext (x z : ℕ) :=
  let i := R.locate x
  let w := x - R.offset i
  let q := w % (R.base * R.count i)
  let h := w / (R.base * R.count i)
  let a := q / R.count i
  let k := q % R.count i
  R.nextState i (overwrite R.hist (R.base*(R.base*R.base)) R.stages h i
    ((R.response i k z + R.base*z) + R.base*R.base*a))

def digitNext (x z : ℕ) :=
  let v := x % (R.hist*R.digits)
  let i := x / (R.hist*R.digits)
  R.nextDigits i (v / R.digits)
    (overwrite R.digits R.base R.stages (v % R.digits) i z)

def outgoingIndex (x z : ℕ) : ℕ :=
  if x < R.stages*R.hist then
    R.ordinary + ((z + R.base*(x % R.hist)) + R.hist*R.base*(x / R.hist))
  else
    let y := x - R.stages*R.hist
    if y < R.offset R.stages then R.choiceNext y z
    else R.digitNext (y - R.offset R.stages) z

def slotEntry (x j : ℕ) :=
  if j = 0 then (if x = R.zeroH then 0 else x+1) else R.outgoingIndex x (j-1) + 1

def mark {n : ℕ} (a : Option (Fin n)) := (IncidenceList.label a).length

variable {p : CodePair} {J s L : ℕ} (G : QueryNetwork p J s L)
variable (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383)

/-- The input data are local responses, projections and claim tests. -/
structure Fits : Prop where
  j : R.stages = J
  d : R.base = G.D
  h : R.hist = G.hsize
  t : R.digits = G.dsize
  k : R.claims = 16384 ^ (p.r * J)
  h0 : R.zeroH = (G.historyNumbers e u 0).val
  t0 : R.zeroD = (G.digitNumbers e u 0).val
  cnt : ∀ i : Fin J, R.count i = G.count i
  accept : ∀ k : Fin (16384 ^ (p.r*J)), R.accept k.val = 1 ↔
    (∀ i, (G.claimNumbers e).symm k i ∈ p.W) ∧ (∑ i, (G.claimNumbers e).symm k i) = 0
  response : ∀ (i : Fin J) (k : Fin (G.count i)) z,
    R.response i k (G.tokenNumbers e u z) =
      (G.tokenNumbers e u (recordY (G.localX i k) z)).val
  projection : ∀ (i : Fin J) t (k : Fin (16384 ^ (p.r*J))) z y,
    R.projection i (G.digitNumbers e u t) k.val (G.tokenNumbers e u z) (G.tokenNumbers e u y) =
      (G.tokenNumbers e u (projectRecord (G.u (G.tag t) i) (G.v (G.tag t) i)
        ((G.claimNumbers e).symm k i) z y)).val

theorem pair_div {α β : Type} {m n : ℕ} (a : α ≃ Fin m) (b : β ≃ Fin n) (x : α) (y : β) :
    (Index.pair a b (x,y)).val / n = (a x).val := by
  exact congrArg (fun z : Fin m × Fin n => z.1.val)
    (finProdFinEquiv.symm_apply_apply (a x,b y))

theorem pair_mod {α β : Type} {m n : ℕ} (a : α ≃ Fin m) (b : β ≃ Fin n) (x : α) (y : β) :
    (Index.pair a b (x,y)).val % n = (b y).val := by
  exact congrArg (fun z : Fin m × Fin n => z.2.val)
    (finProdFinEquiv.symm_apply_apply (a x,b y))

variable {R G e u}

theorem offset_exact (h : Fits R G e u) (i : ℕ) (hi : i ≤ J) :
    R.offset i = ∑ j : Fin i, G.hsize*(G.D*G.count (Fin.castLE hi j)) := by
  rw [offset, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hj := h.cnt (Fin.castLE hi j)
  rw [h.h,h.d]
  exact congrArg (fun n => G.hsize*(G.D*n)) hj

-- uses: offset_exact
theorem size_exact (h : Fits R G e u) :
    R.ordinary = G.osize ∧ R.gates = G.gsize ∧ R.goods = G.vsize := by
  have ho : R.ordinary = G.osize := by
    rw [ordinary, h.j, h.h, h.t, offset_exact h J le_rfl]
    rfl
  have hg : R.gates = G.gsize := by
    rw [gates, cut, h.j, h.h, h.t, h.d]
    rfl
  exact ⟨ho,hg,by rw [goods,ho,hg,h.t]; rfl⟩

-- uses: readDigit_exact
theorem block_exact (h : Fits R G e u) (x : G.History) (i : Fin J) :
    R.block (G.historyNumbers e u x) i =
      (Index.pair (G.tokenNumbers e u)
        (Index.pair (G.tokenNumbers e u) (G.tokenNumbers e u)) (x i)).val := by
  rw [block, h.h, h.d]
  exact readDigit_exact (Index.pair (G.tokenNumbers e u)
    (Index.pair (G.tokenNumbers e u) (G.tokenNumbers e u))) le_rfl x i

-- uses: assemble_exact block_exact pair_div pair_mod
theorem leaves_exact (h : Fits R G e u) (x : G.History) (t : G.Digits)
    (k : Fin (16384 ^ (p.r*J))) :
    R.copies (G.historyNumbers e u x) = (G.digitNumbers e u (fun i => (x i).1)).val ∧
    R.projections (G.historyNumbers e u x) (G.digitNumbers e u t) k =
      (G.digitNumbers e u (G.terminal x t ((G.claimNumbers e).symm k)).2.2).val := by
  constructor
  · rw [copies,h.j,h.t,h.d]
    apply assemble_exact (G.tokenNumbers e u) le_rfl
    intro i
    rw [block_exact h]
    exact pair_div (G.tokenNumbers e u)
      (Index.pair (G.tokenNumbers e u) (G.tokenNumbers e u)) (x i).1 (x i).2
  · rw [projections,h.j,h.t,h.d]
    apply assemble_exact (G.tokenNumbers e u) le_rfl
    intro i
    rw [block_exact h, pair_mod (G.tokenNumbers e u)
      (Index.pair (G.tokenNumbers e u) (G.tokenNumbers e u)) (x i).1 (x i).2]
    dsimp only
    rw [pair_div (G.tokenNumbers e u) (G.tokenNumbers e u) (x i).2.1 (x i).2.2,
        pair_mod (G.tokenNumbers e u) (G.tokenNumbers e u) (x i).2.1 (x i).2.2]
    exact h.projection i t k _ _

set_option maxHeartbeats 1500000 in
-- uses: size_exact leaves_exact offset_exact block_rank pair_div pair_mod
theorem gate_exact (h : Fits R G e u) (g : G.Gate) :
    R.rowCount (G.gateNumbers e u g) = G.targetCount g + 1 ∧
    ∀ k : Fin (G.targetCount g),
      R.alternativeIndex (G.gateNumbers e u g) k =
        mark ((G.targetAt (G.claimNumbers e) g k).map (G.vertexNumbers e u)) := by
  have hcut : R.cut = J*(G.hsize*G.D) := by rw [cut,h.j,h.h,h.d]
  rcases g with ⟨i,x,a⟩ | ⟨x,t⟩
  · let q := Index.pair (G.historyNumbers e u) (G.tokenNumbers e u)
    let b := Index.pair (Equiv.refl (Fin J)) q
    have hj : (G.gateNumbers e u (.inl (i,x,a))).val = (b (i,x,a)).val := rfl
    have hl : (b (i,x,a)).val < R.cut := hcut.symm ▸ (b (i,x,a)).isLt
    have hi := pair_div (Equiv.refl (Fin J)) q i (x,a)
    have hw := pair_mod (Equiv.refl (Fin J)) q i (x,a)
    constructor
    · rw [rowCount,hj,ite_eq_left hl,h.h,h.d,hi,Equiv.refl_apply,h.cnt]
      rfl
    · intro k
      rw [alternativeIndex,hj,ite_eq_left hl,h.h,h.d,hi,hw,Equiv.refl_apply]
      dsimp only
      rw [pair_div (G.historyNumbers e u) (G.tokenNumbers e u) x a,
          pair_mod (G.historyNumbers e u) (G.tokenNumbers e u) x a]
      rw [choiceIndex,h.j,h.h,h.d,h.cnt,offset_exact h i i.isLt.le]
      simp only [targetAt, Option.map_some, mark, IncidenceList.label, List.length_replicate]
      let labels := fun j : Fin J => Index.pair (G.historyNumbers e u)
        (Index.pair (G.tokenNumbers e u) (Equiv.refl (Fin (G.count j))))
      exact congrArg (fun n : ℕ => J*G.hsize+n+1)
        (Index.block_rank labels i (x,a,k)).symm
  · let q := Index.pair (G.historyNumbers e u) (G.digitNumbers e u)
    have hj : (G.gateNumbers e u (.inr (x,t))).val = R.cut + (q (x,t)).val := by
      rw [hcut]
      rfl
    have hl : ¬R.cut + (q (x,t)).val < R.cut := by omega
    constructor
    · rw [rowCount,hj,ite_eq_right hl,h.k]
      rfl
    · intro k
      rw [alternativeIndex,hj,ite_eq_right hl,Nat.add_sub_cancel_left,h.t,
        pair_div (G.historyNumbers e u) (G.digitNumbers e u) x t,
        pair_mod (G.historyNumbers e u) (G.digitNumbers e u) x t]
      have ha := h.accept k
      by_cases hk : R.accept k.val = 1
      · rw [ite_eq_left hk,leafIndex, (size_exact h).1, (size_exact h).2.1, h.t,
          (leaves_exact h x t k).1, (leaves_exact h x t k).2]
        simp only [targetAt, ite_eq_left (ha.mp hk), Option.map_some, mark,
          IncidenceList.label, List.length_replicate]
        rfl
      · rw [ite_eq_right hk]
        simp only [targetAt, ite_eq_right (mt ha.mpr hk), Option.map_none, mark,
          IncidenceList.label, List.length_nil]

variable [NeZero J]

set_option maxHeartbeats 1900000 in
-- uses: gate_exact size_exact
theorem row_exact (h : Fits R G e u) (hd : 1 < G.D)
    (j : Fin (G.numbering e u).N) :
    let t := G.indexTargets e u hd
    R.rowCount j = t.count j ∧ ∀ k : Fin (t.count j), R.rowEntry j k = mark (t.aim j k) := by
  let g := (G.gateNumbers e u).symm j
  have he : G.gateNumbers e u g = j := Equiv.apply_symm_apply _ _
  have a := gate_exact h g
  rw [he] at a
  refine ⟨a.1,?_⟩
  intro k
  change Fin (G.targetCount g + 1) at k
  cases k using Fin.cases with
  | zero =>
    change R.rowEntry j 0 =
      mark (some ((G.numbering e u).good (.inr (.inl g))))
    rw [rowEntry,ite_eq_left rfl,(size_exact h).1]
    simp only [mark, IncidenceList.label, List.length_replicate]
    change G.osize + j.val + 1 = G.osize + (G.gateNumbers e u g).val + 1
    rw [he]
  | succ k =>
    change R.rowEntry j (k.val+1) =
      mark ((G.targetAt (G.claimNumbers e) g k).map (G.numbering e u).good)
    rw [rowEntry,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,a.2 k]
    cases G.targetAt (G.claimNumbers e) g k <;> rfl

omit [NeZero J] in
theorem locate_exact (h : Fits R G e u) (i : Fin J) (x : ℕ)
    (hx : x < G.hsize*(G.D*G.count i)) :
    R.locate (R.offset i + x) = i.val := by
  unfold locate
  apply (List.findIdx_eq (by simp [h.j])).mpr
  constructor
  · rw [List.getElem_range, decide_eq_true_eq, offset, offset, Finset.sum_range_succ]
    exact Nat.add_lt_add_left (by rw [h.h, h.d, h.cnt]; exact hx) _
  · intro l hl
    rw [List.getElem_range, decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono hl)) (Nat.le_add_right _ _))

-- uses: offset_exact
theorem state_exact (h : Fits R G e u) (i : Fin J) (x : G.History) :
    R.nextState i (G.historyNumbers e u x) = (G.vertexNumbers e u (G.state (i.val+1) x)).val := by
  rw [nextState,h.j,h.h,h.t,h.t0,offset_exact h J le_rfl,state]
  by_cases hi : i.val+1 < J
  · rw [ite_eq_left hi,dite_eq_left hi]
    rfl
  · rw [ite_eq_right hi,dite_eq_right hi]
    rfl

omit [NeZero J] in
-- uses: size_exact offset_exact
theorem branch_exact (h : Fits R G e u) (i : Fin J) (x : G.History) (t : G.Digits) :
    R.nextDigits i (G.historyNumbers e u x) (G.digitNumbers e u t) =
      (G.vertexNumbers e u (G.branch (i.val+1) x t)).val := by
  rw [nextDigits,h.j,h.h,h.t,offset_exact h J le_rfl, (size_exact h).1,
    cut,h.j,h.h,h.d,branch]
  by_cases hi : i.val+1 < J
  · rw [ite_eq_left hi,dite_eq_left hi]
    rfl
  · rw [ite_eq_right hi,dite_eq_right hi]
    rfl

set_option maxHeartbeats 1900000 in
-- uses: size_exact offset_exact locate_exact overwrite_exact pair_div pair_mod state_exact branch_exact
theorem outgoing_exact (h : Fits R G e u) (o : G.Station) (z : G.Token) :
    R.outgoingIndex (G.stationNumbers e u o) (G.tokenNumbers e u z) =
      (G.vertexNumbers e u (G.outgoing o z)).val := by
  let idJ := Equiv.refl (Fin J)
  let H := G.historyNumbers e u
  let T := G.digitNumbers e u
  let B := G.tokenNumbers e u
  rcases o with ⟨i,x⟩ | ⟨i,x,a,k⟩ | ⟨i,x,t⟩
  · have hi : (G.stationNumbers e u (.inl (i,x))).val =
        (Index.pair idJ H (i,x)).val := rfl
    rw [outgoingIndex,hi,h.j,h.h,ite_eq_left (Index.pair idJ H (i,x)).isLt,
      pair_div idJ H i x,pair_mod idJ H i x,(size_exact h).1,h.d]
    rfl
  · let labels := fun j : Fin J => Index.pair H (Index.pair B (Equiv.refl (Fin (G.count j))))
    let q := (labels i (x,a,k)).val
    have he : (Index.blocks labels ⟨i,x,a,k⟩).val = R.offset i + q := by
      rw [offset_exact h i i.isLt.le]
      exact Index.block_rank labels i (x,a,k)
    have hi : (G.stationNumbers e u (.inr (.inl ⟨i,x,a,k⟩))).val =
        J*G.hsize + (R.offset i + q) := congrArg (J*G.hsize + ·) he
    have hq : R.offset i + q < R.offset J := by
      rw [← he,offset_exact h J le_rfl]
      exact (Index.blocks labels ⟨i,x,a,k⟩).isLt
    rw [outgoingIndex,hi,h.j,h.h,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))]
    dsimp only
    rw [Nat.add_sub_cancel_left,ite_eq_left hq,choiceNext]
    rw [locate_exact h i q (labels i (x,a,k)).isLt,Nat.add_sub_cancel_left,h.cnt,h.d,h.h,h.j]
    let K := Equiv.refl (Fin (G.count i))
    rw [pair_div H (Index.pair B K) x (a,k), pair_mod H (Index.pair B K) x (a,k),
      pair_div B K a k,pair_mod B K a k,Equiv.refl_apply,h.response i k z]
    have hnew := overwrite_exact (Index.pair B (Index.pair B B)) le_rfl x i
      (a,z,recordY (G.localX i k) z)
    exact (congrArg (R.nextState i.val) hnew).trans (state_exact h i _)
  · let q := Index.pair idJ (Index.pair H T)
    have hi : (G.stationNumbers e u (.inr (.inr (i,x,t)))).val =
        J*G.hsize + (R.offset J + (q (i,x,t)).val) := by
      rw [offset_exact h J le_rfl]
      rfl
    rw [outgoingIndex,hi,h.j,h.h,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))]
    dsimp only
    rw [Nat.add_sub_cancel_left,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,digitNext]
    rw [h.h,h.t,h.j,h.d,pair_div idJ (Index.pair H T) i (x,t),
      pair_mod idJ (Index.pair H T) i (x,t),pair_div H T x t,pair_mod H T x t]
    exact (congrArg (R.nextDigits i.val (H x).val) (overwrite_exact B le_rfl t i z)).trans
      (branch_exact h i _ _)

-- uses: targetGift outgoing_exact
theorem slot_exact (h : Fits R G e u) (hd : 1 < G.D)
    (i : Fin (G.numbering e u).O) (d : Fin (G.D+1)) :
    R.slotEntry i d = mark ((G.table (G.numbering e u) hd).gift (i,d)) := by
  rw [targetGift]
  cases d using Fin.cases with
  | zero =>
    rw [Fin.cases_zero,slotEntry,Fin.val_zero,ite_eq_left rfl]
    have hi : i.val = R.zeroH ↔ i = (G.numbering e u).ord (.inl (0,0)) := by
      rw [h.h0,Fin.ext_iff]
      rfl
    by_cases he : i.val = R.zeroH
    · rw [ite_eq_left he,ite_eq_left (hi.mp he)]
      rfl
    · rw [ite_eq_right he,ite_eq_right (mt hi.mpr he)]
      simp only [mark,IncidenceList.label,List.length_replicate]
      change i.val + 1 = ((G.numbering e u).ord ((G.numbering e u).ord.symm i)).val + 1
      rw [Equiv.apply_symm_apply]
  | succ d =>
    rw [Fin.cases_succ,slotEntry,Fin.val_succ,ite_eq_right (Nat.succ_ne_zero _),
      Nat.add_sub_cancel]
    have ho := outgoing_exact h ((G.stationNumbers e u).symm i) ((G.tokenNumbers e u).symm d)
    rw [(G.stationNumbers e u).apply_symm_apply i, (G.tokenNumbers e u).apply_symm_apply d] at ho
    simp only [mark,IncidenceList.label,List.length_replicate]
    exact congrArg Nat.succ ho

end RowData
end SantaClaus.QueryNetwork
