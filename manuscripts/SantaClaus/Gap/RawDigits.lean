import SantaClaus.Gap.RawFields
import SantaClaus.Gap.RankOps
import Algorithms.SC.SeriesFP

/-! Read seed and claim coordinates by the mixed-radix numbering and form
a new seed index from its individual entries. -/
noncomputable section
namespace SantaClaus.QueryNetwork.RawFields
open Complexity Index FFE

set_option exponentiation.threshold 16384

variable (r : RawFields) (e : Alphabet) (u : CodeFieldˣ ≃ Fin 16383)

def scalar (x : ℕ) := e.symm ⟨x % 16384, Nat.mod_lt _ (by decide)⟩
def unitCode (x : ℕ) : CodeField := (u.symm ⟨x % 16383, Nat.mod_lt _ (by decide)⟩).val

def rowBase := min (16384 ^ r.width) r.cap
def groupBase := min (r.rowBase ^ 4) r.cap
def unitBase := min (r.groupBase ^ 16383) r.cap
def tokenBase := min (r.unitBase ^ r.length) r.cap
def claimBase := min (16384 ^ r.length) r.cap
def claimCount := min (16384 ^ (r.length * r.stages)) r.cap

def seed (x t b i j : ℕ) : CodeField :=
  let v := readDigit r.cap r.unitBase x t
  let w := readDigit r.cap r.groupBase v b
  let y := readDigit r.cap r.rowBase w i
  scalar e (readDigit r.cap 16384 y j)

def claim (x i t : ℕ) : CodeField :=
  let v := readDigit r.cap r.claimBase x i
  scalar e (readDigit r.cap 16384 v t)

def rankSeed (f : ℕ → ℕ → ℕ → ℕ → CodeField) : ℕ :=
  assemble r.cap r.unitBase r.length fun t =>
    assemble r.cap r.groupBase 16383 fun b =>
      assemble r.cap r.rowBase 4 fun i =>
        assemble r.cap 16384 r.width fun j => (e (f t b i j)).val

variable {r e u} {p : CodePair} {J s L : ℕ} {G : QueryNetwork p J s L}

theorem scalar_exact (e : Alphabet) (c : CodeField) : scalar e (e c) = c := by
  unfold scalar
  simp only [Nat.mod_eq_of_lt (e c).isLt, Fin.eta, Equiv.symm_apply_apply]

theorem unit_exact (u : CodeFieldˣ ≃ Fin 16383) (b : CodeFieldˣ) :
    unitCode u (u b) = b.val := by
  unfold unitCode
  simp only [Nat.mod_eq_of_lt (u b).isLt, Fin.eta, Equiv.symm_apply_apply]

structure Shape (r : RawFields) (G : QueryNetwork p J s L) : Prop where
  stages : r.stages = J
  width : r.width = s+1
  length : r.length = p.r
  cap : G.D^(4*J) ≤ r.cap

theorem Fits.shape (h : Fits r G e u) : Shape r G := ⟨h.stages,h.width,h.length,h.cap⟩

structure Sizes (r : RawFields) (G : QueryNetwork p J s L) : Prop where
  row : 16384^(s+1) ≤ r.cap
  group : (16384^(s+1))^4 ≤ r.cap
  units : ((16384^(s+1))^4)^16383 ≤ r.cap
  token : (((16384^(s+1))^4)^16383)^p.r ≤ r.cap
  single : 16384^p.r ≤ r.cap
  claims : 16384^(p.r*J) ≤ r.cap
  history : G.hsize ≤ r.cap
  digits : G.dsize ≤ r.cap

-- uses: tokenDigits tokenCount
theorem sizes [NeZero J] (h : Shape r G) (hd : 1 < G.D) : Sizes r G := by
  have hJ := NeZero.pos J
  have hr : 0 < p.r := by
    by_contra! hz
    rw [← G.tokenDigits,show p.r = 0 by omega,pow_zero] at hd
    omega
  have hp : 0 < G.D := lt_trans zero_lt_one hd
  have hD : G.D^J ≤ r.cap := (Nat.pow_le_pow_right hp (show J ≤ 4*J by omega)).trans h.cap
  have tok : (((16384^(s+1))^4)^16383)^p.r ≤ r.cap := by
    rw [G.tokenDigits]
    exact (Nat.le_self_pow hJ.ne' _).trans hD
  have units := (Nat.le_self_pow hr.ne' _).trans tok
  have group := (Nat.le_self_pow (by decide : 16383 ≠ 0) _).trans units
  have row := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans group
  have claim : 16384^p.r ≤ G.D := by
    rw [G.tokenCount]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨row, group, units, tok, claim.trans ((Nat.le_self_pow hJ.ne' _).trans hD),
    ?_, ?_, hD⟩
  · rw [pow_mul]
    exact (Nat.pow_le_pow_left claim J).trans hD
  · change (G.D * (G.D*G.D))^J ≤ r.cap
    rw [show G.D*(G.D*G.D) = G.D^3 by ring, ← pow_mul]
    exact (Nat.pow_le_pow_right hp (show 3*J ≤ 4*J by omega)).trans h.cap

-- uses: sizes tokenDigits
theorem bases [NeZero J] (h : Shape r G) (hd : 1 < G.D) :
    r.rowBase = 16384^(s+1) ∧ r.groupBase = (16384^(s+1))^4 ∧
    r.unitBase = ((16384^(s+1))^4)^16383 ∧ r.tokenBase = G.D ∧
    r.claimBase = 16384^p.r ∧ r.claimCount = 16384^(p.r*J) := by
  have d := sizes h hd
  have r₁ : r.rowBase = 16384^(s+1) := by rw [rowBase, h.width,min_eq_left d.row]
  have r₂ : r.groupBase = (16384^(s+1))^4 := by rw [groupBase,r₁,min_eq_left d.group]
  have r₃ : r.unitBase = ((16384^(s+1))^4)^16383 := by rw [unitBase,r₂,min_eq_left d.units]
  refine ⟨r₁,r₂,r₃,?_,?_,?_⟩
  · rw [tokenBase,r₃,h.length,min_eq_left d.token,G.tokenDigits]
  · rw [claimBase,h.length,min_eq_left d.single]
  · rw [claimCount,h.length,h.stages,min_eq_left d.claims]

-- uses: sizes bases scalar_exact readDigit_exact
theorem seed_exact [NeZero J] (e : Alphabet) (u : CodeFieldˣ ≃ Fin 16383)
    (h : Shape r G) (hd : 1 < G.D) (x : G.Token)
    (t : Fin p.r) (b : CodeFieldˣ) (i : Fin 4) (j : Fin (s+1)) :
    r.seed e (G.tokenNumbers e u x) t (u b) i j = x t b i j := by
  have d := sizes h hd
  obtain ⟨a₁,a₂,a₃,_,_,_⟩ := bases h hd
  let row := Index.func (Equiv.refl (Fin (s+1))) e
  let group := Index.func (Equiv.refl (Fin 4)) row
  let unit := Index.func u group
  have hb := readDigit_exact group d.units (fun q => x t (u.symm q)) (u b)
  rw [Equiv.symm_apply_apply] at hb
  rw [seed,a₁,a₂,a₃]
  have h₁ : readDigit r.cap (((16384^(s+1))^4)^16383) (G.tokenNumbers e u x) t =
      (unit (x t)).val := readDigit_exact unit d.token x t
  have h₂ : readDigit r.cap ((16384^(s+1))^4) (unit (x t)) (u b) =
      (group (x t b)).val := hb
  have h₃ : readDigit r.cap (16384^(s+1)) (group (x t b)) i =
      (row (x t b i)).val := readDigit_exact row d.group (x t b) i
  have h₄ : readDigit r.cap 16384 (row (x t b i)) j = (e (x t b i j)).val :=
    readDigit_exact e d.row (x t b i) j
  rw [h₁,h₂,h₃,h₄,scalar_exact]

-- uses: sizes bases scalar_exact readDigit_exact
theorem claim_exact [NeZero J] (h : Fits r G e u) (hd : 1 < G.D)
    (x : Fin J → Symbols p.r) (i : Fin J) (t : Fin p.r) :
    r.claim e (G.claimNumbers e x) i t = x i t := by
  have d := sizes h.shape hd
  have base := (bases h.shape hd).2.2.2.2.1
  let a := Index.func (Equiv.refl (Fin p.r)) e
  rw [claim,base]
  have hc : (16384^p.r)^J ≤ r.cap := by rw [← pow_mul]; exact d.claims
  erw [readDigit_exact a hc x i,readDigit_exact e d.single (x i) t,scalar_exact]

-- uses: sizes bases assemble_exact
theorem rankSeed_exact [NeZero J] (h : Fits r G e u) (hd : 1 < G.D)
    (x : G.Token) (f : ℕ → ℕ → ℕ → ℕ → CodeField)
    (hf : ∀ t b i j, f (Fin.val t) (u b) (Fin.val i) (Fin.val j) = x t b i j) :
    r.rankSeed e f = (G.tokenNumbers e u x).val := by
  have d := sizes h.shape hd
  obtain ⟨a₁,a₂,a₃,_,_,_⟩ := bases h.shape hd
  let row := Index.func (Equiv.refl (Fin (s+1))) e
  let group := Index.func (Equiv.refl (Fin 4)) row
  let unit := Index.func u group
  rw [rankSeed,a₁,a₂,a₃,h.width,h.length]
  apply assemble_exact unit d.token x
  intro t
  apply assemble_exact group d.units (fun q => x t (u.symm q))
  intro b
  apply assemble_exact row d.group (x t (u.symm b))
  intro i
  apply assemble_exact e d.row (x t (u.symm b) i)
  intro j
  simpa only [Equiv.apply_symm_apply] using
    congrArg (fun c => (e c).val) (hf t (u.symm b) i j)

variable {d : Word → RawFields} {x t b i j : Word → ℕ}

theorem scalar_fp (e : Alphabet) (hx : UnaryFn x) : ScalarFP e (fun w => scalar e (x w)) := by
  apply (hx.mod (UnaryFn.const 16384)).of_eq
  intro w
  simp only [scalar,Equiv.apply_symm_apply]

-- uses: scalar_fp FFE.ScalarFP.binary
theorem unit_fp (e : Alphabet) (u : CodeFieldˣ ≃ Fin 16383) (hb : UnaryFn b) :
    ScalarFP e (fun w => unitCode u (b w)) := by
  have v := scalar_fp e (hb.mod (UnaryFn.const 16383))
  have h := ScalarFP.binary (fun a _ => unitCode u (e a).val) v v
  unfold ScalarFP at *
  apply h.of_eq
  intro w
  simp only [scalar,Equiv.apply_symm_apply]
  rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt (b w) (by decide : 0 < 16383))
    (by decide : 16383 < 16384))]
  simp only [unitCode,Nat.mod_mod]

structure ShapeFP (d : Word → RawFields) : Prop where
  stages : UnaryFn (fun w => (d w).stages)
  width : UnaryFn (fun w => (d w).width)
  length : UnaryFn (fun w => (d w).length)
  cap : UnaryFn (fun w => (d w).cap)

theorem Computable.shape (h : Computable e d) : ShapeFP d :=
  ⟨h.stages,h.width,h.length,h.cap⟩

namespace ShapeFP
variable (h : ShapeFP d) {z : Word → Word} (hz : z ∈ FP)
include h hz

theorem bases_fp :
    UnaryFn (fun w => (d (z w)).rowBase) ∧ UnaryFn (fun w => (d (z w)).groupBase) ∧
    UnaryFn (fun w => (d (z w)).unitBase) ∧ UnaryFn (fun w => (d (z w)).tokenBase) ∧
    UnaryFn (fun w => (d (z w)).claimBase) ∧ UnaryFn (fun w => (d (z w)).claimCount) := by
  have a := h.cap.comp hz
  have b := UnaryFn.const 16384
  have n := h.length.comp hz
  have row := b.powMin (h.width.comp hz) a
  have group := row.powMin (UnaryFn.const 4) a
  have units := group.powMin (UnaryFn.const 16383) a
  exact ⟨row,group,units,units.powMin n a,b.powMin n a,
    b.powMin (n.mul (h.stages.comp hz)) a⟩

-- uses: bases_fp scalar_fp readDigit_fp
theorem seed_fp (e : Alphabet) (hx : UnaryFn x) (ht : UnaryFn t) (hb : UnaryFn b)
    (hi : UnaryFn i) (hj : UnaryFn j) :
    ScalarFP e (fun w => (d (z w)).seed e (x w) (t w) (b w) (i w) (j w)) := by
  obtain ⟨a,y,v,_,_,_⟩ := h.bases_fp hz
  have c := h.cap.comp hz
  have p := readDigit_fp c v hx ht
  have q := readDigit_fp c y p hb
  exact scalar_fp e (readDigit_fp c (UnaryFn.const 16384) (readDigit_fp c a q hi) hj)

-- uses: bases_fp scalar_fp readDigit_fp
theorem claim_fp (e : Alphabet) (hx : UnaryFn x) (hi : UnaryFn i) (ht : UnaryFn t) :
    ScalarFP e (fun w => (d (z w)).claim e (x w) (i w) (t w)) := by
  have c := h.cap.comp hz
  have a := (h.bases_fp hz).2.2.2.2.1
  exact scalar_fp e (readDigit_fp c (UnaryFn.const 16384) (readDigit_fp c a hx hi) ht)

-- uses: assemble_fp bases_fp
theorem rankSeed_fp (e : Alphabet) {f : Word → ℕ → ℕ → ℕ → ℕ → CodeField}
    (hf : ∀ {q : Word → Word} {t b i j : Word → ℕ}, q ∈ FP →
      UnaryFn t → UnaryFn b → UnaryFn i → UnaryFn j →
      ScalarFP e (fun w => f (q w) (t w) (b w) (i w) (j w))) :
    UnaryFn (fun w => (d (z w)).rankSeed e (f w)) := by
  have c := h.cap.comp hz
  obtain ⟨a,b,v,_,_,_⟩ := h.bases_fp hz
  have q := Cobham.fstBlock_mem_FP
  have q₂ := mem_FP_comp q q
  have q₄ := mem_FP_comp q₂ q₂
  unfold rankSeed
  apply assemble_fp c v (h.length.comp hz)
  apply assemble_fp c.lift b.lift (UnaryFn.const 16383)
  apply assemble_fp c.lift.lift a.lift.lift (UnaryFn.const 4)
  apply assemble_fp c.lift.lift.lift (UnaryFn.const 16384) (h.width.comp hz).lift.lift.lift
  exact hf q₄ UnaryFn.index.lift.lift.lift UnaryFn.index.lift.lift
    UnaryFn.index.lift UnaryFn.index

end ShapeFP
end SantaClaus.QueryNetwork.RawFields
