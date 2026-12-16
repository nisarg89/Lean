import SantaClaus.Hardness.ListCells
import SantaClaus.Hardness.LocalProgram
import Algorithms.SC.Unary

/-! Addresses for the choice bits, partial totals and carries. Only the
bits of the current support are enumerated in a local assignment. -/
noncomputable section
namespace SantaClaus.CellNames
open Complexity LocalProgram ListCells Finset

def name (a : Wire) := Nat.pair (Nat.pair a.1 a.2.1) (Nat.pair a.2.2.1 a.2.2.2)

def bound (t s q n : ℕ) := name (3,t+1,s+t+2,q+n+1)

def spot (n z i j u : ℕ) := ∃ b < n, name (z,i,j,b) = u

def present (s q n i j u : ℕ) :=
  (∃ r < s, spot q 0 i r u) ∨ spot (n+1) 1 i j u ∨
    spot (n+1) 1 (i+1) j u ∨ spot (n+1) 2 i j u ∨ spot (n+1) 2 i (j+1) u

def read (a : Word) (n z i j y : ℕ) :=
  cappedNat (vector n fun b => atBit a (name (z,i,j,b))) y

def assign (a : Word) (x : Wire) := atBit a (name x)


-- uses:
theorem name_inj : Function.Injective name := by
  rintro ⟨z,i,j,b⟩ ⟨z',i',j',b'⟩ h
  simp only [name,Nat.pair_eq_pair] at h
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h
  rfl

-- uses:
theorem name_lt {a b c d w x y z : ℕ} (ha : a < w) (hb : b < x) (hc : c < y) (hd : d < z) :
    name (a,b,c,d) < name (w,x,y,z) := by
  have step {i j k l : ℕ} (h : i < k) (h' : j < l) :
      Nat.pair i j < Nat.pair k l :=
    (Nat.pair_lt_pair_left _ h).trans (Nat.pair_lt_pair_right _ h')
  exact step (step ha hb) (step hc hd)

-- uses:
theorem present_iff (p : ListPlan) (i j u : ℕ) :
    present p.slots p.q p.chunk i j u ↔ ∃ x : support p i j, name x.val = u := by
  have he : (∃ x : support p i j, name x.val = u) ↔ u ∈ (support p i j).image name := by
    rw [mem_image]
    exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩, fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
  rw [he]
  simp only [support,point,image_union,image_image,mem_union]
  simp [mem_image,present,spot,Prod.exists,and_assoc,or_assoc]

-- uses: name_lt
theorem below (p : ListPlan) {i j u : ℕ} (hi : i < p.t) (hj : j < p.t)
    (h : present p.slots p.q p.chunk i j u) : u < bound p.t p.slots p.q p.chunk := by
  unfold bound
  rcases h with ⟨r,hr,b,hb,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩ |
    ⟨b,hb,rfl⟩ <;> exact name_lt (by omega) (by omega) (by omega) (by omega)

-- uses: present_iff below
theorem present_spec (p : ListPlan) {i j : ℕ} (hi : i < p.t) (hj : j < p.t) (u : ℕ) :
    u < bound p.t p.slots p.q p.chunk ∧ present p.slots p.q p.chunk i j u ↔
      ∃ x : support p i j, name x.val = u := by
  rw [← present_iff]
  exact ⟨And.right,fun h => ⟨below p hi hj h,h⟩⟩

-- uses: Enumeration.code_lt
theorem read_eq (a : Word) (n z i j y : ℕ) (h : 2^n ≤ y) :
    read a n z i j y = number n (fun b => assign a (z,i,j,b)) := by
  have he : number n (fun b => assign a (z,i,j,b)) < 2^n :=
    Enumeration.code_lt (Equiv.refl (Fin n)) _
  exact min_eq_left (he.le.trans h)

-- uses: ListPlan.Valid.padding
theorem caps {p : ListPlan} (h : p.Valid) {y : ℕ} (hy : 2^p.H ≤ y) :
    2^p.q ≤ y ∧ 2^(p.chunk+1) ≤ y ∧ p.base ≤ y := by
  obtain ⟨hi,hc,_⟩ := h.padding
  have hq := (Nat.le_mul_of_pos_left p.q (Nat.succ_pos (p.k/p.t))).trans hi
  have pow {m : ℕ} (hm : m ≤ p.H) := (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans hy
  exact ⟨pow hq,pow hc,pow ((Nat.le_succ _).trans hc)⟩

section
variable {a : Word → Word} {t s q n z i j b u y : Word → ℕ}

-- uses: unary_natPair
theorem name_fp (hz : UnaryFn z) (hi : UnaryFn i) (hj : UnaryFn j) (hb : UnaryFn b) :
    UnaryFn (fun w => name (z w,i w,j w,b w)) := by
  exact unary_natPair (unary_natPair hz hi) (unary_natPair hj hb)

-- uses: name_fp
theorem bound_fp (ht : UnaryFn t) (hs : UnaryFn s) (hq : UnaryFn q) (hn : UnaryFn n) :
    UnaryFn (fun w => bound (t w) (s w) (q w) (n w)) := by
  exact name_fp (UnaryFn.const 3) (ht.add (UnaryFn.const 1))
    ((hs.add ht).add (UnaryFn.const 2)) ((hq.add hn).add (UnaryFn.const 1))

-- uses: name_fp
theorem spot_fp (hn : UnaryFn n) (hz : UnaryFn z) (hi : UnaryFn i) (hj : UnaryFn j) (hu : UnaryFn u) :
    FPPred (fun w => spot (n w) (z w) (i w) (j w) (u w)) := by
  have test := FPPred.eq (name_fp hz.lift hi.lift hj.lift UnaryFn.index) hu.lift
  apply (FPPred.exists_lt hn test).of_iff
  intro w
  simp only [spot,pairFst_pair,pairSnd_pair,List.length_replicate]

-- uses: spot_fp
theorem present_fp (hs : UnaryFn s) (hq : UnaryFn q) (hn : UnaryFn n)
    (hi : UnaryFn i) (hj : UnaryFn j) (hu : UnaryFn u) :
    FPPred (fun w => present (s w) (q w) (n w) (i w) (j w) (u w)) := by
  have bit := spot_fp hq.lift (UnaryFn.const 0) hi.lift UnaryFn.index hu.lift
  have pick : FPPred (fun w => ∃ r < s w, spot (q w) 0 (i w) r (u w)) := by
    apply (FPPred.exists_lt hs bit).of_iff
    intro w
    simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  have k := hn.add (UnaryFn.const 1)
  exact pick.or ((spot_fp k (UnaryFn.const 1) hi hj hu).or
    ((spot_fp k (UnaryFn.const 1) (hi.add (UnaryFn.const 1)) hj hu).or
    ((spot_fp k (UnaryFn.const 2) hi hj hu).or
      (spot_fp k (UnaryFn.const 2) hi (hj.add (UnaryFn.const 1)) hu))))

-- uses: name_fp LocalProgram.vector_fp cappedNat_fp
theorem read_fp (ha : a ∈ FP) (hn : UnaryFn n) (hz : UnaryFn z)
    (hi : UnaryFn i) (hj : UnaryFn j) (hy : UnaryFn y) :
    UnaryFn (fun w => read (a w) (n w) (z w) (i w) (j w) (y w)) := by
  apply cappedNat_fp _ hy
  apply vector_fp (f := fun w b => atBit (a w) (name (z w,i w,j w,b))) hn
  exact FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP ha)
    (name_fp hz.lift hi.lift hj.lift UnaryFn.index)

end
end SantaClaus.CellNames
