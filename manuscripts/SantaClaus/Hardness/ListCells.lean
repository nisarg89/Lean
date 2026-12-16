import SantaClaus.Hardness.SignedChunks
import SantaClaus.Hardness.ListPlan
import SantaClaus.Hardness.Enumeration

/-! Group a signed selection into t rows with a final target slot. One index
per original row is used across all the chunks of its group. -/
noncomputable section
namespace SantaClaus.ListCells
open Finset
open scoped Classical

abbrev Values := ℕ → ℕ → ℤ
abbrev Wire := ℕ × ℕ × ℕ × ℕ

def choices (p : ListPlan) (f : Values) (u : ℤ) : Prop :=
  ∃ a : ℕ → ℕ, (∀ i < p.k, a i < 2^p.q) ∧ ∑ i ∈ range p.k, f i (a i) = u

def grouped (p : ListPlan) (f : Values) (u : ℤ) (a : ℕ → ℕ → ℕ) (i r : ℕ) :=
  if r < p.slots then
    if i+p.t*r < p.k then f (i+p.t*r) (a i r) else 0
  else if i = 0 then -u else 0

def flat (p : ListPlan) (a : ℕ → ℕ → ℕ) (x : ℕ) := a (x%p.t) (x/p.t)

variable {t k m : ℕ} {p : ListPlan} {f : Values} {u : ℤ}


-- uses:
theorem interval (t m : ℕ) (v : ℕ → ℤ) :
    (∑ i ∈ range t, ∑ r ∈ range m, v (i+t*r)) = ∑ x ∈ range (t*m), v x := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]
    simp only [add_comm (t*m)]

-- uses: interval ListPlan.Valid.slots_bound
theorem grouped_sum (h : p.Valid) (f : Values) (u : ℤ) (a : ℕ → ℕ → ℕ) :
    SignedChunks.partialSum p.S (grouped p f u a) p.t =
      (∑ x ∈ range p.k, f x (flat p a x)) - u := by
  let v (x : ℕ) := if x < p.k then f x (flat p a x) else 0
  have he : ∑ x ∈ range (p.t*p.slots), v x = ∑ x ∈ range p.k, f x (flat p a x) := by
    calc
      _ = ∑ x ∈ range p.k, v x := (sum_subset (range_mono h.slots_bound.1.le)
        fun x _ hx => ite_eq_right (fun ht => hx (mem_range.mpr ht))).symm
      _ = _ := sum_congr rfl fun x hx => ite_eq_left (mem_range.mp hx)
  have hg (i) (hi : i ∈ range p.t) (r) (hr : r ∈ range p.slots) :
      grouped p f u a i r = v (i+p.t*r) := by
    simp only [grouped,mem_range.mp hr,↓reduceIte,v,flat,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ h.positive,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.div_eq_of_lt (mem_range.mp hi),zero_add]
  have hl : (∑ i ∈ range p.t, grouped p f u a i p.slots) = -u := by
    simp [grouped, Nat.ne_of_gt (show 0 < p.t from h.positive)]
  simp only [SignedChunks.partialSum,ListPlan.S,sum_range_succ,sum_add_distrib,hl]
  rw [← he,← interval, sub_eq_add_neg]
  exact congrArg (· + -u) (sum_congr rfl fun i hi => sum_congr rfl (hg i hi))

-- uses:
theorem entry_bound (hf : ∀ i < p.k, ∀ j < 2^p.q, (f i j).natAbs ≤ p.magnitude)
    (hu : u.natAbs ≤ p.magnitude) {a : ℕ → ℕ → ℕ} (ha : ∀ i j, a i j < 2^p.q)
    (i r : ℕ) : (grouped p f u a i r).natAbs ≤ p.magnitude := by
  unfold grouped
  split_ifs with hr hk h0
  · exact hf _ hk _ (ha i r)
  · simp
  · simpa only [Int.natAbs_neg] using hu
  · simp

def number (n : ℕ) (a : ℕ → Bool) :=
  Enumeration.code (Equiv.refl (Fin n)) (fun i => a i.val)

def bit (n x j : ℕ) := (Nat.toBitsLE n x)[j]?.getD false

def pick (p : ListPlan) (a : Wire → Bool) (i r : ℕ) :=
  number p.q (fun s => a (0,i,r,s))

def amount (p : ListPlan) (a : Wire → Bool) (z i j : ℕ) : ℤ :=
  (number (p.chunk+1) (fun s => a (z,i,j,s)) : ℤ) - p.base

def point (p : ListPlan) (x : ℕ) (i j : ℕ) : Finset Wire :=
  (range (p.chunk+1)).image (fun s => (x,i,j,s))

def support (p : ListPlan) (i j : ℕ) : Finset Wire :=
  ((range p.slots ×ˢ range p.q).image (fun z => (0,i,z.1,z.2))) ∪
    (point p 1 i j ∪ point p 1 (i+1) j ∪ point p 2 i j ∪ point p 2 i (j+1))

def check (p : ListPlan) (f : Values) (u : ℤ) (i j : ℕ) (a : Wire → Bool) :=
  SignedChunks.Cell p.t p.S p.base (grouped p f u (pick p a))
    (amount p a 1) (amount p a 2) i j

def witness (p : ListPlan) (a : ℕ → ℕ → ℕ) (d c : ℕ → ℕ → ℤ) : Wire → Bool
  | (0,i,r,s) => bit p.q (a i r) s
  | (1,i,j,s) => bit (p.chunk+1) (d i j + p.base).toNat s
  | (_,i,j,s) => bit (p.chunk+1) (c i j + p.base).toNat s

-- uses: Enumeration.code_decode
theorem number_bit {x : ℕ} (h : x < 2^m) : number m (bit m x) = x := by
  exact Enumeration.code_decode (Equiv.refl (Fin m)) h

-- uses: Enumeration.code_lt
theorem pick_lt (p : ListPlan) (a : Wire → Bool) (i r : ℕ) : pick p a i r < 2^p.q := by
  exact Enumeration.code_lt (Equiv.refl (Fin p.q)) _

-- uses:
theorem number_congr {a b : ℕ → Bool} (h : ∀ i < m, a i = b i) :
    number m a = number m b := by
  exact congrArg (Enumeration.code (Equiv.refl (Fin m)))
    (show (fun i : Fin m => a i.val) = fun i => b i.val from funext fun i => h _ i.isLt)

-- uses: number_bit
theorem amount_bit {x : ℤ} (hx : |x| < p.base) :
    (number (p.chunk+1) (bit (p.chunk+1) (x + p.base).toNat) : ℤ) - p.base = x := by
  rw [abs_lt] at hx
  have ht : (x+p.base).toNat < 2^(p.chunk+1) := by
    rw [pow_succ,← ListPlan.base]
    omega
  rw [number_bit ht]
  omega

-- uses: number_bit amount_bit
theorem witness_eq {a : ℕ → ℕ → ℕ} {d c : ℕ → ℕ → ℤ}
    (ha : ∀ i j, a i j < 2^p.q)
    (hd : ∀ i j, |d i j| < p.base) (hc : ∀ i j, |c i j| < p.base) :
    let w := witness p a d c
    pick p w = a ∧ amount p w 1 = d ∧ amount p w 2 = c := by
  refine ⟨?_,?_,?_⟩
  · funext i j
    exact number_bit (ha i j)
  · funext i j
    exact amount_bit (hd i j)
  · funext i j
    exact amount_bit (hc i j)

-- uses: ListPlan.Valid.ports
theorem support_size (h : p.Valid) (i j : ℕ) : 2*(support p i j).card ≤ p.H := by
  have point_bound (x a b : ℕ) : (point p x a b).card ≤ p.chunk+1 :=
    card_image_le.trans_eq (card_range _)
  let A := point p 1 i j
  let B := point p 1 (i+1) j
  let C := point p 2 i j
  let D := point p 2 i (j+1)
  have hw : (A ∪ B ∪ C ∪ D).card ≤ 4*(p.chunk+1) := by
    have ha : A.card ≤ p.chunk+1 := point_bound _ _ _
    have hb : B.card ≤ p.chunk+1 := point_bound _ _ _
    have hc : C.card ≤ p.chunk+1 := point_bound _ _ _
    have hd : D.card ≤ p.chunk+1 := point_bound _ _ _
    have h₁ := card_union_le A B
    have h₂ := card_union_le (A ∪ B) C
    have h₃ := card_union_le (A ∪ B ∪ C) D
    omega
  apply le_trans _ h.ports
  apply Nat.mul_le_mul_left
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans_eq (by rw [card_product,card_range,card_range]; rfl)) hw

-- uses: number_congr
theorem locality (p : ListPlan) (f : Values) (u : ℤ) (i j : ℕ) (a b : Wire → Bool)
    (h : ∀ x ∈ support p i j, a x = b x) : check p f u i j a ↔ check p f u i j b := by
  have hs (r : ℕ) (hr : r < p.slots) : pick p a i r = pick p b i r := by
    apply number_congr
    intro s hs
    exact h _ (mem_union_left _ (mem_image.mpr
      ⟨(r,s),mem_product.mpr ⟨mem_range.mpr hr,mem_range.mpr hs⟩,rfl⟩))
  have he : SignedChunks.row p.S p.base (grouped p f u (pick p a)) i j =
      SignedChunks.row p.S p.base (grouped p f u (pick p b)) i j := by
    apply sum_congr rfl
    intro r _
    by_cases hr : r < p.slots
    · simp only [grouped,hr,↓reduceIte,hs r hr]
    · simp only [grouped,hr,↓reduceIte]
  have ha (z r s : ℕ) (hp : point p z r s ⊆ support p i j) :
      amount p a z r s = amount p b z r s := by
    unfold amount
    congr 2
    exact number_congr (fun l hl => h _ (hp (mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)))
  unfold check SignedChunks.Cell
  rw [he,ha 1 i j,ha 1 (i+1) j,ha 2 i j,ha 2 i (j+1)] <;>
    intro x hx <;> simp only [support,mem_union] <;> tauto

def checks (p : ListPlan) (f : Values) (u : ℤ) : LocalChecks Wire (p.t*p.t) where
  support x := support p (x.val/p.t) (x.val%p.t)
  accept x := check p f u (x.val/p.t) (x.val%p.t)
  locality x := locality p f u (x.val/p.t) (x.val%p.t)

-- uses: locality
theorem check_sat (h : p.Valid) (f : Values) (u : ℤ) :
    (checks p f u).sat ↔ ∃ a, ∀ i < p.t, ∀ j < p.t, check p f u i j a := by
  unfold LocalChecks.sat
  refine exists_congr fun a => ⟨?_,?_⟩
  · intro ha i hi j hj
    have hx := ha (finProdFinEquiv (⟨i,hi⟩,⟨j,hj⟩))
    simpa only [checks,finProdFinEquiv_apply_val,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ h.positive,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,zero_add] using hx
  · intro ha x
    exact ha _ (Nat.div_lt_of_lt_mul x.isLt) _ (Nat.mod_lt _ h.positive)

-- uses: grouped_sum entry_bound check_sat witness_eq pick_lt ListPlan.Valid.cover ListPlan.base_gt SignedChunks.complete SignedChunks.sound SignedChunks.carry_bound SignedChunks.digit_bound
theorem checks_iff (h : p.Valid) (hf : ∀ i < p.k, ∀ j < 2^p.q, (f i j).natAbs ≤ p.magnitude)
    (hu : u.natAbs ≤ p.magnitude) : (checks p f u).sat ↔ choices p f u := by
  rw [check_sat h]
  constructor
  · rintro ⟨a,ha⟩
    have hv : ∀ i < p.t, ∀ r < p.S, (grouped p f u (pick p a) i r).natAbs < p.base^p.t :=
      fun i _ r _ => (entry_bound hf hu (pick_lt p a) i r).trans_lt h.cover.1
    have hs := SignedChunks.sound h.positive hv (d := amount p a 1) (c := amount p a 2) ha
    rw [grouped_sum h] at hs
    exact ⟨flat p (pick p a), fun _ _ => pick_lt p a _ _, sub_eq_zero.mp hs⟩
  · rintro ⟨a,ha,hs⟩
    let z i r := if i+p.t*r < p.k then a (i+p.t*r) else 0
    have hz (i r : ℕ) : z i r < 2^p.q := by
      unfold z
      split
      · exact ha _ ‹_›
      · positivity
    let v := grouped p f u z
    have hv : ∀ i < p.t, ∀ r < p.S, (v i r).natAbs ≤ p.magnitude :=
      fun i _ r _ => entry_bound hf hu hz i r
    have he : SignedChunks.partialSum p.S v p.t = 0 := by
      rw [show v = grouped p f u z from rfl, grouped_sum h,sub_eq_zero,← hs]
      apply sum_congr rfl
      intro x hx
      simp only [flat,z,Nat.mod_add_div,mem_range.mp hx,↓reduceIte]
    have hb : 0 < p.base := Nat.zero_lt_of_lt p.base_gt
    let d := SignedChunks.digits p.S p.base v
    let c := SignedChunks.carry p.S p.base v
    have hd (i j : ℕ) : |d i j| < p.base := SignedChunks.digit_bound hb _ _
    have hc (i j : ℕ) : |c i j| < p.base :=
      (SignedChunks.carry_bound hb p.S v i j).trans_lt (by exact_mod_cast p.base_gt)
    obtain ⟨hp, hd', hc'⟩ := witness_eq hz hd hc
    refine ⟨witness p z d c, fun i hi j hj => ?_⟩
    rw [check,hp,hd',hc']
    exact SignedChunks.complete hv h.cover.1 h.cover.2 he hi hj

-- uses: checks_iff localGapCorrect support_size
theorem gap (h : p.Valid) (hf : ∀ i < p.k, ∀ j < 2^p.q, (f i j).natAbs ≤ p.magnitude)
    (hu : u.natAbs ≤ p.magnitude) : LocalGapCorrect (checks p f u) p.H (choices p f u) := by
  exact localGapCorrect _ (Nat.mul_pos h.positive h.positive)
    (h.positive.trans h.time) (fun _ => support_size h _ _) (checks_iff h hf hu)

end SantaClaus.ListCells
