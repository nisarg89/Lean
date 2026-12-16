import SantaClaus.Appendix.CappedWriter
import Algorithms.SC.WordOps
import ArithmeticPrograms.Rational.RationalWordSumFP

/-! Canonical indices and a rational word program for sorted slots. -/
noncomputable section
namespace SantaClaus

namespace SlotInput

variable (s : SlotInput)

def precedes (i : Fin s.I.n) (a g : Fin s.I.m) : Prop :=
  min s.T (s.I.v i g) < min s.T (s.I.v i a) ∨
    min s.T (s.I.v i g) = min s.T (s.I.v i a) ∧ a < g

def slots (i : Fin s.I.n) := ⌊s.mass i⌋₊ + 1

def total := ∑ i, s.slots i

def width := s.I.m + s.I.n

def extra := s.width - s.total

def slack (c : s.Column) := 1 - ∑ r, s.entry r c

theorem precedes_iff (i : Fin s.I.n) (a g : Fin s.I.m) :
    s.precedes i a g ↔ (s.ranking i).symm a < (s.ranking i).symm g := by
  let f (x : Fin s.I.m) := -min s.T (s.I.v i x)
  have h : StrictMono ((s.ranking i).trans (Tuple.graphEquiv₁ f)) :=
    Tuple.eq_sort_iff'.mp rfl
  rw [← h.lt_iff_lt]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change _ ↔ toLex (f a, a) < toLex (f g, g)
  simp [Prod.Lex.toLex_lt_toLex, f, precedes, eq_comm]

open scoped Classical in
theorem leftEnd_exact (i : Fin s.I.n) (g : Fin s.I.m) :
    s.leftEnd i g = ∑ a, if s.precedes i a g then s.x i a else 0 := by
  let r := (s.ranking i).symm g
  rw [← Equiv.sum_comp (s.ranking i) (fun a => if s.precedes i a g then s.x i a else 0)]
  simp_rw [s.precedes_iff, Equiv.symm_apply_apply]
  rw [Finset.sum_fin_eq_sum_range]
  rw [← Finset.sum_subset (Finset.range_mono r.isLt.le) (f := fun k =>
    if h : k < s.I.m then
      (if (⟨k,h⟩ : Fin s.I.m) < r then s.x i (s.ranking i ⟨k,h⟩) else 0)
    else 0) (by
      intro k hk hkr
      rw [Finset.mem_range] at hk hkr
      rw [dite_eq_left hk, ite_eq_right (by exact hkr)])]
  unfold leftEnd cumulative
  apply Finset.sum_congr rfl
  intro k hk
  have h : k < r.val := Finset.mem_range.mp hk
  rw [dite_eq_left (h.trans r.isLt), dite_eq_left (h.trans r.isLt), ite_eq_left (by exact h)]

theorem rightEnd_exact (i : Fin s.I.n) (g : Fin s.I.m) :
    s.rightEnd i g = s.leftEnd i g + s.x i g := by
  have h := (s.cumulative_properties i).2.2.2 ((s.ranking i).symm g)
  simpa only [leftEnd, rightEnd, Equiv.apply_symm_apply] using h

theorem total_le : s.total ≤ s.width := by
  obtain ⟨e, _⟩ := complete_matrix s.entry s.entry_nonneg s.entry_row s.entry_column
  have h := Fintype.card_le_of_injective e e.injective
  simpa [Row, Slot, Column, slots, total, width, Fintype.card_sigma] using h

theorem mass_bounds (i : Fin s.I.n) :
    0 ≤ s.mass i ∧ s.mass i ≤ s.I.m := by
  constructor
  · exact Finset.sum_nonneg (fun g _ => s.feasible.1 i g)
  · calc
      s.mass i ≤ ∑ _g : Fin s.I.m, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro g _
        exact (Finset.single_le_sum (f := fun j => s.x j g)
          (fun j _ => s.feasible.1 j g) (Finset.mem_univ i)).trans (s.feasible.2 g)
      _ = _ := by simp

theorem slack_bounds : (∀ c, 0 ≤ s.slack c) ∧ ∑ c, s.slack c = (s.extra : ℚ) := by
  refine ⟨fun c => sub_nonneg.mpr (s.entry_column c), ?_⟩
  have hrow : Fintype.card s.Row = s.total := by
    simp [Row, Slot, Fintype.card_sigma, total, slots]
  have hcol : Fintype.card s.Column = s.width := by simp [Column, width]
  unfold slack extra
  rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun c r => s.entry r c),
    Nat.cast_sub s.total_le]
  simp [s.entry_row, hrow, hcol]

def rowIndex : s.Row ⊕ Fin s.extra ≃ Fin s.width :=
  ((Equiv.sumCongr finSigmaFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (Nat.add_sub_of_le s.total_le))

def colIndex : s.Column ≃ Fin s.width := finSumFinEquiv

def canonical : Matrix (Fin s.width) (Fin s.width) ℚ :=
  Matrix.of fun r c => Sum.elim (fun t => s.entry t (s.colIndex.symm c))
    (fun _ => s.slack (s.colIndex.symm c) / s.extra) (s.rowIndex.symm r)

theorem rowIndex_real (r : s.Row) : (s.rowIndex (.inl r)).val =
    (∑ i : Fin r.1.val, s.slots (Fin.castLE r.1.isLt.le i)) + r.2.val := by
  exact finSigmaFinEquiv_apply (n := s.slots) r

theorem rowIndex_dummy (j : Fin s.extra) :
    (s.rowIndex (.inr j)).val = s.total + j.val := by
  rfl

theorem canonical_real (r : s.Row) (c : s.Column) :
    s.canonical (s.rowIndex (.inl r)) (s.colIndex c) = s.entry r c := by
  simp [canonical]

theorem canonical_dummy (r : Fin s.extra) (c : s.Column) :
    s.canonical (s.rowIndex (.inr r)) (s.colIndex c) = s.slack c / s.extra := by
  simp [canonical]

theorem canonical_DS : s.canonical ∈ doublyStochastic ℚ (Fin s.width) := by
  obtain ⟨hn, hsum⟩ := s.slack_bounds
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    obtain ⟨r | r, rfl⟩ := s.rowIndex.surjective i <;>
      obtain ⟨c, rfl⟩ := s.colIndex.surjective j
    · rw [s.canonical_real]
      exact s.entry_nonneg _ _
    · rw [s.canonical_dummy]
      exact div_nonneg (hn c) (Nat.cast_nonneg _)
  · intro i
    rw [← s.colIndex.sum_comp]
    obtain ⟨r | r, rfl⟩ := s.rowIndex.surjective i
    · simp_rw [s.canonical_real]
      exact s.entry_row _
    · simp_rw [s.canonical_dummy]
      rw [← Finset.sum_div, hsum, div_self]
      exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt))
  · intro j
    obtain ⟨c, rfl⟩ := s.colIndex.surjective j
    rw [← s.rowIndex.sum_comp, Fintype.sum_sum_type]
    simp_rw [s.canonical_real, s.canonical_dummy]
    have hd : (s.extra : ℚ) * (s.slack c / s.extra) = s.slack c := by
      by_cases hz : (s.extra : ℚ) = 0
      · have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
          (hsum.trans hz) c (Finset.mem_univ _)
        rw [h, zero_div, mul_zero]
      · field_simp
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd]
    simp [slack]


open FairDivision.LinearAlgebra.CountedBirkhoff

def restrict (σ : Equiv.Perm (Fin s.width)) : s.Row ↪ s.Column where
  toFun r := s.colIndex.symm (σ (s.rowIndex (.inl r)))
  inj' := s.colIndex.symm.injective.comp
    (σ.injective.comp (s.rowIndex.injective.comp Sum.inl_injective))

def lottery (l : List (ℚ × Equiv.Perm (Fin s.width))) : Mix s.I :=
  s.decode (l.map fun t => (t.1, s.restrict t.2))

theorem lottery_of_trace (l : List (ℚ × Equiv.Perm (Fin s.width))) (h : GreedyTrace s.canonical l)
    (hl : l.length ≤ s.width ^ 2) :
    distributionSC s.I (s.lottery l) ∧
    (s.lottery l).length ≤ (s.I.m + s.I.n)^2 ∧
    (∀ i g, ((s.lottery l).map fun t => if t.2 g = some i then t.1 else 0).sum = s.x i g) ∧
    ∀ t ∈ s.lottery l, ∀ u ∈ s.lottery l, ∀ i, cappedUtility s.I s.T t.2 i ≤
      cappedUtility s.I s.T u.2 i + s.T := by
  let p := l.map fun t => (t.1, s.restrict t.2)
  have pos : ∀ t ∈ p, 0 < t.1 := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact h.coefficients_pos a ha
  have marg (r : s.Row) (c : s.Column) :
      (p.map fun t => if t.2 r = c then t.1 else 0).sum = s.entry r c := by
    rw [← s.canonical_real]
    simp only [p, List.map_map, Function.comp_def, restrict, Function.Embedding.coeFn_mk,
      s.colIndex.symm_apply_eq]
    exact trace_marginal h _ _
  refine s.decoded_lottery p pos ?_ ?_ marg ?_
  · let r : s.Row := ⟨⟨0,s.I.hn⟩, 0⟩
    rw [← s.entry_row r, ← Finset.sum_congr rfl (fun j _ => marg r j),
      ← sum_over_list p (fun t j => if t.2 r = j then t.1 else 0)]
    simp
  · unfold p
    rw [List.length_map]
    simpa [Column, width] using hl
  · intro t ht r
    rw [← marg]
    refine (pos t ht).trans_le (List.single_le_sum ?_ _ ?_)
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      split
      · exact (pos u hu).le
      · exact le_rfl
    · exact List.mem_map.mpr ⟨t, ht, ite_eq_left rfl⟩

end SlotInput

namespace SlotWords
open Complexity FairDivision.Optimization UniformLaxProgramFP Capped
open scoped Classical

def source (s : SlotInput) := pack [encode s.I, sharesBits s.I s.x, ratBits s.T]

def ix (w : Word) := (pairSnd w).length

def numeric (i : ℕ) := pack [[false], natBits i, [true]]

def sumWords (k : Word → ℕ) (entry : Word → Word) (z : Word) :=
  recoverRat (RationalWordSumFP.sum k (rationalFields ∘ entry) z)

def share (z : Word) (i j : ℕ) := fieldAt (fieldAt (fieldAt z 1) i) j

def value (z : Word) (i j : ℕ) := ratMin (fieldAt z 2) (valueField z i j)

def before (z : Word) (i a g : ℕ) : Prop :=
  ¬ ratLE (value z i a) (value z i g) ∨
    ratLE (value z i g) (value z i a) ∧ a < g

def mass (z : Word) (i : ℕ) :=
  sumWords (goodsField ∘ pairFst)
    (fun w => share (pairFst (pairFst w)) (ix (pairFst w)) (ix w)) (child z i)

def prefixTerm (w : Word) :=
  let z := pairFst (pairFst (pairFst w))
  let i := ix (pairFst (pairFst w))
  if before z i (ix w) (ix (pairFst w)) then share z i (ix w) else ratBits 0

def left (z : Word) (i g : ℕ) :=
  sumWords (goodsField ∘ pairFst ∘ pairFst) prefixTerm (child (child z i) g)

def portions (k : ℕ) (q : Word) :=
  ratOp .sub (ratMin q (numeric (k+1))) (ratMin q (numeric k))

def size (z : Word) (i : ℕ) :=
  (Finset.range (goodsField z + 1)).sup
    (fun j => if ratLE (numeric j) (mass z i) then j else 0) + 1

def offset (z : Word) (i : ℕ) := ∑ j ∈ Finset.range i, size z j

def owner (z : Word) (r : ℕ) :=
  (Finset.range (agentsField z)).sup fun i => if offset z i ≤ r then i else 0

def width (z : Word) := goodsField z + agentsField z

def total (z : Word) := offset z (agentsField z)

def firstEntry (z : Word) (r c : ℕ) :=
  let i := owner z r
  let j := r - offset z i
  if c < goodsField z then
    let q := left z i c
    ratOp .sub (portions j (ratOp .add q (share z i c))) (portions j q)
  else if i = c - goodsField z then ratOp .sub (ratBits 1) (portions j (mass z i))
  else ratBits 0

def residual (z : Word) (c : ℕ) :=
  ratOp .sub (ratBits 1) (sumWords (total ∘ pairFst)
    (fun w => firstEntry (pairFst (pairFst w)) (ix w) (ix (pairFst w))) (child z c))

def entry (z : Word) (r c : ℕ) :=
  if r < total z then firstEntry z r c else
    ratOp .mul (residual z c) (recoverRat (RationalWordOrderFP.inverseNat (width z - total z)))

def row (w : Word) :=
  emit (width ∘ pairFst) (fun u => frame (entry (pairFst (pairFst u)) (ix (pairFst u)) (ix u))) w

def square (z : Word) :=
  pack [natBits (width z), emit width (fun w => frame (row w)) z]

theorem pairPack_fp {x y : Word → Word} (hx : x ∈ FP) (hy : y ∈ FP) :
    (fun w => pack [x w, y w]) ∈ FP := by
  simpa only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    Cobham.appendFn_mem_FP (frame_fp hx) (frame_fp hy)

theorem child_fp {x : Word → Word} {i : Word → ℕ} (hx : x ∈ FP) (hi : UnaryFn i) :
    (fun w => child (x w) (i w)) ∈ FP := by
  exact mem_FP_pair hx hi.mem_FP

theorem numeric_fp {i : Word → ℕ} (hi : UnaryFn i) : (fun w => numeric (i w)) ∈ FP := by
  have h := Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false]))
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hi)) (constFn_mem_FP (frame [true])))
  simpa only [numeric, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil, natBits] using h

theorem numeric_exact (i : ℕ) : numeric i = ratBits i := by
  simp [numeric, ratBits, natBits, Nat.one_bits, not_lt.mpr (Nat.cast_nonneg i : (0:ℚ) ≤ i)]

theorem sumWords_fp {k : Word → ℕ} {a : Word → Word} (hk : UnaryFn k) (ha : a ∈ FP) :
    sumWords k a ∈ FP := by
  have h := RationalWordSumFP.sum_fp hk (mem_FP_comp ha rationalFields_fp)
  have he := mem_FP_comp h recoverRat_fp
  exact he

theorem sumWords_exact {n : ℕ} (k : Word → ℕ) (a : Word → Word) (z : Word) (f : Fin n → ℚ)
    (hk : k z = n) (ha : ∀ i : Fin n, a (child z i.val) = ratBits (f i)) :
    sumWords k a z = ratBits (∑ i, f i) := by
  let F (j : ℕ) := if h : j < n then f ⟨j, h⟩ else 0
  have he (j : ℕ) (hj : j < k z) :
      (rationalFields ∘ a) (child z j) = RationalWordOpsFP.rat (F j) := by
    rw [hk] at hj
    rw [Function.comp_apply, ha ⟨j, hj⟩, rationalFields_ratBits, show F j = _ from
      (dite_eq_left hj : F j = f ⟨j,hj⟩)]
  rw [sumWords, RationalWordSumFP.sum_exact z F he, recoverRat_rat, hk,
    Finset.sum_fin_eq_sum_range]

theorem access_exact (s : SlotInput) :
    agentsField (source s) = s.I.n ∧ goodsField (source s) = s.I.m ∧
    width (source s) = s.width ∧
    ∀ (i : Fin s.I.n) (g : Fin s.I.m), share (source s) i g = ratBits (s.x i g) ∧
      value (source s) i g = ratBits (min s.T (s.I.v i g)) := by
  obtain ⟨hn, hm, _, hv⟩ := access s.I s.T
  have h : fieldAt (source s) 0 = fieldAt (queryWord s.I s.T) 0 := by
    unfold source queryWord
    rw [fieldAt_pack _ _ (by simp), fieldAt_pack _ _ (by simp)]
    rfl
  have hn' : agentsField (source s) = s.I.n := by
    unfold agentsField
    rw [h]
    exact hn
  have hm' : goodsField (source s) = s.I.m := by
    unfold goodsField
    rw [h]
    exact hm
  refine ⟨hn', hm', by rw [width, hm', hn']; rfl, ?_⟩
  intro i g
  constructor
  · unfold share source
    rw [fieldAt_pack _ _ (by simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, sharesBits, fieldAt_tab]
  · have ht : fieldAt (source s) 2 = ratBits s.T := by
      unfold source
      rw [fieldAt_pack _ _ (by simp)]
      rfl
    have hv' : valueField (source s) i g = ratBits (s.I.v i g) := by
      unfold valueField
      rw [h]
      exact hv i g
    rw [value, ht, hv', ratMin_exact]

variable {z : Word → Word} {i j a g : Word → ℕ}

theorem share_fp (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun w => share (z w) (i w) (j w)) ∈ FP := by
  exact fieldAt_fp (fieldAt_fp (fieldAt_fp hz (UnaryFn.const 1)) hi) hj

theorem value_fp (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun w => value (z w) (i w) (j w)) ∈ FP := by
  have hv := fieldAt_fp (fieldAt_fp (fieldAt_fp
    (fieldAt_fp hz (UnaryFn.const 0)) (UnaryFn.const 2)) hi) hj
  exact ratMin_fp (fieldAt_fp hz (UnaryFn.const 2)) hv


set_option maxHeartbeats 1600000 in
theorem indices_fp :
    (∀ {u : Word → Word} {r : Word → ℕ}, u ∈ FP → UnaryFn r →
      UnaryFn (fun w => owner (u w) (r w))) ∧ UnaryFn total ∧ UnaryFn width ∧ square ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hff := mem_FP_comp hf hf
  have hfff := mem_FP_comp hff hf
  have ixp : UnaryFn ix := UnaryFn.index
  have hfields := field_dimensions_fp
  have hwidth : UnaryFn width := hfields.2.add hfields.1
  have massFP {x : Word → Word} {k : Word → ℕ} (hx : x ∈ FP) (hk : UnaryFn k) :
      (fun w => mass (x w) (k w)) ∈ FP := by
    have hs := sumWords_fp (hfields.2.comp hf) (share_fp hff ixp.lift ixp)
    have hout := mem_FP_comp (child_fp hx hk) hs
    exact hout
  have sizeFP {x : Word → Word} {k : Word → ℕ} (hx : x ∈ FP) (hk : UnaryFn k) :
      UnaryFn (fun w => size (x w) (k w)) := by
    have h := ratLE_fp (numeric_fp ixp) (massFP (mem_FP_comp hf hx) hk.lift)
    have hmax := ((hfields.2.comp hx).add (UnaryFn.const 1)).bmax
      (UnaryFn.ite h ixp (UnaryFn.const 0))
    refine (hmax.add (UnaryFn.const 1)).of_eq ?_
    intro w
    simp only [size, Function.comp_apply, pairFst_pair, ix, pairSnd_pair,
      List.length_replicate]
  have offsetFP {x : Word → Word} {k : Word → ℕ} (hx : x ∈ FP) (hk : UnaryFn k) :
      UnaryFn (fun w => offset (x w) (k w)) := by
    refine (hk.sum (sizeFP (mem_FP_comp hf hx) ixp)).of_eq ?_
    intro w
    simp only [offset, Function.comp_apply, pairFst_pair, ix, pairSnd_pair,
      List.length_replicate]
  have ownerFP {x : Word → Word} {k : Word → ℕ} (hx : x ∈ FP) (hk : UnaryFn k) :
      UnaryFn (fun w => owner (x w) (k w)) := by
    have cond := FPPred.le (offsetFP (mem_FP_comp hf hx) ixp) hk.lift
    refine ((hfields.1.comp hx).bmax (UnaryFn.ite cond ixp (UnaryFn.const 0))).of_eq ?_
    intro w
    simp only [owner, Function.comp_apply, pairFst_pair, ix, pairSnd_pair,
      List.length_replicate]
  have totalFP : UnaryFn total := offsetFP id_mem_FP hfields.1
  have leftFP {x : Word → Word} {u v : Word → ℕ}
      (hx : x ∈ FP) (hu : UnaryFn u) (hv : UnaryFn v) :
      (fun w => left (x w) (u w) (v w)) ∈ FP := by
    have hA := value_fp hfff ixp.lift.lift ixp
    have hG := value_fp hfff ixp.lift.lift ixp.lift
    have hc := (ratLE_fp hA hG).not.or
      ((ratLE_fp hG hA).and (FPPred.lt ixp ixp.lift))
    have hc' : FPPred (fun w => before (pairFst (pairFst (pairFst w)))
        (ix (pairFst (pairFst w))) (ix w) (ix (pairFst w))) := hc
    have ht : prefixTerm ∈ FP :=
      hc'.ite_mem_FP (share_fp hfff ixp.lift.lift ixp) (constFn_mem_FP (ratBits 0))
    have hs := sumWords_fp (hfields.2.comp hff) ht
    have he := mem_FP_comp (child_fp (child_fp hx hu) hv) hs
    exact he
  have portionsFP {k : Word → ℕ} {q : Word → Word} (hk : UnaryFn k) (hq : q ∈ FP) :
      (fun w => portions (k w) (q w)) ∈ FP :=
    ratOp_fp .sub (ratMin_fp hq (numeric_fp (hk.add (UnaryFn.const 1))))
      (ratMin_fp hq (numeric_fp hk))
  have cellFP {x : Word → Word} {u v : Word → ℕ}
      (hx : x ∈ FP) (hu : UnaryFn u) (hv : UnaryFn v) :
      (fun w => firstEntry (x w) (u w) (v w)) ∈ FP := by
    have hm := hfields.2.comp hx
    have hi := ownerFP hx hu
    have hj := hu.sub (offsetFP hx hi)
    have hq := leftFP hx hi hv
    have hg := ratOp_fp .sub (portionsFP hj (ratOp_fp .add hq (share_fp hx hi hv)))
      (portionsFP hj hq)
    have hd := ratOp_fp .sub (constFn_mem_FP (ratBits 1)) (portionsFP hj (massFP hx hi))
    have ho := (FPPred.lt hv hm).ite_mem_FP hg
      ((FPPred.eq hi (hv.sub hm)).ite_mem_FP hd (constFn_mem_FP (ratBits 0)))
    exact ho
  have hsl := sumWords_fp totalFP.lift (cellFP hff ixp ixp.lift)
  have hres := ratOp_fp .sub (constFn_mem_FP (ratBits 1))
    (mem_FP_comp (child_fp hff ixp) hsl)
  have hd := mem_FP_comp (RationalWordOrderFP.inverse_fp
    ((hwidth.comp hff).sub (totalFP.comp hff))) recoverRat_fp
  have hentry := (FPPred.lt ixp.lift (totalFP.comp hff)).ite_mem_FP
    (cellFP hff ixp.lift ixp) (ratOp_fp .mul hres hd)
  have hrow := emit_fp hwidth.lift (frame_fp hentry)
  have hout := pairPack_fp (bits_mem_FP hwidth) (emit_fp hwidth (frame_fp hrow))
  exact ⟨fun hu hr => ownerFP hu hr, totalFP, hwidth, hout⟩

set_option maxHeartbeats 700000 in
theorem indices_exact (s : SlotInput) :
    total (source s) = s.total ∧
    (∀ r : s.Row, owner (source s) (s.rowIndex (.inl r)) = r.1.val) ∧
    square (source s) =
      pack [natBits s.width, tab fun r => tab fun c => ratBits (s.canonical r c)] := by
  obtain ⟨hn, hm, hw, hv⟩ := access_exact s
  have hmass (i : Fin s.I.n) : mass (source s) i = ratBits (s.mass i) := by
    refine sumWords_exact _ _ _ (s.x i) ?_ ?_
    · simp [child, hm]
    intro g
    simp only [child, ix, pairFst_pair, pairSnd_pair, List.length_replicate]
    exact (hv i g).1
  have hbefore (i : Fin s.I.n) (a g : Fin s.I.m) :
      before (source s) i a g ↔ s.precedes i a g := by
    rw [before, (hv i a).2, (hv i g).2, ratLE_exact, ratLE_exact, not_le,
      SlotInput.precedes, Fin.lt_def]
    constructor
    · rintro (h | ⟨h, ha⟩)
      · exact .inl h
      rcases h.eq_or_lt with e | h
      · exact .inr ⟨e, ha⟩
      · exact .inl h
    · rintro (h | ⟨e, ha⟩)
      · exact .inl h
      · exact .inr ⟨e.le, ha⟩
  have hleft (i : Fin s.I.n) (g : Fin s.I.m) :
      left (source s) i g = ratBits (s.leftEnd i g) := by
    rw [s.leftEnd_exact]
    refine sumWords_exact _ _ _ _ ?_ ?_
    · simp [child, hm]
    intro a
    simp only [prefixTerm, child, ix, pairFst_pair, pairSnd_pair, List.length_replicate,
      hbefore, (hv i a).1, apply_ite ratBits]
  have hsize (i : Fin s.I.n) : size (source s) i = s.slots i := by
    obtain ⟨h0, h1⟩ := s.mass_bounds i
    have hfloor : ⌊s.mass i⌋₊ ≤ s.I.m := by exact_mod_cast (Nat.floor_le h0).trans h1
    simp only [size, hm, hmass, numeric_exact, ratLE_exact, SlotInput.slots,
      Nat.add_left_inj]
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      split
      · next h => exact (Nat.le_floor_iff h0).mpr h
      · exact Nat.zero_le _
    · have hj := Finset.le_sup
        (f := fun j : ℕ => if (j : ℚ) ≤ s.mass i then j else 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hfloor))
      rw [ite_eq_left (Nat.floor_le h0)] at hj
      exact hj
  have hsum (k : ℕ) (hk : k ≤ s.I.n) :
      offset (source s) k = ∑ j : Fin k, s.slots (Fin.castLE hk j) := by
    unfold offset
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [dite_eq_left h]
    exact hsize (Fin.castLE hk ⟨j, h⟩)
  have ht : total (source s) = s.total := by
    rw [total, hn, hsum _ le_rfl]
    rfl
  have hmono : Monotone (offset (source s)) := by
    intro i j h
    exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hrow (r : s.Row) : (s.rowIndex (.inl r)).val =
      offset (source s) r.1 + r.2.val := by
    rw [s.rowIndex_real, hsum _ r.1.isLt.le]
  have howner (r : s.Row) : owner (source s) (s.rowIndex (.inl r)) = r.1.val := by
    let k := (s.rowIndex (.inl r)).val
    have h₁ : offset (source s) r.1 ≤ k := by
      rw [show k = _ from hrow r]
      exact Nat.le_add_right _ _
    have h₂ : k < offset (source s) (r.1.val + 1) := by
      rw [show k = _ from hrow r, offset, offset, Finset.sum_range_succ, hsize r.1]
      exact Nat.add_lt_add_left r.2.isLt _
    rw [owner, hn]
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      split
      · next hj =>
        by_contra! hj'
        exact h₂.not_ge ((hmono hj').trans hj)
      · exact Nat.zero_le _
    · have h := Finset.le_sup
        (f := fun i => if offset (source s) i ≤ k then i else 0)
        (Finset.mem_range.mpr r.1.isLt)
      rw [ite_eq_left h₁] at h
      exact h
  have hport (k : ℕ) (q : ℚ) : portions k (ratBits q) = ratBits (SlotInput.portion k q) := by
    simp only [portions, numeric_exact, ratMin_exact, ratOp_exact, Nat.cast_add, Nat.cast_one]
    rfl
  have hfirst (r : s.Row) (c : s.Column) :
      firstEntry (source s) (s.rowIndex (.inl r)) (s.colIndex c) = ratBits (s.entry r c) := by
    have hsub : (s.rowIndex (.inl r)).val - offset (source s) r.1 = r.2.val := by
      rw [hrow, Nat.add_sub_cancel_left]
    simp only [firstEntry, howner r, hsub, hm]
    cases c with
    | inl g =>
      have he : (s.colIndex (.inl g)).val = g.val := rfl
      rw [he, ite_eq_left g.isLt, hleft, (hv r.1 g).1, ratOp_exact]
      simp only [RationalWordOpsFP.Op.eval, hport, ratOp_exact, SlotInput.entry, Sum.elim_inl,
        SlotInput.piece, s.rightEnd_exact]
    | inr i =>
      have he : (s.colIndex (.inr i)).val = s.I.m + i.val := rfl
      rw [he, ite_eq_right (by omega), Nat.add_sub_cancel_left, hmass, hport, ratOp_exact]
      simp only [SlotInput.entry, Sum.elim_inr, RationalWordOpsFP.Op.eval,
        ← Fin.ext_iff, apply_ite ratBits]
  have hres (c : s.Column) :
      residual (source s) (s.colIndex c) = ratBits (s.slack c) := by
    let e : s.Row ≃ Fin s.total := finSigmaFinEquiv
    have hs := sumWords_exact (total ∘ pairFst)
      (fun w => firstEntry (pairFst (pairFst w)) (ix w) (ix (pairFst w)))
      (child (source s) (s.colIndex c)) (fun k => s.entry (e.symm k) c)
      (by simp [child, ht]) (by
        intro k
        obtain ⟨r, rfl⟩ := e.surjective k
        simp only [child, ix, pairFst_pair, pairSnd_pair, List.length_replicate,
          Equiv.symm_apply_apply]
        exact hfirst r c)
    rw [e.symm.sum_comp (fun r => s.entry r c)] at hs
    rw [residual, hs, ratOp_exact]
    rfl
  have hentry (i j : Fin s.width) :
      entry (source s) i j = ratBits (s.canonical i j) := by
    obtain ⟨c, rfl⟩ := s.colIndex.surjective j
    obtain ⟨r | r, rfl⟩ := s.rowIndex.surjective i
    · have hr : (s.rowIndex (.inl r)).val < s.total :=
        (finSigmaFinEquiv (n := s.slots) r).isLt
      rw [entry, ht, ite_eq_left hr, hfirst, s.canonical_real]
    · have hp : 0 < s.width - s.total := Nat.zero_lt_of_lt r.isLt
      rw [entry, ht, hw, s.rowIndex_dummy, ite_eq_right (by omega), hres,
        RationalWordOrderFP.inverse_exact hp, recoverRat_rat, ratOp_exact, s.canonical_dummy]
      simp [RationalWordOpsFP.Op.eval, div_eq_mul_inv, SlotInput.extra]
  refine ⟨ht, howner, ?_⟩
  have htab : emit width (fun w => frame (row w)) (source s) =
      tab (fun r => tab fun c => ratBits (s.canonical r c)) := by
    refine emit_frames width row _ _ hw ?_
    intro i
    refine emit_frames (width ∘ pairFst)
      (fun u => entry (pairFst (pairFst u)) (ix (pairFst u)) (ix u)) _ _ ?_ ?_
    · simp [child, hw]
    intro j
    simp only [child, ix, pairFst_pair, pairSnd_pair, List.length_replicate]
    exact hentry i j
  rw [square, hw, htab]

end SlotWords

end SantaClaus
