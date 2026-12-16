/-
The support-decrease calculation adapts Mathlib's Birkhoff argument,
Copyright (c) 2024 Bhavik Mehta, under Apache 2.0, as recorded in
FairDivision.LinearAlgebra.CountedBirkhoff.
-/
import SantaClaus.Appendix.GridSearch
import Algorithms.SC.WordOps
import SantaClaus.Algorithm.Matching
import Complexitylib.Classes.P.BoundedQuant

/-! A polynomial-size greedy trace for a rational doubly stochastic matrix. -/
noncomputable section
namespace SantaClaus.PermutationLoop

open Complexity FairDivision.LinearAlgebra.CountedBirkhoff

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Term (n : ℕ) := ℚ × Equiv.Perm (Fin n)

variable {n : ℕ}

def input (A : Square n) : Word :=
  pack [natBits n, tab (fun i => tab (fun j => ratBits (A i j)))]

def perm (σ : Equiv.Perm (Fin n)) := tab (fun i => natBits (σ i).val)

def record (t : Term n) := frame (pack [ratBits t.1, perm t.2])

def tape (l : List (Term n)) := l.flatMap record

def rowBound (n b : ℕ) := n * (2*b + 1)

def matrixBound (n b : ℕ) := 2*n + 1 + (2 * rowBound n (rowBound n (4*b + 9)) + 1)

def recordBound (n b : ℕ) := 2 * (2*(4*b+9) + 1 + (2 * rowBound n n + 1)) + 1

def height (n len : ℕ) := n * (n * len)

def capacity (n len : ℕ) :=
  2 * matrixBound n (height n len) + 2 + n^2 * recordBound n (height n len)

def scaled (A : Square n) (s : ℚ) := ∃ M ∈ doublyStochastic ℚ (Fin n), A = s • M

def Decreases (step : Word → Word) (n : ℕ) : Prop :=
  (∀ acc, step (pair (input (0 : Square n)) acc) = pair (input (0 : Square n)) acc) ∧
  ∀ (A : Square n) (acc : Word), (∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < A i (σ i)) →
    ∃ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      (∀ j, 0 < A j (σ j)) ∧ (∀ j, A i (σ i) ≤ A j (σ j)) ∧
      step (pair (input A) acc) =
       pair (input (A - A i (σ i) • σ.permMatrix ℚ)) (acc ++ record (A i (σ i), σ))

theorem tab_bound {b : ℕ} (f : Fin n → Word) (h : ∀ i, (f i).length ≤ b) :
    (tab f).length ≤ rowBound n b := by
  unfold tab pack
  rw [List.length_flatMap]
  have h' : ∀ x ∈ (List.ofFn f).map (fun w => (frame w).length), x ≤ 2 * b + 1 := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    have hi := h i
    simp only [frame, List.length_append, List.length_replicate, List.length_cons]
    omega
  simpa [rowBound] using List.sum_le_length_nsmul _ _ h'

theorem tab_entry (f : Fin n → Word) (i : Fin n) : (f i).length ≤ (tab f).length := by
  have mem (w : Word) (l : List Word) (hw : w ∈ l) : w.length ≤ (pack l).length := by
    induction l with
    | nil => simp at hw
    | cons a l ih =>
      change w.length ≤ (frame a ++ pack l).length
      rw [List.length_append]
      rcases List.mem_cons.mp hw with rfl | hm
      · simp [frame]
        omega
      · exact (ih hm).trans (Nat.le_add_left _ _)
  exact mem _ (List.ofFn f) (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem denominator_bound (A : Square n) :
    A.den ≤ 2^height n (input A).length := by
  let P := ∏ i, ∏ j, (A i j).den
  have hp : 0 < P := CanonicallyOrderedAdd.prod_pos.mpr fun i _ =>
    CanonicallyOrderedAdd.prod_pos.mpr fun j _ => (A i j).den_pos
  have hd : A.den ∣ P := by
    apply Matrix.den_dvd_iff.mpr
    intro i j
    exact (Finset.dvd_prod_of_mem (fun k => (A i k).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun k => ∏ l, (A k l).den) (Finset.mem_univ i))
  have h (i j : Fin n) : (A i j).den ≤ 2^(input A).length := by
    let r (i : Fin n) := tab (fun k => ratBits (A i k))
    have h1 : (ratBits (A i j)).length ≤ (tab r).length :=
      (tab_entry (fun k => ratBits (A i k)) j).trans (tab_entry r i)
    have h2 : (tab r).length ≤ (input A).length := by
      change (tab r).length ≤ (pack [natBits n, tab r]).length
      simp [pack, frame]
      omega
    apply le_of_lt
    apply Nat.size_le.mp
    apply le_trans _ (h1.trans h2)
    simp [ratBits, natBits, frame, pack, Nat.size_eq_bits_len]
    omega
  apply (Nat.le_of_dvd hp hd).trans
  calc
    P ≤ ∏ _i : Fin n, ∏ _j : Fin n, 2^(input A).length :=
      Finset.prod_le_prod (fun i _ => Finset.prod_le_prod (fun j _ => h i j))
    _ = _ := by simp [height, ← pow_mul, Nat.mul_comm]

theorem word_bound {q : ℚ} {D b : ℕ} (hn : 0 ≤ q) (hu : q ≤ 1)
    (hd : q.den ∣ D) (hp : 0 < D) (hb : D ≤ 2^b) : (ratBits q).length ≤ 4*b + 9 := by
  have hq : (q.num.natAbs : ℚ) / q.den = q := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hn),
      Rat.num_div_den]
  have hn' : q.num.natAbs ≤ q.den := by
    have h := (div_le_one (by exact_mod_cast q.den_pos : (0:ℚ) < q.den)).mp (hq.trans_le hu)
    exact_mod_cast h
  have hden := (Nat.le_of_dvd hp hd).trans hb
  simpa only [hq] using Capped.grid_word_length (hn'.trans hden) hden

theorem state_bounds {A : Square n} {s : ℚ} {D b : ℕ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : scaled A s) (hd : A.den ∣ D) (hp : 0 < D) (hb : D ≤ 2^b) :
    (input A).length ≤ matrixBound n b ∧
    ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      (record (A i (σ i), σ)).length ≤ recordBound n b := by
  have hrow := (exists_mem_doublyStochastic_eq_smul_iff hs).mp ha
  have h (i j : Fin n) : (ratBits (A i j)).length ≤ 4*b + 9 := by
    apply word_bound (hrow.1 i j) _ (Matrix.den_dvd_iff.mp hd i j) hp hb
    refine le_trans ?_ hs'
    rw [← hrow.2.1 i]
    exact Finset.single_le_sum (fun k _ => hrow.1 i k) (Finset.mem_univ _)
  have size (k : ℕ) : (natBits k).length ≤ k := by
    rw [natBits, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  constructor
  · let row (i : Fin n) := tab (fun j => ratBits (A i j))
    have ht : (tab row).length ≤ rowBound n (rowBound n (4*b+9)) :=
      tab_bound _ fun i => tab_bound _ (h i)
    have hn := size n
    change (pack [natBits n, tab row]).length ≤ _
    simp [pack, frame, matrixBound]
    omega
  · intro σ i
    have ht : (perm σ).length ≤ rowBound n n :=
      tab_bound _ fun k => (size _).trans (σ k).isLt.le
    have hi := h i (σ i)
    simp [record, pack, frame, recordBound]
    omega

theorem subtract {A : Square n} {s : ℚ} (hs : 0 ≤ s) (ha : scaled A s)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (hsup : ∀ j, 0 < A j (σ j))
    (hmin : ∀ j, A i (σ i) ≤ A j (σ j)) :
    let N := A - A i (σ i) • σ.permMatrix ℚ
    0 ≤ s - A i (σ i) ∧ scaled N (s - A i (σ i)) ∧
    N.den ∣ A.den ∧ (positiveEntries N).card < (positiveEntries A).card := by
  have hrow := (exists_mem_doublyStochastic_eq_smul_iff hs).mp ha
  let w := A i (σ i)
  let N := A - w • σ.permMatrix ℚ
  have hw : 0 ≤ s - w := by
    rw [sub_nonneg, ← hrow.2.1 i]
    exact Finset.single_le_sum (fun j _ => hrow.1 i j) (Finset.mem_univ _)
  have hN (j k : Fin n) : N j k = A j k - (if σ j = k then w else 0) := by
    simp [N, Equiv.toPEquiv_apply]
  refine ⟨hw, ?_, ?_, ?_⟩
  · apply (exists_mem_doublyStochastic_eq_smul_iff hw).mpr
    change (∀ j k, 0 ≤ N j k) ∧ (∀ j, ∑ k, N j k = s - w) ∧ (∀ k, ∑ j, N j k = s - w)
    refine ⟨?_, ?_, ?_⟩
    · intro j k
      rw [hN, sub_nonneg]
      split
      · next he => rw [← he]; exact hmin j
      · exact hrow.1 j k
    · intro j
      simp [hN, Finset.sum_sub_distrib, hrow.2.1]
    · intro k
      simp [hN, Finset.sum_sub_distrib, ← σ.eq_symm_apply, hrow.2.2]
  · change N.den ∣ A.den
    apply Matrix.den_dvd_iff.mpr
    have hd := Matrix.den_dvd_iff.mp (dvd_refl A.den)
    intro j k
    rw [hN]
    split
    · exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hd j k) (hd i (σ i)))
    · rw [sub_zero]
      exact hd j k
  · change (positiveEntries N).card < _
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · rintro ⟨j, k⟩ hj
      simp only [positiveEntries, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro hzero
      have he : σ j ≠ k := by
        rintro rfl
        exact (hsup j).ne' hzero
      exact hj (by simp [hN, he, hzero])
    · intro hs
      have hp : (i, σ i) ∈ positiveEntries A := by simp [positiveEntries, (hsup i).ne']
      have hn := hs hp
      simp [positiveEntries, hN, w] at hn

theorem iterations {step : Word → Word} (hstep : Decreases step n) {D b : ℕ}
    (hp : 0 < D) (hb : D ≤ 2^b) (k : ℕ) (acc : Word) (A : Square n) (s : ℚ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : scaled A s) (hd : A.den ∣ D)
    (hk : (positiveEntries A).card ≤ k) :
    ∃ l : List (Term n), GreedyTrace A l ∧ l.length ≤ k ∧
      step^[k] (pair (input A) acc) = pair (input (0 : Square n)) (acc ++ tape l) ∧
      ∀ j ≤ k, (step^[j] (pair (input A) acc)).length ≤
        2 * matrixBound n b + 2 + (acc.length + k * recordBound n b) := by
  induction k using Nat.strongRecOn generalizing acc A s with
  | ind k ih =>
    obtain ⟨hA, hrec⟩ := state_bounds hs hs' ha hd hp hb
    rcases eq_or_lt_of_le hs with rfl | hpos
    · obtain ⟨X, _, he⟩ := ha
      have hz : A = 0 := by simpa using he
      clear he
      subst A
      refine ⟨[], .zero, Nat.zero_le _, ?_, ?_⟩
      · simp [Function.iterate_fixed (hstep.1 acc), tape]
      · intro j _
        rw [Function.iterate_fixed (hstep.1 acc), pair_length]
        omega
    obtain ⟨σ, i, hsup, hmin, he⟩ := hstep.2 A acc (exists_supported_perm hpos ha)
    obtain ⟨hsn, hscaled, hden, hlt⟩ := subtract hs ha σ i hsup hmin
    cases k with
    | zero => omega
    | succ k =>
      have hn : s - A i (σ i) ≤ 1 := (sub_le_self s (hsup i).le).trans hs'
      obtain ⟨l, htrace, hlen, hres, hsize⟩ := ih k (Nat.lt_succ_self k)
        (acc ++ record (A i (σ i), σ)) _ _ hsn hn hscaled (hden.trans hd) (by omega)
      refine ⟨(A i (σ i), σ) :: l, .subtract i hsup hmin htrace,
        Nat.succ_le_succ hlen, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, he, hres]
        simp [tape]
      · intro j hj
        cases j with
        | zero =>
          rw [Function.iterate_zero_apply, pair_length]
          omega
        | succ j =>
          rw [Function.iterate_succ_apply, he, Nat.succ_mul k]
          apply (hsize j (by omega)).trans
          rw [List.length_append]
          have h := hrec σ i
          omega

open FairDivision.Optimization UniformLaxProgramFP
open SupportNetwork (dim dim_fp dim_exact)
open scoped Classical

def valAt (a : Word) (i j : ℕ) := fieldAt (fieldAt (fieldAt a 1) i) j

def target (a p : Word) (i : ℕ) := cappedNat (fieldAt p i) (dim a)

def selected (a p : Word) (i : ℕ) := valAt a i (target a p i)

def minimum (a p : Word) (i : ℕ) : Prop :=
  ∀ j < dim a, ratLE (selected a p i) (selected a p j)

def firstMin (a p : Word) : ℕ :=
  (List.range (dim a)).findIdx (fun i => decide (minimum a p i))

def debit (a p : Word) := selected a p (firstMin a p)

def finished (a : Word) : Prop :=
  ∀ j < dim a, ratLE (valAt a 0 j) (ratBits 0)

def updatedCell (f : Word → Word) (w : Word) :=
  let a := pairFst (pairFst w)
  let i := (pairSnd (pairFst w)).length
  let j := (pairSnd w).length
  if target a (f a) i = j then ratOp .sub (valAt a i j) (debit a (f a)) else valAt a i j

def updatedRow (f : Word → Word) :=
  emit (fun w => dim (pairFst w)) (fun w => frame (updatedCell f w))

def residual (f : Word → Word) (a : Word) :=
  pack [fieldAt a 0, emit dim (fun w => frame (updatedRow f w)) a]

def advance (f : Word → Word) (w : Word) :=
  let a := pairFst w
  if finished a then w else
    pair (residual f a) (pairSnd w ++ frame (pack [debit a (f a), f a]))

def initial (a : Word) := pair a []

def count (a : Word) := dim a ^ 2

def cap (a : Word) := capacity (dim a) a.length

def output (f : Word → Word) (a : Word) :=
  pairSnd (UniformBoundedLoop.run (advance f) initial count cap a)

theorem valAt_fp {a : Word → Word} {i j : Word → ℕ} (ha : a ∈ FP)
    (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun w => valAt (a w) (i w) (j w)) ∈ FP := by
  exact fieldAt_fp (fieldAt_fp (fieldAt_fp ha (UnaryFn.const 1)) hi) hj

theorem target_fp {a p : Word → Word} {i : Word → ℕ} (ha : a ∈ FP)
    (hp : p ∈ FP) (hi : UnaryFn i) :
    UnaryFn (fun w => target (a w) (p w) (i w)) := by
  exact cappedNat_fp (fieldAt_fp hp hi) (dim_fp.comp ha)

theorem selected_fp {a p : Word → Word} {i : Word → ℕ} (ha : a ∈ FP)
    (hp : p ∈ FP) (hi : UnaryFn i) :
    (fun w => selected (a w) (p w) (i w)) ∈ FP := by
  exact valAt_fp ha hi (target_fp ha hp hi)

theorem debit_fp {a p : Word → Word} (ha : a ∈ FP) (hp : p ∈ FP) :
    (fun w => debit (a w) (p w)) ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hff := mem_FP_comp hf hf
  have ha' := mem_FP_comp hff ha
  have hp' := mem_FP_comp hff hp
  have hn := dim_fp.comp ha
  have hi := selected_fp ha' hp' UnaryFn.index.lift
  have hj := selected_fp ha' hp' UnaryFn.index
  have hm : FPPred (fun w =>
      minimum (a (pairFst w)) (p (pairFst w)) (pairSnd w).length) := by
    refine (FPPred.forall_lt hn.lift (ratLE_fp hi hj)).of_iff ?_
    intro w
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, minimum]
  have hidx : UnaryFn (fun w => firstMin (a w) (p w)) := by
    refine (hn.find hm).of_eq ?_
    intro w
    simp only [firstMin, pairFst_pair, pairSnd_pair, List.length_replicate]
  exact selected_fp ha hp hidx

theorem advance_fp {f : Word → Word} (hf : f ∈ FP) : advance f ∈ FP := by
  have pairFP {x y : Word → Word} (hx : x ∈ FP) (hy : y ∈ FP) :
      (fun w => pack [x w, y w]) ∈ FP := by
    simpa only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      Cobham.appendFn_mem_FP (frame_fp hx) (frame_fp hy)
  have h := Cobham.fstBlock_mem_FP
  have hh := mem_FP_comp h h
  have hm := mem_FP_comp hh hf
  have hv := valAt_fp hh UnaryFn.index.lift UnaryFn.index
  have ht := target_fp hh hm UnaryFn.index.lift
  have hcell : updatedCell f ∈ FP :=
    (FPPred.eq ht UnaryFn.index).ite_mem_FP (ratOp_fp .sub hv (debit_fp hh hm)) hv
  have hrow := emit_fp dim_fp.lift (frame_fp hcell)
  have hr : residual f ∈ FP :=
    pairFP (fieldAt_fp id_mem_FP (UnaryFn.const 0)) (emit_fp dim_fp (frame_fp hrow))
  have hstop : FPPred finished := by
    have hv' := valAt_fp h (UnaryFn.const 0) UnaryFn.index
    refine (FPPred.forall_lt dim_fp (ratLE_fp hv' (constFn_mem_FP (ratBits 0)))).of_iff ?_
    intro w
    simp only [finished, pairFst_pair, pairSnd_pair, List.length_replicate]
  have hσ := mem_FP_comp h hf
  have ha := Cobham.appendFn_mem_FP Cobham.sndBlock_mem_FP
    (frame_fp (pairFP (debit_fp h hσ) hσ))
  have hout := (hstop.comp h).ite_mem_FP id_mem_FP (mem_FP_pair (mem_FP_comp h hr) ha)
  exact hout

theorem output_fp {f : Word → Word} (hf : f ∈ FP) : output f ∈ FP := by
  have hc : UnaryFn cap := by
    have c := UnaryFn.const
    have b := dim_fp.mul (dim_fp.mul (UnaryFn.length id_mem_FP))
    have hrow {g : Word → ℕ} (hg : UnaryFn g) : UnaryFn (fun w => rowBound (dim w) (g w)) :=
      dim_fp.mul (((c 2).mul hg).add (c 1))
    have hd {g : Word → ℕ} (hg : UnaryFn g) : UnaryFn (fun w => 2*g w + 1) :=
      ((c 2).mul hg).add (c 1)
    have hq := ((c 4).mul b).add (c 9)
    have hm := (hd dim_fp).add (hd (hrow (hrow hq)))
    have hr := hd ((hd hq).add (hd (hrow dim_fp)))
    have hu := (((c 2).mul hm).add (c 2)).add ((dim_fp.pow_const 2).mul hr)
    exact hu
  have hi : initial ∈ FP := mem_FP_pair id_mem_FP (constFn_mem_FP [])
  have hcount : UnaryFn count := dim_fp.pow_const 2
  have hout := UniformBoundedLoop.run_mem_FP (advance_fp hf) hi hcount hc
  have h := mem_FP_comp hout Cobham.sndBlock_mem_FP
  exact h

theorem valAt_exact (A : Square n) (i j : Fin n) :
    valAt (input A) i j = ratBits (A i j) := by
  unfold valAt input
  rw [fieldAt_pack _ _ (by simp)]
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, fieldAt_tab]

theorem target_exact (A : Square n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    target (input A) (perm σ) i = (σ i).val := by
  have hd : dim (input A) = n := dim_exact A
  rw [target, perm, fieldAt_tab, hd, cappedNat_bits (σ i).isLt.le]

theorem debit_exact (A : Square n) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    ∃ i : Fin n, (∀ j, A i (σ i) ≤ A j (σ j)) ∧
    debit (input A) (perm σ) = ratBits (A i (σ i)) := by
  have hd : dim (input A) = n := dim_exact A
  have hsel (i : Fin n) : selected (input A) (perm σ) i = ratBits (A i (σ i)) := by
    rw [selected, target_exact, valAt_exact]
  have hmin (i : Fin n) : minimum (input A) (perm σ) i ↔ ∀ j, A i (σ i) ≤ A j (σ j) := by
    rw [minimum, hd, hsel]
    constructor
    · intro h j
      have e := h j j.isLt
      rw [hsel, ratLE_exact] at e
      exact e
    · intro h j hj
      rw [hsel ⟨j, hj⟩, ratLE_exact]
      exact h ⟨j, hj⟩
  let pred := fun i => decide (minimum (input A) (perm σ) i)
  let r := List.range (dim (input A))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => A i (σ i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hm : r.findIdx pred < r.length := by
    apply List.findIdx_lt_length_of_exists
    refine ⟨i.val, List.mem_range.mpr (by rw [hd]; exact i.isLt), ?_⟩
    exact decide_eq_true ((hmin i).mpr fun j => hi j (Finset.mem_univ _))
  have hm' : r.findIdx pred < n := by simpa [r, hd] using hm
  let k : Fin n := ⟨r.findIdx pred, hm'⟩
  have hk := List.findIdx_getElem (w := hm)
  rw [List.getElem_range] at hk
  exact ⟨k, (hmin k).mp (of_decide_eq_true hk), hsel k⟩

theorem residual_exact (A : Square n) (σ : Equiv.Perm (Fin n)) (f : Word → Word)
    (hf : f (input A) = perm σ) (q : ℚ) (he : debit (input A) (perm σ) = ratBits q) :
    residual f (input A) = input (A - q • σ.permMatrix ℚ) := by
  let B := A - q • σ.permMatrix ℚ
  have hd : dim (input A) = n := dim_exact A
  have hd' : fieldAt (input A) 0 = natBits n := by
    unfold input
    rw [fieldAt_pack _ _ (by simp)]
    rfl
  have htab : emit dim (fun w => frame (updatedRow f w)) (input A) =
      tab (fun i => tab (fun j => ratBits (B i j))) := by
    refine emit_frames dim (updatedRow f) _ _ hd ?_
    intro i
    refine emit_frames (fun w => dim (pairFst w)) (updatedCell f) _ _ ?_ ?_
    · simp [child, hd]
    intro j
    simp only [updatedCell, child, pairFst_pair, pairSnd_pair, List.length_replicate, hf,
      target_exact, valAt_exact, he, ratOp_exact]
    by_cases h : σ i = j
    · subst j
      simp [B, Equiv.toPEquiv_apply, RationalWordOpsFP.Op.eval]
    · simp [B, Equiv.toPEquiv_apply, h, ← Fin.ext_iff]
  rw [residual, hd', htab]
  rfl

theorem advance_exact (hn : 0 < n) (f : Word → Word)
    (hf : ∀ A : Square n, (∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < A i (σ i)) →
      ∃ σ : Equiv.Perm (Fin n), (∀ i, 0 < A i (σ i)) ∧ f (input A) = perm σ) :
    Decreases (advance f) n := by
  let i₀ : Fin n := ⟨0, hn⟩
  constructor
  · intro acc
    have hz : finished (input (0 : Square n)) := by
      have hd : dim (input (0 : Square n)) = n := dim_exact (0 : Square n)
      rw [finished, hd]
      intro j hj
      rw [valAt_exact _ i₀ ⟨j, hj⟩, ratLE_exact]
      exact le_rfl
    simp [advance, hz]
  · intro A acc hs
    obtain ⟨σ, hsup, hσ⟩ := hf A hs
    obtain ⟨i, hmin, hi⟩ := debit_exact A σ hn
    have hne : ¬ finished (input A) := by
      intro he
      have hd : dim (input A) = n := dim_exact A
      have h := he (σ i₀) (by rw [hd]; exact (σ i₀).isLt)
      rw [valAt_exact _ i₀ (σ i₀), ratLE_exact] at h
      exact (hsup i₀).not_ge h
    refine ⟨σ, i, hsup, hmin, ?_⟩
    simp only [advance, pairFst_pair, pairSnd_pair, hne, ↓reduceIte, hσ, hi,
      residual_exact A σ f hσ _ hi]
    rfl

theorem output_exact (A : Square n) (hA : A ∈ doublyStochastic ℚ (Fin n))
    {f : Word → Word} (hs : Decreases (advance f) n) :
    ∃ l : List (Term n), GreedyTrace A l ∧ l.length ≤ n^2 ∧ output f (input A) = tape l := by
  have hd : dim (input A) = n := dim_exact A
  have hm : scaled A 1 := ⟨A, hA, by simp⟩
  have hk : (positiveEntries A).card ≤ n^2 := by
    simpa using positiveEntries_card_le A
  obtain ⟨l, htrace, hlen, hres, hsize⟩ :=
    iterations hs (Nat.pos_of_ne_zero (Matrix.den_ne_zero A)) (denominator_bound A)
      (n^2) [] A 1 zero_le_one le_rfl hm (dvd_refl A.den) hk
  refine ⟨l, htrace, hlen, ?_⟩
  have hcount : count (input A) = n^2 := by rw [count, hd]
  rw [output, UniformBoundedLoop.run_exact _ _ _ _ _ (by
    intro j hj
    rw [hcount] at hj
    simpa [cap, hd, capacity, initial] using hsize j hj), hcount, initial, hres,
    pairSnd_pair, List.nil_append]

/-- The actual matching oracle is used on positive residual matrices only. -/
theorem decomposition_fp :
    ∃ f ∈ FP, ∀ n, 0 < n → ∀ A : Square n, A ∈ doublyStochastic ℚ (Fin n) →
      ∃ l : List (Term n), GreedyTrace A l ∧ l.length ≤ n^2 ∧ f (input A) = tape l := by
  obtain ⟨g, hg, hmatch⟩ := perfectMatching_fp
  refine ⟨output g, output_fp hg, ?_⟩
  intro n hn A hA
  exact output_exact A hA (advance_exact hn g fun B => hmatch n B)

end SantaClaus.PermutationLoop
