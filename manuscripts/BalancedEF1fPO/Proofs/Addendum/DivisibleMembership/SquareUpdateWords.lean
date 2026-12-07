import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.SquareWords
import ArithmeticPrograms.Rational.RationalWordSumFP
import ArithmeticPrograms.Rational.RationalWordFieldFP

/-! Exact polynomial-time arithmetic for the assignment and envy update coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.MixedManna.DivisibleMembership.SquareUpdateWords

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open RationalWordOpsFP UniformLaxProgramFP SquareWords

structure PacketData (N : ℕ) where
  v : Fin N → Fin N → ℚ
  x : Fin N → Fin N → ℚ
  ξ : Fin N → ℚ
  p : Fin N → ℚ
  w : Fin N → ℚ
  δ : ℚ
  P : ℚ

def PacketData.coord {N : ℕ} (a : PacketData N) : StateCoordinate N → ℚ
  | .inl (i,g) => a.x i g
  | .inr (.inl i) => a.ξ i
  | .inr (.inr (.inl g)) => a.p g
  | .inr (.inr (.inr i)) => a.w i

def PacketData.word {N : ℕ} (a : PacketData N) : Word :=
  packet a.v a.δ a.P (a.coord ∘ (stateCode N).symm)

def PacketData.toState {N : ℕ} (a : PacketData N) : State N :=
  ⟨fun i g => a.x i g, fun i => a.ξ i, fun g => a.p g, fun i => a.w i⟩

def idx (z : Word) : ℕ := (pairSnd z).length
def first (z : Word) : ℕ := idx (pairFst z)
def base (z : Word) : Word := pairFst (pairFst z)
def query (z : Word) (i g : ℕ) : Word := child (child z i) g
def idxSize (z : Word) : ℕ := size (pairFst z)
def querySize (z : Word) : ℕ := size (base z)

noncomputable def allocationAt (root : Word → Word) (i g : Word → ℕ) : Word → Word :=
  coordinateAt root (fun z => size (root z) * i z + g z)

noncomputable def priceAt (offset : ℕ) (root : Word → Word) (i : Word → ℕ) : Word → Word :=
  coordinateAt root (fun z => size (root z) * size (root z) + offset * size (root z) + i z)

noncomputable def allocationRaw (u : Word) : Word :=
  run .sub
    (run .sub (run .add (allocationAt base first idx u)
      (run .mul (priceAt 2 base first u) (valuationAt base first idx u)))
      (priceAt 0 base first u))
    (priceAt 1 base idx u)

noncomputable def massTerm (transpose : Bool) (u : Word) : Word :=
  if transpose then allocationAt base idx first u else allocationAt base first idx u

noncomputable def mass (transpose : Bool) : Word → Word :=
  RationalWordSumFP.sum idxSize (massTerm transpose)

noncomputable def priceRaw (transpose : Bool) (u : Word) : Word :=
  run .sub (run .add (priceAt (if transpose then 1 else 0) pairFst idx u)
    (mass transpose u)) (rat 1)

noncomputable def utilityTerm (t : Word) : Word :=
  run .mul (allocationAt (base ∘ pairFst) (idx ∘ pairFst) idx t)
    (valuationAt (base ∘ pairFst) (first ∘ pairFst) idx t)

noncomputable def utility : Word → Word := RationalWordSumFP.sum querySize utilityTerm
def own (u : Word) : Word := child (pairFst u) (first u)
def reverse (u : Word) : Word := query (base u) (idx u) (first u)

noncomputable def rawEnvy (u : Word) : Word := run .sub (utility u) (utility (own u))

noncomputable def arc (u : Word) : Word := by
  classical
  exact if RationalWordOrderFP.nonneg (rawEnvy u) then rawEnvy u else rat 0

noncomputable def weightRaw (u : Word) : Word :=
  run .sub
    (run .add (priceAt 2 pairFst idx u) (RationalWordSumFP.sum idxSize arc u))
    (RationalWordSumFP.sum idxSize (arc ∘ reverse) u)

theorem rawEnvy_fp : rawEnvy ∈ FP := by
  have fst := Cobham.fstBlock_mem_FP
  have base_fp : base ∈ FP := mem_FP_comp fst fst
  have idx_fp : UnaryFn idx := UnaryFn.index
  have first_fp : UnaryFn first := idx_fp.comp fst
  have hread : (base ∘ pairFst) ∈ FP := mem_FP_comp fst base_fp
  have hrow := idx_fp.comp fst
  have n := size_unary.comp hread
  have halloc := coordinateAt_fp hread ((n.mul hrow).add idx_fp)
  have hvalue := valuationAt_fp hread (first_fp.comp fst) idx_fp
  have hutil : utility ∈ FP := RationalWordSumFP.sum_fp (size_unary.comp base_fp)
    (run_mem_FP .mul halloc hvalue)
  have hown : own ∈ FP := mem_FP_pair fst first_fp.mem_FP
  exact run_mem_FP .sub hutil (mem_FP_comp (g := utility) hown hutil)

theorem raw_update_fp :
    allocationRaw ∈ FP ∧ (∀ transpose, priceRaw transpose ∈ FP) ∧ weightRaw ∈ FP := by
  classical
  have fst := Cobham.fstBlock_mem_FP
  have hbase : base ∈ FP := mem_FP_comp fst fst
  have idx_fp : UnaryFn idx := UnaryFn.index
  have first_fp : UnaryFn first := idx_fp.comp fst
  have allocation_fp {root : Word → Word} {i g : Word → ℕ}
      (hr : root ∈ FP) (hi : UnaryFn i) (hg : UnaryFn g) : allocationAt root i g ∈ FP :=
    coordinateAt_fp hr (((size_unary.comp hr).mul hi).add hg)
  have price_fp (offset : ℕ) {root : Word → Word} {i : Word → ℕ}
      (hr : root ∈ FP) (hi : UnaryFn i) : priceAt offset root i ∈ FP := by
    have h := size_unary.comp hr
    exact coordinateAt_fp hr (((h.mul h).add ((UnaryFn.const offset).mul h)).add hi)
  have hrow : allocationRaw ∈ FP :=
    run_mem_FP .sub (run_mem_FP .sub
      (run_mem_FP .add (allocation_fp hbase first_fp idx_fp)
        (run_mem_FP .mul (price_fp 2 hbase first_fp) (valuationAt_fp hbase first_fp idx_fp)))
      (price_fp 0 hbase first_fp)) (price_fp 1 hbase idx_fp)
  have hterm (transpose : Bool) : massTerm transpose ∈ FP := by
    cases transpose
    · exact allocation_fp hbase first_fp idx_fp
    · exact allocation_fp hbase idx_fp first_fp
  have hprice (transpose : Bool) : priceRaw transpose ∈ FP :=
    run_mem_FP .sub (run_mem_FP .add (price_fp _ fst idx_fp)
      (RationalWordSumFP.sum_fp (size_unary.comp fst) (hterm transpose))) (constFn_mem_FP _)
  have hArc : arc ∈ FP :=
    (RationalWordOrderFP.nonneg_pred.comp rawEnvy_fp).ite_mem_FP rawEnvy_fp (constFn_mem_FP _)
  have hRev : reverse ∈ FP := mem_FP_pair (mem_FP_pair hbase idx_fp.mem_FP) first_fp.mem_FP
  have hcount : UnaryFn idxSize := size_unary.comp fst
  have hWeight : weightRaw ∈ FP := run_mem_FP .sub
    (run_mem_FP .add (price_fp 2 fst idx_fp) (RationalWordSumFP.sum_fp hcount hArc))
    (RationalWordSumFP.sum_fp hcount (mem_FP_comp (g := arc) hRev hArc))
  exact ⟨hrow, hprice, hWeight⟩

@[simp] private theorem size_word {N : ℕ} (a : PacketData N) : size a.word = N := by
  simp [PacketData.word]

private theorem allocationAt_exact {N : ℕ} (a : PacketData N) (z : Word)
    (root : Word → Word) (i g : Word → ℕ) (r c : Fin N) (hr : root z = a.word)
    (hi : i z = r.val) (hg : g z = c.val) :
    allocationAt root i g z = rat (a.x r c) := by
  have he := coordinateAt_correct a.v a.δ a.P (a.coord ∘ (stateCode N).symm) z root
    (fun z => size (root z) * i z + g z) (stateCode N (.inl (r, c))) hr (by
      simp [hr, hi, hg, stateCode, finProdFinEquiv, Nat.add_comm])
  simpa [allocationAt, PacketData.coord] using he

private theorem rowPriceAt_exact {N : ℕ} (a : PacketData N) (z : Word)
    (root : Word → Word) (i : Word → ℕ) (r : Fin N) (hr : root z = a.word)
    (hi : i z = r.val) : priceAt 0 root i z = rat (a.ξ r) := by
  have he := coordinateAt_correct a.v a.δ a.P (a.coord ∘ (stateCode N).symm) z root
    (fun z => size (root z) * size (root z) + 0 * size (root z) + i z)
    (stateCode N (.inr (.inl r))) hr (by
      simp [hr, hi, stateCode, finSumFinEquiv, Nat.add_comm])
  simpa [priceAt, PacketData.coord] using he

private theorem columnPriceAt_exact {N : ℕ} (a : PacketData N) (z : Word)
    (root : Word → Word) (i : Word → ℕ) (g : Fin N) (hr : root z = a.word)
    (hi : i z = g.val) : priceAt 1 root i z = rat (a.p g) := by
  have he := coordinateAt_correct a.v a.δ a.P (a.coord ∘ (stateCode N).symm) z root
    (fun z => size (root z) * size (root z) + 1 * size (root z) + i z)
    (stateCode N (.inr (.inr (.inl g)))) hr (by
      simp [hr, hi, stateCode, finSumFinEquiv, Nat.add_assoc, Nat.add_comm]
      omega)
  simpa [priceAt, PacketData.coord] using he

private theorem weightAt_exact {N : ℕ} (a : PacketData N) (z : Word)
    (root : Word → Word) (i : Word → ℕ) (r : Fin N) (hr : root z = a.word)
    (hi : i z = r.val) : priceAt 2 root i z = rat (a.w r) := by
  have he := coordinateAt_correct a.v a.δ a.P (a.coord ∘ (stateCode N).symm) z root
    (fun z => size (root z) * size (root z) + 2 * size (root z) + i z)
    (stateCode N (.inr (.inr (.inr r)))) hr (by
      simp [hr, hi, stateCode, finSumFinEquiv, Nat.add_assoc, Nat.add_comm, Nat.mul_comm]
      omega)
  simpa [priceAt, PacketData.coord] using he

theorem sum_fin_exact {N : ℕ} (count : Word → ℕ) (entry : Word → Word) (z : Word)
    (f : Fin N → ℚ) (hsize : count z = N)
    (h : ∀ i : Fin N, entry (child z i.val) = rat (f i)) :
    RationalWordSumFP.sum count entry z = rat (∑ i, f i) := by
  let f' (i : ℕ) : ℚ := if hi : i < N then f ⟨i, hi⟩ else 0
  have h' (i : ℕ) (hi : i < count z) : entry (child z i) = rat (f' i) := by
    rw [hsize] at hi
    simpa only [f', dite_eq_left hi] using h ⟨i, hi⟩
  rw [RationalWordSumFP.sum_exact _ _ h', hsize, ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)

theorem allocationRaw_exact {N : ℕ} (a : PacketData N) (i g : Fin N) :
    allocationRaw (query a.word i g) =
      rat (a.x i g + a.w i * a.v i g - a.ξ i - a.p g) := by
  let u := query a.word i g
  have hu : base u = a.word := by simp [u, query, child, base]
  have hi : first u = i.val := by simp [u, query, child, first, idx]
  have hg : idx u = g.val := by simp [u, query, child, idx]
  change allocationRaw u = _
  rw [allocationRaw, allocationAt_exact a u _ _ _ i g hu hi hg,
    weightAt_exact a u _ _ i hu hi,
    valuationAt_correct a.v a.δ a.P (a.coord ∘ (stateCode N).symm) u _ _ _ i g hu hi hg,
    rowPriceAt_exact a u _ _ i hu hi, columnPriceAt_exact a u _ _ g hu hg]
  simp [run_rat, Op.eval]

theorem priceRaw_exact {N : ℕ} (a : PacketData N) (t : Fin N) (transpose : Bool) :
    priceRaw transpose (child a.word t.val) =
      rat (if transpose then a.p t + (∑ i, a.x i t) - 1
        else a.ξ t + (∑ g, a.x t g) - 1) := by
  let u := child a.word t.val
  have hh : ∀ j : Fin N, base (child u j) = a.word ∧
      first (child u j) = t.val ∧ idx (child u j) = j.val := by
    intro j
    simp [u, child, base, first, idx]
  have mass_exact : mass transpose u =
      rat (∑ j, if transpose then a.x j t else a.x t j) := by
    apply sum_fin_exact _ _ u _ (by simp [u, child, idxSize])
    intro j
    obtain ⟨hb, ht, hj⟩ := hh j
    cases transpose
    · exact allocationAt_exact a (child u j) base first idx t j hb ht hj
    · exact allocationAt_exact a (child u j) base idx first j t hb hj ht
  have hr : pairFst u = a.word := by simp [u, child]
  have ht : idx u = t.val := by simp [u, child, idx]
  change priceRaw transpose u = _
  rw [priceRaw, mass_exact]
  cases transpose
  · simp [rowPriceAt_exact a u _ _ t hr ht, run_rat, Op.eval]
  · simp [columnPriceAt_exact a u _ _ t hr ht, run_rat, Op.eval]

private theorem utility_exact {N : ℕ} (a : PacketData N) (i j : Fin N) :
    utility (query a.word i j) = rat (∑ g, a.x j g * a.v i g) := by
  let u := query a.word i j
  apply sum_fin_exact _ _ u _ (by simp [querySize, base, u, query, child])
  intro g
  let t := child u g.val
  have hr : (base ∘ pairFst) t = a.word := by simp [t, u, base, query, child]
  have hi : (first ∘ pairFst) t = i.val := by simp [t, u, query, child, first, idx]
  have hj : (idx ∘ pairFst) t = j.val := by simp [t, u, query, child, idx]
  have hg : idx t = g.val := by simp [t, child, idx]
  change utilityTerm t = _
  rw [utilityTerm, allocationAt_exact a t _ _ _ j g hr hj hg,
    valuationAt_correct a.v a.δ a.P (a.coord ∘ (stateCode N).symm) t _ _ _ i g hr hi hg]
  simp [run_rat, Op.eval]

theorem rawEnvy_exact {N : ℕ} (a : PacketData N) (i j : Fin N) :
    rawEnvy (query a.word i j) =
      rat ((∑ g, a.x j g * a.v i g) - ∑ g, a.x i g * a.v i g) := by
  have hu : own (query a.word i j) = query a.word i i := by simp [own, query, child, first, idx]
  rw [rawEnvy, hu, utility_exact, utility_exact, run_rat]
  rfl

private theorem arc_exact {N : ℕ} (a : PacketData N) (i j : Fin N) :
    arc (query a.word i j) =
      rat (max 0 ((∑ g, a.x j g * a.v i g) - ∑ g, a.x i g * a.v i g)) := by
  classical
  rw [arc, rawEnvy_exact, RationalWordOrderFP.nonneg_exact]
  split_ifs with h
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

theorem weightRaw_exact {N : ℕ} (a : PacketData N) (i : Fin N) :
    weightRaw (child a.word i) =
      rat (a.w i + (∑ j, max 0 ((∑ g, a.x j g * a.v i g) - (∑ g, a.x i g * a.v i g))) -
        ∑ j, max 0 ((∑ g, a.x i g * a.v j g) - (∑ g, a.x j g * a.v j g))) := by
  let u := child a.word i.val
  have hsize : idxSize u = N := by simp [idxSize, u, child]
  have out : RationalWordSumFP.sum idxSize arc u =
      rat (∑ j, max 0 ((∑ g, a.x j g * a.v i g) - ∑ g, a.x i g * a.v i g)) := by
    apply sum_fin_exact _ _ u _ hsize
    intro j
    exact arc_exact a i j
  have into : RationalWordSumFP.sum idxSize (arc ∘ reverse) u =
      rat (∑ j, max 0 ((∑ g, a.x i g * a.v j g) - ∑ g, a.x j g * a.v j g)) := by
    apply sum_fin_exact _ _ u _ hsize
    intro j
    have hr : reverse (child u j.val) = query a.word j i := by
      simp [reverse, query, base, u, first, idx, child]
    simpa only [Function.comp_apply, hr] using arc_exact a j i
  change weightRaw u = _
  rw [weightRaw, out, into, weightAt_exact a u pairFst idx i (by simp [u, child])
    (by simp [u, child, idx])]
  simp [run_rat, Op.eval]

end FairDivision.FE.MixedManna.DivisibleMembership.SquareUpdateWords
