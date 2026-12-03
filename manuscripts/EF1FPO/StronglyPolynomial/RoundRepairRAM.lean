import EF1FPO.Core.RoundKernel
import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess
import OAI.Optimization.LinearProgramming.RAM.Array

/-! Fixed native scans implementing the first supported repair transfer. -/
set_option autoImplicit false

namespace EF1FPO.V5RoundRepairRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open scoped BigOperators
open RoundKernel (owner spent transferCandidates repairStep)
open RoundData (Packed price)

abbrev Safe (W : ℕ) := Memory.AllData (fun q => ratBits q ≤ W)

structure Bases where
  prices : ℕ
  cover : ℕ
  owners : ℕ

structure Layout (d : Packed) (b : Bases) (s : Memory ℚ) : Prop where
  goods : s.index 9 = d.goods
  pricePtr : s.index 12 = b.prices
  coverPtr : s.index 53 = b.cover
  ownerPtr : s.index 54 = b.owners
  clear : 4 ≤ b.prices
  price_before : b.prices + d.goods ≤ b.cover
  cover_before : b.cover + d.goods ≤ b.owners

def PricesAt (d : Packed) (b : Bases) (s : Memory ℚ) : Prop :=
  ∀ g < d.goods, s.data (b.prices+g) = price d g

def OwnersAt (d : Packed) (base : ℕ) (xs : List ℕ) (s : Memory ℚ) : Prop :=
  ∀ g < d.goods, s.data (base+g) = (owner d xs g : ℚ)

def DataFrame (d : Packed) (b : Bases) (s t : Memory ℚ) : Prop :=
  ∀ r, 4 ≤ r → (r < b.owners ∨ b.owners + d.goods ≤ r) → t.data r = s.data r

def IndexFrame (s t : Memory ℚ) : Prop := ∀ r, r < 14 ∨ 21 < r → t.index r = s.index r

def DriverIndexFrame (s t : Memory ℚ) : Prop := ∀ r, r < 14 ∨ 22 < r → t.index r = s.index r

def prefixSpend (d : Packed) (xs : List ℕ) (i j : ℕ) : ℚ :=
  ∑ g ∈ Finset.range j, if owner d xs g = i then price d g else 0

def Room (d : Packed) (W : ℕ) : Prop :=
  ratBits 0 ≤ W ∧ ratBits 1 ≤ W ∧ ∀ (xs : List ℕ) (i j : ℕ), j ≤ d.goods →
    ratBits (prefixSpend d xs i j) ≤ W

/-- Threshold 1, partial spending, queried covering label and current value use
    scalar cells 0, 1, 2, 3. The inner scan does not convert labels to addresses. -/
def sumIfOwned : Block := .branch (.scalarLT 3 2) .skip
  (.branch (.scalarLT 2 3) .skip (.straight [.load 3 21, .add 1 1 3]))
def spendTick : Block := .seq (.op (.load 3 20))
  (.seq sumIfOwned (.straight [.incr 20 20, .incr 21 21]))
def spendBlock : Block := .seq (.straight [.const 1 0, .addrCopy 20 54, .addrCopy 21 12])
  (.forRange 19 9 spendTick)
def take : Block := .seq spendBlock
  (.branch (.scalarLT 1 0) (.straight [.store 15 2, .addrConst 17 1]) .skip)
def compareOwners : Block := .branch (.scalarLT 3 2) take (.branch (.scalarLT 2 3) take .skip)
def active : Block := .seq (.straight [.load 2 16, .load 3 15]) compareOwners
def tick : Block := .seq (.branch (.addrLT 17 18) active .skip)
  (.straight [.incr 15 15, .incr 16 16])
def stepBlock : Block := .seq
  (.straight [.const 0 1, .addrConst 17 0, .addrConst 18 1, .addrCopy 15 54, .addrCopy 16 53])
  (.forRange 14 9 tick)
def driverBlock : Block := .forRange 22 9 stepBlock
def stepFragment : Fragment := .ofBlock stepBlock
def driverFragment : Fragment := .ofBlock driverBlock

def spendCost (m : ℕ) : ℕ := 12*m+5
def stepCost (m : ℕ) : ℕ := m*(spendCost m+20)+7
def driverCost (m : ℕ) : ℕ := m*(stepCost m+3)+2


instance : stepFragment.FixedAccess := by unfold stepFragment; infer_instance
instance : driverFragment.FixedAccess := by unfold driverFragment; infer_instance

private theorem partial_succ (d : Packed) (xs : List ℕ) (i j : ℕ) :
    prefixSpend d xs i (j+1) = prefixSpend d xs i j + if owner d xs j = i then price d j else 0 := by
  simp only [prefixSpend, Finset.sum_range_succ]

private theorem partial_list (d : Packed) (xs : List ℕ) (i j : ℕ) :
    prefixSpend d xs i j = ((List.range j).map (fun g => if owner d xs g = i then price d g else 0)).sum := by
  induction j with
  | zero => simp [prefixSpend]
  | succ j ih => rw [partial_succ, ih, List.range_succ]; simp

private theorem partial_end (d : Packed) (xs : List ℕ) (i : ℕ) :
    prefixSpend d xs i d.goods = spent d xs i := partial_list d xs i _

theorem room_of_height (d : Packed) (L W : ℕ) (h0 : ratBits 0 ≤ W) (h1 : ratBits 1 ≤ W)
    (hp : ∀ g < d.goods, 0 ≤ price d g ∧ V5RamSize.Height L (price d g))
    (hw : 3 + 2 * (L * (d.goods + 1) + d.goods) ≤ W) : Room d W := by
  refine ⟨h0,h1,fun xs i j hj => ?_⟩
  have h := V5RamSize.height_sum_nonneg (Finset.range j)
    (fun g => if owner d xs g = i then price d g else 0) (L := L) (by
      intro g hg
      by_cases e : owner d xs g = i
      · simpa [e] using hp g ((Finset.mem_range.mp hg).trans_le hj)
      · have hz : V5RamSize.Height 0 (0 : ℚ) := by unfold V5RamSize.Height; decide
        simp only [ite_eq_right e]
        exact ⟨le_rfl, hz.mono (Nat.zero_le L)⟩)
  rw [Finset.card_range] at h
  apply (h.mono ?_).ratBits.trans hw
  exact Nat.add_le_add (Nat.mul_le_mul_left L (Nat.add_le_add_right hj 1)) hj

private theorem sum_correct (W : ℕ) (s : Memory ℚ) (hs : Safe W s)
    (hadd : s.data 3 = s.data 2 → ratBits (s.data 1 + s.data (s.index 21)) ≤ W) :
    ∃ t k, k ≤ 5 ∧ Block.Eval (Safe W) sumIfOwned s k t ∧ t.index = s.index ∧
      t.data 1 = s.data 1 + (if s.data 3 = s.data 2 then s.data (s.index 21) else 0) ∧
      ∀ r, r ≠ 1 → r ≠ 3 → t.data r = s.data r := by
  by_cases hl : s.data 3 < s.data 2
  · refine ⟨s,2,by decide, .branchTrue (by simp [Cond.test, hl]) (.skip hs),rfl,?_,fun _ _ _ => rfl⟩
    simp [hl.ne]
  · by_cases hr : s.data 2 < s.data 3
    · refine ⟨s,3,by decide,.branchFalse (by simp [Cond.test, hl])
        (.branchTrue (by simp [Cond.test, hr]) (.skip hs)),rfl,?_,fun _ _ _ => rfl⟩
      simp [hr.ne.symm]
    · have he : s.data 3 = s.data 2 := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      let u := s.putData 3 (s.data (s.index 21))
      let t := u.putData 1 (u.data 1 + u.data 3)
      have hu : Safe W u := hs.putData 3 (hs _)
      have ht : Safe W t := hu.putData 1 (by simpa [u] using hadd he)
      have e := (op_load s 3 21 hs hu).seq ((op_add u 1 1 3 hu ht).seq (.skip ht))
      refine ⟨t,4,by decide,.branchFalse (by simp [Cond.test, hl])
        (.branchFalse (by simp [Cond.test, hr]) e),rfl,?_,?_⟩
      · simp [t,u,he]
      · intro r h1 h3
        simp [t,u,h1,h3]

private structure SpendInv (d : Packed) (b : Bases) (xs : List ℕ) (i W : ℕ)
    (s : Memory ℚ) (j : ℕ) (u : Memory ℚ) : Prop where
  safe : Safe W u
  count : u.index 19 = j
  ownerPtr : u.index 20 = b.owners + j
  pricePtr : u.index 21 = b.prices + j
  sum : u.data 1 = prefixSpend d xs i j
  dataFrame : ∀ r, r ≠ 1 → r ≠ 3 → u.data r = s.data r
  indexFrame : ∀ r, r ≠ 19 → r ≠ 20 → r ≠ 21 → u.index r = s.index r

private theorem spend_correct (d : Packed) (b : Bases) (xs : List ℕ) (i W : ℕ)
    (s : Memory ℚ) (hl : Layout d b s) (hs : Safe W s) (room : Room d W)
    (prices : PricesAt d b s) (owners : OwnersAt d b.owners xs s) (target : s.data 2 = (i : ℚ)) :
    ∃ t k, k ≤ spendCost d.goods ∧ Block.Eval (Safe W) spendBlock s k t ∧
      t.data 1 = spent d xs i ∧
      (∀ r, r ≠ 1 → r ≠ 3 → t.data r = s.data r) ∧
      ∀ r, r ≠ 19 → r ≠ 20 → r ≠ 21 → t.index r = s.index r := by
  let a := s.putData 1 0
  let x := a.putIndex 20 (a.index 54)
  let y := x.putIndex 21 (x.index 12)
  have ha : Safe W a := hs.putData 1 room.1
  have hx : Safe W x := ha
  have hy : Safe W y := hx
  have initEval : Block.Eval (Safe W) (.straight [.const 1 0, .addrCopy 20 54, .addrCopy 21 12]) s 3 y :=
    (op_const s 1 0 hs ha).seq ((op_addrCopy a 20 54 ha hx).seq
      ((op_addrCopy x 21 12 hx hy).seq (.skip hy)))
  let I := SpendInv d b xs i W s
  have hinit : I 0 (y.putIndex 19 0) := by
    refine ⟨hy,by simp,by simp [y,x,a,hl.ownerPtr],by simp [y,x,a,hl.pricePtr],by simp [prefixSpend,y,x,a],?_,?_⟩
    · intro r h1 _; simp [y,x,a,h1]
    · intro r h19 h20 h21; simp [y,x,a,h19,h20,h21]
  obtain ⟨t,k,hk,run,inv⟩ := Block.Eval.forRange_invariant 19 9 d.goods 9 I y hy hinit (by
    intro j u h; exact ⟨h.safe,h.count,(h.indexFrame 9 (by decide) (by decide) (by decide)).trans hl.goods⟩) (by
    intro j hj u hu
    have oLow : 4 ≤ b.owners+j := by have := hl.clear; have := hl.price_before; have := hl.cover_before; omega
    have pLow : 4 ≤ b.prices+j := by have := hl.clear; omega
    have ho : u.data (u.index 20) = (owner d xs j : ℚ) := by
      rw [hu.ownerPtr, hu.dataFrame _ (by omega) (by omega), owners j hj]
    have hp : u.data (u.index 21) = price d j := by
      rw [hu.pricePtr, hu.dataFrame _ (by omega) (by omega), prices j hj]
    have htarget : u.data 2 = (i : ℚ) := (hu.dataFrame 2 (by decide) (by decide)).trans target
    let a := u.putData 3 (u.data (u.index 20))
    have ha : Safe W a := hu.safe.putData 3 (hu.safe _)
    have load := op_load u 3 20 hu.safe ha
    have hmatch : a.data 3 = a.data 2 ↔ owner d xs j = i := by simp [a,ho,htarget]
    have addSafe (e : a.data 3 = a.data 2) : ratBits (a.data 1 + a.data (a.index 21)) ≤ W := by
      have yes := hmatch.mp e
      have haddr : u.index 21 ≠ 3 := by rw [hu.pricePtr]; omega
      have hpart := room.2.2 xs i (j+1) (by omega)
      rw [partial_succ, ite_eq_left yes] at hpart
      simpa [a,haddr,hu.sum,hp] using hpart
    obtain ⟨v,c,hc,er,hvi,hvs,hvd⟩ := sum_correct W a ha addSafe
    let v₁ := v.putIndex 20 (v.index 20+1)
    let v₂ := v₁.putIndex 21 (v₁.index 21+1)
    have hv : Safe W v := er.safe_end
    have hv₁ : Safe W v₁ := hv
    have hv₂ : Safe W v₂ := hv₁
    have move := (op_incr v 20 20 hv hv₁).seq ((op_incr v₁ 21 21 hv₁ hv₂).seq (.skip hv₂))
    refine ⟨v₂,1+(c+2),by omega,load.seq (er.seq move),⟨hv₂,?_,?_,?_,?_,?_,?_⟩⟩
    · simp [v₂,v₁,hvi,a,hu.count]
    · simp [v₂,v₁,hvi,a,hu.ownerPtr,Nat.add_assoc]
    · simp [v₂,v₁,hvi,a,hu.pricePtr,Nat.add_assoc]
    · have haddr : u.index 21 ≠ 3 := by rw [hu.pricePtr]; omega
      simp only [hmatch] at hvs
      simpa [v₂,v₁,a,haddr,hu.sum,hp,partial_succ] using hvs
    · intro r h1 h3
      exact (hvd r h1 h3).trans ((Memory.putData_ne _ h3 _).trans (hu.dataFrame r h1 h3))
    · intro r h19 h20 h21
      simp [v₂,v₁,h19,h20,h21,hvi,a,hu.indexFrame r h19 h20 h21])
  refine ⟨t,3+k,by unfold spendCost; omega,initEval.seq run,?_,inv.dataFrame,inv.indexFrame⟩
  simpa only [partial_end] using inv.sum


private def qualifies (d : Packed) (cover xs : List ℕ) (g : ℕ) : Bool :=
  decide (owner d xs g ≠ owner d cover g) && decide (spent d xs (owner d cover g) < 1)

private def chosen (d : Packed) (cover xs : List ℕ) (j : ℕ) : Option ℕ :=
  ((List.range j).filter (qualifies d cover xs)).head?

private def wrote (d : Packed) (cover xs : List ℕ) (g : Option ℕ) : List ℕ :=
  match g with | none => xs | some j => xs.set j (owner d cover j)

private theorem chosen_succ (d : Packed) (cover xs : List ℕ) (j : ℕ) :
    chosen d cover xs (j+1) = (chosen d cover xs j).or (if qualifies d cover xs j then some j else none) := by
  unfold chosen
  rw [List.range_succ, List.filter_append, List.head?_append]
  cases h : qualifies d cover xs j <;> simp [h]

private theorem repair_eq (d : Packed) (cover xs : List ℕ) :
    repairStep d cover xs = wrote d cover xs (chosen d cover xs d.goods) := by
  have eq : chosen d cover xs d.goods = (transferCandidates d cover xs).head? := rfl
  rw [eq]
  unfold repairStep
  cases transferCandidates d cover xs <;> simp [wrote]

private theorem repair_length (d : Packed) (cover xs : List ℕ) : (repairStep d cover xs).length = xs.length := by
  rw [repair_eq]
  cases chosen d cover xs d.goods <;> simp [wrote]

private theorem owner_get (d : Packed) (xs : List ℕ) (g : ℕ) (hg : g < xs.length) :
    owner d xs g = xs[g] := by
  rw [RoundKernel.owner,PreparationMatrixWire.readCell,List.headD_eq_head?_getD,
    List.head?_drop,List.getElem?_eq_getElem hg,Option.getD_some]

private theorem owner_set (d : Packed) (xs : List ℕ) (g i j : ℕ) (hl : xs.length = d.goods)
    (hj : j < d.goods) : owner d (xs.set g i) j = if j = g then i else owner d xs j := by
  rw [owner_get d _ j (by simpa [hl] using hj), owner_get d xs j (by simpa [hl] using hj)]
  by_cases e : j = g
  · subst g; simp
  · simp [e, Ne.symm e]

private theorem layout_frame (d : Packed) (b : Bases) (s t : Memory ℚ)
    (hl : Layout d b s) (hf : IndexFrame s t) : Layout d b t :=
  ⟨(hf 9 (.inl (by decide))).trans hl.goods, (hf 12 (.inl (by decide))).trans hl.pricePtr,
    (hf 53 (.inr (by decide))).trans hl.coverPtr, (hf 54 (.inr (by decide))).trans hl.ownerPtr,
    hl.clear,hl.price_before,hl.cover_before⟩

private theorem price_frame (d : Packed) (b : Bases) (s t : Memory ℚ)
    (hl : Layout d b s) (hp : PricesAt d b s) (hf : DataFrame d b s t) : PricesAt d b t := by
  intro g hg
  have h₁ := hl.price_before
  have h₂ := hl.cover_before
  have h₃ := hl.clear
  exact (hf _ (by omega) (.inl (by omega))).trans (hp g hg)

private theorem cover_frame (d : Packed) (b : Bases) (cover : List ℕ) (s t : Memory ℚ)
    (hl : Layout d b s) (hc : OwnersAt d b.cover cover s) (hf : DataFrame d b s t) :
    OwnersAt d b.cover cover t := by
  intro g hg
  have h₁ := hl.price_before
  have h₂ := hl.cover_before
  have h₃ := hl.clear
  exact (hf _ (by omega) (.inl (by omega))).trans (hc g hg)

private structure Attempt (d : Packed) (b : Bases) (cover xs : List ℕ) (g : ℕ)
    (s t : Memory ℚ) (hit : Bool) : Prop where
  flag : t.index 17 = if hit then 1 else 0
  threshold : t.data 0 = s.data 0
  owners : OwnersAt d b.owners (wrote d cover xs (if hit then some g else none)) t
  dataFrame : DataFrame d b s t
  indexFrame : ∀ r, r ≠ 17 → r ≠ 19 → r ≠ 20 → r ≠ 21 → t.index r = s.index r

private theorem take_correct (d : Packed) (b : Bases) (cover xs : List ℕ) (g W : ℕ)
    (s : Memory ℚ) (hl : Layout d b s) (hs : Safe W s) (room : Room d W)
    (prices : PricesAt d b s) (owners : OwnersAt d b.owners xs s) (hx : xs.length = d.goods)
    (hg : g < d.goods) (ptr : s.index 15 = b.owners + g) (target : s.data 2 = (owner d cover g : ℚ))
    (thresh : s.data 0 = 1) (flag : s.index 17 = 0) :
    ∃ t k, k ≤ spendCost d.goods + 4 ∧ Block.Eval (Safe W) take s k t ∧
      Attempt d b cover xs g s t (decide (spent d xs (owner d cover g) < 1)) := by
  obtain ⟨v,k,hk,e,hvsum,hdata,hindex⟩ := spend_correct d b xs (owner d cover g) W s hl hs room prices owners target
  have hv : Safe W v := e.safe_end
  have hptr := (hindex 15 (by decide) (by decide) (by decide)).trans ptr
  have htarget := (hdata 2 (by decide) (by decide)).trans target
  have hth := (hdata 0 (by decide) (by decide)).trans thresh
  have hlow : 4 ≤ b.owners := by have := hl.price_before; have := hl.cover_before; have := hl.clear; omega
  by_cases hit : spent d xs (owner d cover g) < 1
  · let a := v.putData (v.index 15) (v.data 2)
    let t := a.putIndex 17 1
    have ha : Safe W a := hv.putData _ (hv _)
    have ht : Safe W t := ha
    have wr := (op_store v 15 2 hv ha).seq ((op_addrConst a 17 1 ha ht).seq (.skip ht))
    have test : (Cond.scalarLT 1 0).test v = true := by simp [Cond.test,hvsum,hth,hit]
    refine ⟨t,k+4,by omega,e.seq (.branchTrue test wr),?_⟩
    simp only [hit, decide_true]
    refine ⟨by simp [t],?_,?_,?_,?_⟩
    · have hne : 0 ≠ v.index 15 := by rw [hptr]; omega
      exact (Memory.putData_ne v hne _).trans (hdata 0 (by decide) (by decide))
    · intro j hj
      change a.data (b.owners+j) = (owner d (xs.set g (owner d cover g)) j : ℚ)
      rw [owner_set d xs g _ j hx hj]
      by_cases h : j = g
      · subst j
        simp [a,hptr,htarget]
      · have hne : b.owners+j ≠ v.index 15 := by rw [hptr]; omega
        rw [show a.data (b.owners+j) = v.data (b.owners+j) from Memory.putData_ne v hne _,
          hdata _ (by omega) (by omega), owners j hj, ite_eq_right h]
    · intro r hr hframe
      have hne : r ≠ v.index 15 := by rw [hptr]; rcases hframe with h | h <;> omega
      exact (Memory.putData_ne v hne _).trans (hdata r (by omega) (by omega))
    · intro r hf h19 h20 h21
      exact (Memory.putIndex_ne a hf _).trans (hindex r h19 h20 h21)
  · have test : (Cond.scalarLT 1 0).test v = false := by simp [Cond.test,hvsum,hth,hit]
    refine ⟨v,k+1,by omega,e.seq (.branchFalse test (.skip hv)),?_⟩
    simp only [hit, decide_false]
    refine ⟨(hindex 17 (by decide) (by decide) (by decide)).trans flag,
      hdata 0 (by decide) (by decide), ?_, fun r hr _ => hdata r (by omega) (by omega),
      fun r _ => hindex r⟩
    intro j hj
    exact (hdata _ (by omega) (by omega)).trans (owners j hj)

private theorem active_correct (d : Packed) (b : Bases) (cover xs : List ℕ) (g W : ℕ)
    (s : Memory ℚ) (hl : Layout d b s) (hs : Safe W s) (room : Room d W)
    (prices : PricesAt d b s) (coverAt : OwnersAt d b.cover cover s) (owners : OwnersAt d b.owners xs s)
    (hx : xs.length = d.goods) (hg : g < d.goods) (ptr : s.index 15 = b.owners+g)
    (cov : s.index 16 = b.cover+g) (thresh : s.data 0 = 1) (flag : s.index 17 = 0) :
    ∃ t k, k ≤ spendCost d.goods + 10 ∧ Block.Eval (Safe W) active s k t ∧
      Attempt d b cover xs g s t (qualifies d cover xs g) := by
  let a := s.putData 2 (s.data (s.index 16))
  let u := a.putData 3 (a.data (a.index 15))
  have ha : Safe W a := hs.putData 2 (hs _)
  have hu : Safe W u := ha.putData 3 (ha _)
  have init := (op_load s 2 16 hs ha).seq ((op_load a 3 15 ha hu).seq (.skip hu))
  have hcl : 4 ≤ b.cover := by have := hl.clear; have := hl.price_before; omega
  have hol : 4 ≤ b.owners := by have := hl.cover_before; omega
  have low (r : ℕ) (hr : 4 ≤ r) : u.data r = s.data r := by
    simp [u,a,show r≠2 by omega,show r≠3 by omega]
  have h2 : u.data 2 = (owner d cover g : ℚ) := by simp [u,a,cov,coverAt g hg]
  have h3 : u.data 3 = (owner d xs g : ℚ) := by
    have hne : b.owners + g ≠ 2 := by omega
    simp [u,a,ptr,hne,owners g hg]
  have th : u.data 0 = 1 := by simp [u,a,thresh]
  have hprice : PricesAt d b u := fun j hj => (low _ (by have := hl.clear; omega)).trans (prices j hj)
  have howner : OwnersAt d b.owners xs u := fun j hj => (low _ (by omega)).trans (owners j hj)
  by_cases e : owner d xs g = owner d cover g
  · have he : u.data 3 = u.data 2 := by rw [h2,h3,e]
    have exec : Block.Eval (Safe W) compareOwners u 2 u :=
      .branchFalse (by simp [Cond.test,he]) (.branchFalse (by simp [Cond.test,he]) (.skip hu))
    refine ⟨u,4,by omega,init.seq exec,?_⟩
    have hq : qualifies d cover xs g = false := by simp [qualifies,e]
    rw [hq]
    exact ⟨flag,by simp [u,a],howner,fun r hr _ => low r hr,fun _ _ _ _ _ => rfl⟩
  · have hlu := layout_frame d b s u hl (fun _ _ => rfl)
    obtain ⟨t,k,hk,run,out⟩ := take_correct d b cover xs g W u hlu hu room hprice howner hx hg ptr h2 th flag
    have hrun : ∃ j ≤ k+3, Block.Eval (Safe W) compareOwners u j t := by
      by_cases lt : u.data 3 < u.data 2
      · exact ⟨1+k+1,by omega,.branchTrue (by simp [Cond.test,lt]) run⟩
      · have gt : u.data 2 < u.data 3 := by
          apply lt_of_le_of_ne (le_of_not_gt lt)
          intro h
          exact e (by exact_mod_cast (h3.symm.trans (h.symm.trans h2)))
        exact ⟨1+(1+k+1),by omega,.branchFalse (by simp [Cond.test,lt])
          (.branchTrue (by simp [Cond.test,gt]) run)⟩
    obtain ⟨j,hj,ex⟩ := hrun
    refine ⟨t,2+j,by omega,init.seq ex,?_⟩
    have hq : qualifies d cover xs g = decide (spent d xs (owner d cover g) < 1) := by
      simp [qualifies,e]
    rw [hq]
    exact ⟨out.flag,out.threshold.trans (by simp [u,a]),out.owners,
      fun r hr hq => (out.dataFrame r hr hq).trans (low r hr),out.indexFrame⟩


private structure ScanInv (d : Packed) (b : Bases) (cover xs : List ℕ) (W : ℕ)
    (s : Memory ℚ) (j : ℕ) (u : Memory ℚ) : Prop where
  safe : Safe W u
  count : u.index 14 = j
  own : u.index 15 = b.owners+j
  cov : u.index 16 = b.cover+j
  flag : u.index 17 = if (chosen d cover xs j).isSome then 1 else 0
  oneReg : u.index 18 = 1
  threshold : u.data 0 = 1
  dataFrame : DataFrame d b s u
  indexFrame : IndexFrame s u
  values : OwnersAt d b.owners (wrote d cover xs (chosen d cover xs j)) u

private theorem step_eval (d : Packed) (b : Bases) (cover xs : List ℕ) (W : ℕ)
    (s : Memory ℚ) (hl : Layout d b s) (hs : Safe W s) (room : Room d W) (hp : PricesAt d b s)
    (hc : OwnersAt d b.cover cover s) (ho : OwnersAt d b.owners xs s) (hlen : xs.length = d.goods) :
    ∃ t k, k ≤ stepCost d.goods ∧ Block.Eval (Safe W) stepBlock s k t ∧ Layout d b t ∧
      OwnersAt d b.owners (repairStep d cover xs) t ∧ DataFrame d b s t ∧ IndexFrame s t := by
  let a := s.putData 0 1
  let a₁ := a.putIndex 17 0
  let a₂ := a₁.putIndex 18 1
  let a₃ := a₂.putIndex 15 (a₂.index 54)
  let v := a₃.putIndex 16 (a₃.index 53)
  have sa : Safe W a := hs.putData 0 room.2.1
  have sa₁ : Safe W a₁ := sa
  have sa₂ : Safe W a₂ := sa₁
  have sa₃ : Safe W a₃ := sa₂
  have sv : Safe W v := sa₃
  have setup : Block.Eval (Safe W) (.straight
      [.const 0 1,.addrConst 17 0,.addrConst 18 1,.addrCopy 15 54,.addrCopy 16 53]) s 5 v :=
    (op_const s 0 1 hs sa).seq ((op_addrConst a 17 0 sa sa₁).seq
      ((op_addrConst a₁ 18 1 sa₁ sa₂).seq ((op_addrCopy a₂ 15 54 sa₂ sa₃).seq
        ((op_addrCopy a₃ 16 53 sa₃ sv).seq (.skip sv)))))
  let I := ScanInv d b cover xs W s
  have olow : 4 ≤ b.owners := by have := hl.clear; have := hl.price_before; have := hl.cover_before; omega
  have hinit : I 0 (v.putIndex 14 0) := by
    refine ⟨sv,by simp,by simp [v,a₃,a₂,a₁,a,hl.ownerPtr],by simp [v,a₃,a₂,a₁,a,hl.coverPtr],
      by simp [chosen,v,a₃,a₂,a₁,a],by simp [v,a₃,a₂,a₁,a],by simp [v,a₃,a₂,a₁,a],?_,?_,?_⟩
    · intro r hr _
      simp [v,a₃,a₂,a₁,a,show r ≠ 0 by omega]
    · intro r hr
      have h14 : r ≠ 14 := by rcases hr with hr | hr <;> omega
      have h15 : r ≠ 15 := by rcases hr with hr | hr <;> omega
      have h16 : r ≠ 16 := by rcases hr with hr | hr <;> omega
      have h17 : r ≠ 17 := by rcases hr with hr | hr <;> omega
      have h18 : r ≠ 18 := by rcases hr with hr | hr <;> omega
      simp [v,a₃,a₂,a₁,a,h14,h15,h16,h17,h18]
    · intro g hg
      change a.data (b.owners+g) = (owner d xs g : ℚ)
      exact (Memory.putData_ne s (show b.owners+g ≠ 0 by omega) _).trans (ho g hg)
  obtain ⟨t,k,hk,run,inv⟩ := Block.Eval.forRange_invariant 14 9 d.goods (spendCost d.goods+17)
    I v sv hinit (by
      intro j u h; exact ⟨h.safe,h.count,(h.indexFrame 9 (.inl (by decide))).trans hl.goods⟩) (by
      intro j hj u hu
      have hlu := layout_frame d b s u hl hu.indexFrame
      have hpu := price_frame d b s u hl hp hu.dataFrame
      have hcu := cover_frame d b cover s u hl hc hu.dataFrame
      let guard := Cond.addrLT 17 18
      have choose : ∃ z c, c ≤ spendCost d.goods+15 ∧ Block.Eval (Safe W) (.branch guard active .skip) u c z ∧
          (∀ r, r ≠ 17 → r ≠ 19 → r ≠ 20 → r ≠ 21 → z.index r = u.index r) ∧
          z.index 17 = (if (chosen d cover xs (j+1)).isSome then 1 else 0) ∧ z.data 0 = 1 ∧
          OwnersAt d b.owners (wrote d cover xs (chosen d cover xs (j+1))) z ∧ DataFrame d b s z := by
        cases hsel : chosen d cover xs j with
        | some g =>
          have h17 : u.index 17 = 1 := by simpa [hsel] using hu.flag
          have hnext : chosen d cover xs (j+1) = some g := by simp [chosen_succ,hsel]
          have htest : guard.test u = false := by simp [guard,Cond.test,h17,hu.oneReg]
          refine ⟨u,1,by omega,.branchFalse htest (.skip hu.safe),fun _ _ _ _ _ => rfl,?_,hu.threshold,?_,hu.dataFrame⟩
          · simpa [hnext] using h17
          · simpa [hnext,hsel] using hu.values
        | none =>
          have h17 : u.index 17 = 0 := by simpa [hsel] using hu.flag
          have htest : guard.test u = true := by simp [guard,Cond.test,h17,hu.oneReg]
          have hou : OwnersAt d b.owners xs u := by simpa [hsel,wrote] using hu.values
          obtain ⟨z,c,hc,ex,out⟩ := active_correct d b cover xs j W u hlu hu.safe room hpu hcu hou hlen hj
            hu.own hu.cov hu.threshold h17
          have hnext : chosen d cover xs (j+1) = if qualifies d cover xs j then some j else none := by
            simp [chosen_succ,hsel]
          refine ⟨z,1+c+1,by omega,.branchTrue htest ex,out.indexFrame,?_,out.threshold.trans hu.threshold,?_,?_⟩
          · rw [hnext]; cases he : qualifies d cover xs j <;> simpa [he] using out.flag
          · simpa [hnext] using out.owners
          · intro r hr hF; exact (out.dataFrame r hr hF).trans (hu.dataFrame r hr hF)
      obtain ⟨z,c,hc,ex,hiz,h17,hth,hzo,hzd⟩ := choose
      let z₁ := z.putIndex 15 (z.index 15+1)
      let z₂ := z₁.putIndex 16 (z₁.index 16+1)
      have sz : Safe W z := ex.safe_end
      have sz₁ : Safe W z₁ := sz
      have sz₂ : Safe W z₂ := sz₁
      have move := (op_incr z 15 15 sz sz₁).seq ((op_incr z₁ 16 16 sz₁ sz₂).seq (.skip sz₂))
      refine ⟨z₂,c+2,by omega,ex.seq move,⟨sz₂,?_,?_,?_,?_,?_,hth,hzd,?_,hzo⟩⟩
      · simp [z₂,z₁,hiz 14 (by decide) (by decide) (by decide) (by decide),hu.count]
      · simp [z₂,z₁,hiz 15 (by decide) (by decide) (by decide) (by decide),hu.own,Nat.add_assoc]
      · simp [z₂,z₁,hiz 16 (by decide) (by decide) (by decide) (by decide),hu.cov,Nat.add_assoc]
      · simpa [z₂,z₁] using h17
      · simp [z₂,z₁,hiz 18 (by decide) (by decide) (by decide) (by decide),hu.oneReg]
      · intro r hr
        have h14 : r ≠ 14 := by rcases hr with hr | hr <;> omega
        have h15 : r ≠ 15 := by rcases hr with hr | hr <;> omega
        have h16 : r ≠ 16 := by rcases hr with hr | hr <;> omega
        have he := hiz r (by rcases hr with hr | hr <;> omega) (by rcases hr with hr | hr <;> omega)
          (by rcases hr with hr | hr <;> omega) (by rcases hr with hr | hr <;> omega)
        simp [z₂,z₁,h14,h15,h16,he,hu.indexFrame r hr])
  refine ⟨t,5+k,?_,setup.seq run,layout_frame d b s t hl inv.indexFrame,?_,inv.dataFrame,inv.indexFrame⟩
  · unfold stepCost
    rw [show spendCost d.goods+17+3 = spendCost d.goods+20 by omega] at hk
    omega
  · simpa only [repair_eq] using inv.values

theorem step_correct (d : Packed) (b : Bases) (cover xs : List ℕ) (W : ℕ) (s : Memory ℚ)
    (hl : Layout d b s) (hs : Safe W s) (room : Room d W) (hp : PricesAt d b s)
    (hc : OwnersAt d b.cover cover s) (ho : OwnersAt d b.owners xs s) (hlen : xs.length = d.goods) :
    ∃ t, stepFragment.Run (fun q => ratBits q ≤ W) s (stepCost d.goods) t ∧ Layout d b t ∧
      OwnersAt d b.owners (repairStep d cover xs) t ∧ DataFrame d b s t ∧ IndexFrame s t := by
  obtain ⟨t,k,hk,run,layout,hout,data,index⟩ := step_eval d b cover xs W s hl hs room hp hc ho hlen
  exact ⟨t,(Fragment.Run.ofBlock (P := fun q => ratBits q ≤ W) run).mono hk,layout,hout,data,index⟩

theorem driver_frame_correct (d : Packed) (b : Bases) (cover xs : List ℕ) (W : ℕ) (s : Memory ℚ)
    (hl : Layout d b s) (hs : Safe W s) (room : Room d W) (hp : PricesAt d b s)
    (hc : OwnersAt d b.cover cover s) (ho : OwnersAt d b.owners xs s) (hlen : xs.length = d.goods) :
    ∃ t, driverFragment.Run (fun q => ratBits q ≤ W) s (driverCost d.goods) t ∧ Layout d b t ∧
      OwnersAt d b.owners ((repairStep d cover)^[d.goods] xs) t ∧ DataFrame d b s t ∧ DriverIndexFrame s t := by
  let state (j : ℕ) := (repairStep d cover)^[j] xs
  have st (j : ℕ) : state (j+1) = repairStep d cover (state j) := Function.iterate_succ_apply' ..
  have len (j : ℕ) : (state j).length = d.goods := by
    induction j with
    | zero => exact hlen
    | succ j ih => rw [st, repair_length, ih]
  let I (j : ℕ) (t : Memory ℚ) := Safe W t ∧ Layout d b t ∧ t.index 22 = j ∧
    OwnersAt d b.owners (state j) t ∧ DataFrame d b s t ∧ DriverIndexFrame s t
  have init : I 0 (s.putIndex 22 0) := by
    refine ⟨hs,⟨?_,?_,?_,?_,hl.clear,hl.price_before,hl.cover_before⟩,by simp,ho,fun _ _ _ => rfl, ?_⟩
    · simpa using hl.goods
    · simpa using hl.pricePtr
    · simpa using hl.coverPtr
    · simpa using hl.ownerPtr
    · intro r hr
      exact Memory.putIndex_ne s (by rcases hr with hr | hr <;> omega) _
  obtain ⟨t,k,hk,run,hout⟩ := Block.Eval.forRange_invariant 22 9 d.goods (stepCost d.goods) I s hs init
    (by intro j u hu; exact ⟨hu.1,hu.2.2.1,hu.2.1.goods⟩) (by
      intro j _ u hu
      obtain ⟨hS,hL,hj,hod,hfr,hif⟩ := hu
      obtain ⟨z,k,hk,run,hz,hzo,hzd,hzi⟩ := step_eval d b cover (state j) W u hL hS room
        (price_frame d b s u hl hp hfr) (cover_frame d b cover s u hl hc hfr) hod (len j)
      refine ⟨z,k,hk,run,run.safe_end,⟨?_,?_,?_,?_,hz.clear,hz.price_before,hz.cover_before⟩,?_,?_,?_,?_⟩
      · simpa using hz.goods
      · simpa using hz.pricePtr
      · simpa using hz.coverPtr
      · simpa using hz.ownerPtr
      · simp [hzi 22 (.inr (by decide)),hj]
      · intro g hg; simpa only [st, Memory.putIndex_data] using hzo g hg
      · intro r hr hf; exact (hzd r hr hf).trans (hfr r hr hf)
      · intro r hr
        have hr' : r < 14 ∨ 21 < r := by
          rcases hr with ha | hb
          · exact Or.inl ha
          · exact Or.inr (by omega)
        exact (Memory.putIndex_ne z (by rcases hr with ha | hb <;> omega) _).trans
          ((hzi r hr').trans (hif r hr)))
  exact ⟨t,(Fragment.Run.ofBlock (P := fun q => ratBits q ≤ W) run).mono hk,hout.2.1,hout.2.2.2.1,hout.2.2.2.2⟩

theorem driver_correct (d : Packed) (b : Bases) (cover xs : List ℕ) (W : ℕ) (s : Memory ℚ)
    (hl : Layout d b s) (hs : Safe W s) (room : Room d W) (hp : PricesAt d b s)
    (hc : OwnersAt d b.cover cover s) (ho : OwnersAt d b.owners xs s) (hlen : xs.length = d.goods) :
    ∃ t, driverFragment.Run (fun q => ratBits q ≤ W) s (driverCost d.goods) t ∧ Layout d b t ∧
      OwnersAt d b.owners ((repairStep d cover)^[d.goods] xs) t ∧ DataFrame d b s t := by
  obtain ⟨t,run,layout,owners,frame,_⟩ := driver_frame_correct d b cover xs W s hl hs room hp hc ho hlen
  exact ⟨t,run,layout,owners,frame⟩

/-- Attach the independently computed leaf outputs without re-running them. -/
theorem roundOwners_correct (d : Packed) (b : Bases) (W : ℕ) (s : Memory ℚ)
    (hl : Layout d b s) (hs : Safe W s) (room : Room d W) (hp : PricesAt d b s)
    (hc : OwnersAt d b.cover (RoundKernel.leafOutput false d).2 s)
    (ho : OwnersAt d b.owners (RoundKernel.leafOutput true d).2 s)
    (hlen : (RoundKernel.leafOutput true d).2.length = d.goods) :
    ∃ t, driverFragment.Run (fun q => ratBits q ≤ W) s (driverCost d.goods) t ∧ Layout d b t ∧
      OwnersAt d b.owners (RoundKernel.roundOwners d) t ∧ DataFrame d b s t ∧ DriverIndexFrame s t :=
  driver_frame_correct d b _ _ W s hl hs room hp hc ho hlen


/-- The verified price writer uses this dense readout for `Packed.prices`. -/
theorem prices_of_dense_readout (d : Packed) (b : Bases) (s : Memory ℚ)
    (h : d.prices = (List.range d.goods).map (fun g => s.data (b.prices+g))) : PricesAt d b s := by
  intro g hg
  unfold RoundData.price PreparationMatrixWire.readCell
  rw [h, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_eq_getElem (by simpa using hg), Option.getD_some]
  simp

theorem cost_bound (n m : ℕ) : driverCost m ≤ RAM.polyBound 49 3 (n+m) := by
  let N := n+m+1
  have hm : m ≤ N := by dsimp [N]; omega
  have hp : 1 ≤ N := by dsimp [N]; omega
  have hm₃ : m*m*m ≤ N^3 := by rw [pow_succ,pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm
  have hm₂ : m*m ≤ N^3 := by
    rw [pow_succ,pow_two]; simpa using Nat.mul_le_mul (Nat.mul_le_mul hm hm) hp
  have hm₁ : m ≤ N^3 := by
    rw [pow_succ,pow_two]; simpa using Nat.mul_le_mul (Nat.mul_le_mul hm hp) hp
  have h₁ : 1 ≤ N^3 := Nat.one_le_pow 3 _ (by omega)
  unfold RAM.polyBound
  change _ ≤ 49*N^3
  calc
    _ = 12*(m*m*m)+25*(m*m)+10*m+2*1 := by unfold driverCost stepCost spendCost; ring
    _ ≤ 12*N^3+25*N^3+10*N^3+2*N^3 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hm₃)
        (Nat.mul_le_mul_left _ hm₂)) (Nat.mul_le_mul_left _ hm₁)) (Nat.mul_le_mul_left _ h₁)
    _ = _ := by ring

end EF1FPO.V5RoundRepairRAM
