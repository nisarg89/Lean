import AdditamentCore.Proofs.Computation.Contract
import Algorithms.BudgetThreshold
import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.RAM.Loops

/-! The finite RAM subroutine for the next infeasible integral budget. -/

set_option autoImplicit false

namespace AdditamentPB
namespace ThresholdRAM

open OAI.Optimization.LinearProgramming
open Lean4CStheory.Algorithms.DynamicProgramming

/-- The output follows the election input and a fixed gap for scratch cells. -/
def resultAddress (n m : ℕ) : ℕ := 33 + m + n * m

/-- One bounded scalar work area above the output and the in-place Boolean subset-sum table. -/
def scratchEnd {n m : ℕ} (E : RationalElection n m) : ℕ :=
  resultAddress n m + 64 + (2 * E.budget + 1)

/-- Size bounds carried across every instruction of the structured block. -/
def Safe {n m : ℕ} (E : RationalElection n m) (sizeC sizeD : ℕ)
    (s : RAM.Memory ℚ) : Prop :=
  s.AllData (fun x => RAM.ratBits x ≤ RAM.polyBound sizeC sizeD (E.inputBits + E.budget)) ∧
    (∀ a, (s.index a).log2 ≤ RAM.polyBound sizeC sizeD (E.inputBits + E.budget)) ∧
    (E.unitCosts →
      s.AllData (fun x => RAM.ratBits x ≤ RAM.polyBound sizeC sizeD E.inputBits) ∧
        ∀ a, (s.index a).log2 ≤ RAM.polyBound sizeC sizeD E.inputBits)

namespace Address

def voters : ℕ := 0
def candidates : ℕ := 1
def output : ℕ := 2
def saved : ℕ := 3
def outer : ℕ := 4
def inner : ℕ := 5
def cost : ℕ := 6
def savedCost : ℕ := 7
def tableStart : ℕ := 8
def tableEnd : ℕ := 9
def target : ℕ := 10
def source : ℕ := 11
def scratchLimit : ℕ := 12

end Address

namespace Scalar

def budget : ℕ := 0
def zero : ℕ := 1
def one : ℕ := 2
def total : ℕ := 3
def nonunit : ℕ := 4
def best : ℕ := 5
def cost : ℕ := 6
def cutoff : ℕ := 7
def remaining : ℕ := 8
def offset : ℕ := 9
def oldCell : ℕ := 10
def shiftedCell : ℕ := 11
def selectedCost : ℕ := 12

end Scalar

private def outputPointer : RAM.Block :=
  .seq (.straight ([.addrCopy Address.output Address.candidates, .addrConst Address.outer 0] ++
      List.replicate 33 (.incr Address.output Address.output)))
    (.loop (.addrLT Address.outer Address.voters)
      (.seq (.op (.addrConst Address.inner 0))
        (.seq (.loop (.addrLT Address.inner Address.candidates)
          (.straight [.incr Address.output Address.output, .incr Address.inner Address.inner]))
          (.op (.incr Address.outer Address.outer)))))

private def saveRange (first count : ℕ) : RAM.Block :=
  .straight ((List.range' first count).flatMap fun r =>
    [.store Address.saved r, .incr Address.saved Address.saved])

/-- Keep a copy of the input values at all addresses ever written directly. -/
private def saveScalars : RAM.Block :=
  .seq (.op (.incr Address.saved Address.output)) (saveRange 0 16)

private def restoreRange (first count : ℕ) : RAM.Block :=
  .straight ((List.range' first count).flatMap fun r =>
    [.load r Address.saved, .incr Address.saved Address.saved])

private def restoreScalars : RAM.Block :=
  .seq (.op (.incr Address.saved Address.output)) (restoreRange 0 16)

private def readOriginalCost : RAM.Block :=
  .branch (.addrLT Address.cost Address.scratchLimit)
    (.op (.load Scalar.cost Address.savedCost)) (.op (.load Scalar.cost Address.cost))

private def candidatePrologue : RAM.Block :=
  .straight [.addrConst Address.outer 0, .addrConst Address.cost 1,
    .incr Address.savedCost Address.output, .incr Address.savedCost Address.savedCost]

private def candidateAdvance : RAM.Block :=
  .straight [.incr Address.outer Address.outer, .incr Address.cost Address.cost,
    .incr Address.savedCost Address.savedCost]

private def forCandidates (body : RAM.Block) : RAM.Block :=
  .seq candidatePrologue
    (.loop (.addrLT Address.outer Address.candidates)
      (.seq readOriginalCost (.seq body candidateAdvance)))

private def recordMinimum (candidate : ℕ) : RAM.Block :=
  .branch (.scalarLT Scalar.zero Scalar.best)
    (.branch (.scalarLT candidate Scalar.best) (.op (.copy Scalar.best candidate)) .skip)
    (.op (.copy Scalar.best candidate))

private def scanCostBody : RAM.Block :=
  .seq (.op (.add Scalar.total Scalar.total Scalar.cost))
    (.seq (.branch (.scalarLT Scalar.one Scalar.cost) (.op (.const Scalar.nonunit 1)) .skip)
      (.branch (.scalarLT Scalar.budget Scalar.cost) (recordMinimum Scalar.cost) .skip))

private def scanCosts : RAM.Block := forCandidates scanCostBody

private def initializeTable : RAM.Block :=
  .seq (.straight [.addrCopy Address.tableStart Address.saved,
      .addrCopy Address.tableEnd Address.saved, .store Address.tableEnd Scalar.one,
      .add Scalar.cutoff Scalar.budget Scalar.budget, .copy Scalar.remaining Scalar.cutoff])
    (.loop (.scalarLT Scalar.zero Scalar.remaining)
      (.straight [.incr Address.tableEnd Address.tableEnd, .store Address.tableEnd Scalar.zero,
        .sub Scalar.remaining Scalar.remaining Scalar.one]))

private def advancePointerInstr (up : Bool) (addr : ℕ) : RAM.Instr :=
  if up then .incr addr addr else .decr addr addr

private def advancePointer (up : Bool) (addr : ℕ) : RAM.Block :=
  .loop (.scalarLT Scalar.zero Scalar.offset)
    (.straight [advancePointerInstr up addr, .sub Scalar.offset Scalar.offset Scalar.one])

private def shiftCell : RAM.Block :=
  .seq (.straight [.load Scalar.oldCell Address.target, .load Scalar.shiftedCell Address.source])
    (.branch (.scalarLT Scalar.oldCell Scalar.shiftedCell)
      (.op (.store Address.target Scalar.shiftedCell)) .skip)

private def shiftSetup : RAM.Block :=
  .seq (.straight [.addrCopy Address.target Address.tableEnd,
      .addrCopy Address.source Address.tableEnd, .copy Scalar.offset Scalar.cost])
    (.seq (advancePointer false Address.source)
      (.straight [.sub Scalar.remaining Scalar.cutoff Scalar.cost,
        .add Scalar.remaining Scalar.remaining Scalar.one]))

private def shiftAdvance : RAM.Block :=
  .straight [.decr Address.target Address.target, .decr Address.source Address.source,
    .sub Scalar.remaining Scalar.remaining Scalar.one]

private def shiftLoop : RAM.Block :=
  .loop (.scalarLT Scalar.zero Scalar.remaining) (.seq shiftCell shiftAdvance)

/-- Starting from the highest cell prevents an item from being counted twice. -/
private def shiftTable : RAM.Block := .seq shiftSetup shiftLoop

private def scanSetup : RAM.Block :=
  .seq (.straight [.addrCopy Address.target Address.tableStart,
      .add Scalar.selectedCost Scalar.budget Scalar.one, .copy Scalar.offset Scalar.selectedCost])
    (.seq (advancePointer true Address.target) (.op (.copy Scalar.remaining Scalar.budget)))

private def scanAdvance : RAM.Block :=
  .straight [.incr Address.target Address.target, .add Scalar.selectedCost Scalar.selectedCost Scalar.one,
    .sub Scalar.remaining Scalar.remaining Scalar.one]

private def scanCell : RAM.Block :=
  .seq (.op (.load Scalar.oldCell Address.target))
    (.branch (.scalarLT Scalar.zero Scalar.oldCell) (recordMinimum Scalar.selectedCost) .skip)

private def scanLoop : RAM.Block :=
  .loop (.scalarLT Scalar.zero Scalar.remaining) (.seq scanCell scanAdvance)

private def scanTable : RAM.Block := .seq scanSetup scanLoop

private def tableCostBody : RAM.Block :=
  .branch (.scalarLT Scalar.cutoff Scalar.cost) .skip shiftTable

private def prepareSubset : RAM.Block :=
  .seq initializeTable (forCandidates tableCostBody)

private def generalThreshold : RAM.Block := .seq prepareSubset scanTable

private def initializeScan : RAM.Block :=
  .straight [.addrConst Address.scratchLimit 16, .const Scalar.zero 0, .const Scalar.one 1,
    .const Scalar.total 0, .const Scalar.nonunit 0, .const Scalar.best 0]

private def prepareInitial : RAM.Block :=
  .seq outputPointer (.seq saveScalars initializeScan)

private def prepare : RAM.Block := .seq prepareInitial scanCosts

private def compute : RAM.Block :=
  .branch (.scalarLT Scalar.budget Scalar.total)
    (.branch (.scalarLT Scalar.zero Scalar.nonunit) generalThreshold
      (.op (.add Scalar.best Scalar.budget Scalar.one))) .skip

/-- One fixed code block for integral and unit-cost elections. -/
def thresholdBlock : RAM.Block :=
  .seq prepare (.seq compute (.seq (.op (.store Address.output Scalar.best)) restoreScalars))

private def AddressSafe (initial : RAM.Memory ℚ) (cap : ℕ)
    (s : RAM.Memory ℚ) : Prop :=
  s.data = initial.data ∧ ∀ a, s.index a ≤ cap

private theorem AddressSafe.putIndex {initial s : RAM.Memory ℚ} {cap : ℕ}
    (h : AddressSafe initial cap s) (a v : ℕ) (hv : v ≤ cap) :
    AddressSafe initial cap (s.putIndex a v) := by
  refine ⟨h.1, fun x => ?_⟩
  by_cases hx : x = a
  · simpa [RAM.Memory.putIndex, hx] using hv
  · simpa [RAM.Memory.putIndex, hx] using h.2 x

private theorem advance_correct (initial s : RAM.Memory ℚ) (cap a count : ℕ)
    (hs : AddressSafe initial cap s) (hroom : s.index a + count ≤ cap) :
    ∃ t, RAM.Block.Eval (AddressSafe initial cap)
      (.straight (List.replicate count (.incr a a))) s count t ∧
      t.index a = s.index a + count ∧
      ∀ r, r ≠ a → t.index r = s.index r := by
  induction count generalizing s with
  | zero => exact ⟨s, .skip hs, by simp, fun _ _ => rfl⟩
  | succ count ih =>
      let u := s.putIndex a (s.index a + 1)
      have hu : AddressSafe initial cap u := hs.putIndex a _ (by omega)
      have hstep := RAM.Block.Eval.op_incr s a a hs hu
      have hsum : u.index a + count ≤ cap := by
        simpa [u, RAM.Memory.putIndex, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using hroom
      obtain ⟨t, hrest, hi, hframe⟩ := ih u hu hsum
      refine ⟨t, ?_, ?_, fun r hr => ?_⟩
      · simpa [RAM.Block.straight, List.replicate_succ, Nat.one_add] using hstep.seq hrest
      · simpa [u, RAM.Memory.putIndex, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
      · simpa [u, RAM.Memory.putIndex, hr] using hframe r hr

/-- The initial address computation uses nested counted increments and never changes scalar data. -/
theorem outputPointer_correct {n m : ℕ} (E : RationalElection n m) :
    ∃ t : RAM.Memory ℚ,
      RAM.Block.Eval (AddressSafe E.ramStart.memory (resultAddress n m))
        outputPointer E.ramStart.memory (35 + n * (4 * m + 5) + 1) t ∧
      t.index Address.output = resultAddress n m ∧
      t.data = E.ramStart.data ∧
      (∀ a, a ≠ Address.output → a ≠ Address.outer → a ≠ Address.inner →
        t.index a = E.ramStart.index a) := by
  let start := E.ramStart.memory
  let cap := resultAddress n m
  let SafeHere := AddressSafe start cap
  have hdimN : start.index Address.voters = n := rfl
  have hdimM : start.index Address.candidates = m := rfl
  have hcapN : n ≤ cap := by
    have hp := Nat.mul_le_mul_left n (show 1 ≤ m from E.candidates_pos)
    simp only [Nat.mul_one] at hp
    dsimp [cap, resultAddress]
    omega
  have hcapM : m ≤ cap := by dsimp [cap, resultAddress]; omega
  have hbase : 33 + m ≤ cap := by dsimp [cap, resultAddress]; omega
  have hstart : SafeHere start := by
    refine ⟨rfl, fun a => ?_⟩
    rcases a with _ | _ | a
    · exact hcapN
    · exact hcapM
    · change 0 ≤ cap
      exact Nat.zero_le _
  let s1 := start.putIndex Address.output m
  let s2 := s1.putIndex Address.outer 0
  have hs1 : SafeHere s1 := hstart.putIndex _ _ hcapM
  have hs2 : SafeHere s2 := hs1.putIndex _ _ (Nat.zero_le cap)
  have hstep1 : RAM.Block.Eval SafeHere (.op (.addrCopy Address.output Address.candidates)) start 1 s1 := by
    simpa only [s1, ← hdimM] using RAM.Block.Eval.op_addrCopy start Address.output Address.candidates hstart hs1
  have hstep2 := RAM.Block.Eval.op_addrConst s1 Address.outer 0 hs1 hs2
  have hs2ptr : s2.index Address.output = m := by simp [s2, s1, RAM.Memory.putIndex,
    Address.output, Address.outer]
  obtain ⟨s3, hstep3, hptr3, hframe3⟩ := advance_correct start s2 cap Address.output 33 hs2
    (by rw [hs2ptr]; omega)
  have hpre : RAM.Block.Eval SafeHere
      (.straight ([.addrCopy Address.output Address.candidates, .addrConst Address.outer 0] ++
        List.replicate 33 (.incr Address.output Address.output))) start 35 s3 := by
    simpa only [List.cons_append, List.nil_append, RAM.Block.straight] using hstep1.seq (hstep2.seq hstep3)
  let Inner := RAM.Block.loop (.addrLT Address.inner Address.candidates)
    (.straight [.incr Address.output Address.output, .incr Address.inner Address.inner])
  let Body := RAM.Block.seq (.op (.addrConst Address.inner 0))
    (.seq Inner (.op (.incr Address.outer Address.outer)))
  let Unchanged (s : RAM.Memory ℚ) := ∀ a, a ≠ Address.output → a ≠ Address.outer →
    a ≠ Address.inner → s.index a = start.index a
  let Inv (i : ℕ) (s : RAM.Memory ℚ) :=
    SafeHere s ∧ Unchanged s ∧ s.index Address.outer = i ∧
      s.index Address.output = 33 + m + i * m
  have hkeep3 : Unchanged s3 := by
    intro a hp ho _
    rw [hframe3 a hp]
    simp [s2, s1, RAM.Memory.putIndex, hp, ho]
  have hInv0 : Inv 0 s3 := by
    refine ⟨hpre.safe_end, hkeep3, ?_, ?_⟩
    · rw [hframe3 Address.outer (by decide)]
      simp [s2, RAM.Memory.putIndex]
    · rw [hptr3, hs2ptr]
      omega
  have hcpu : ∀ i < n, ∀ s, Inv i s →
      (RAM.Cond.addrLT Address.outer Address.voters).test s = true ∧
        ∃ t, RAM.Block.Eval SafeHere Body s (4*m+3) t ∧ Inv (i+1) t := by
    intro i hi s h
    obtain ⟨hs, hframe, houter, hptr⟩ := h
    have hnreg : s.index Address.voters = n :=
      (hframe _ (by decide) (by decide) (by decide)).trans hdimN
    refine ⟨by simp [RAM.Cond.test, houter, hnreg, hi], ?_⟩
    let origin := 33 + m + i * m
    have hcapStep : origin + m ≤ cap := by
      have hi' := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hi'
      dsimp [origin, cap, resultAddress]
      omega
    let u := s.putIndex Address.inner 0
    have hu : SafeHere u := hs.putIndex _ _ (Nat.zero_le cap)
    have eU := RAM.Block.Eval.op_addrConst s Address.inner 0 hs hu
    let J (j : ℕ) (v : RAM.Memory ℚ) :=
      SafeHere v ∧ Unchanged v ∧ v.index Address.outer = i ∧
        v.index Address.inner = j ∧ v.index Address.output = origin + j
    have hJ0 : J 0 u := by
      refine ⟨hu, ?_, ?_, ?_, ?_⟩
      · intro a hp ho hh
        simpa [u, RAM.Memory.putIndex, hh] using hframe a hp ho hh
      · simpa [u, RAM.Memory.putIndex, Address.outer, Address.inner] using houter
      · simp [u, RAM.Memory.putIndex]
      · simpa [u, RAM.Memory.putIndex, Address.output, Address.inner, origin] using hptr
    have hInner : ∀ j < m, ∀ v, J j v →
        (RAM.Cond.addrLT Address.inner Address.candidates).test v = true ∧
          ∃ w, RAM.Block.Eval SafeHere
            (.straight [.incr Address.output Address.output, .incr Address.inner Address.inner]) v 2 w ∧
            J (j+1) w := by
      intro j hj v hv
      obtain ⟨hv, hf, ho, he, hp⟩ := hv
      have hmreg : v.index Address.candidates = m :=
        (hf _ (by decide) (by decide) (by decide)).trans hdimM
      let v' := v.putIndex Address.output (v.index Address.output+1)
      let w := v'.putIndex Address.inner (v'.index Address.inner+1)
      have hv' : SafeHere v' := hv.putIndex _ _ (by rw [hp]; omega)
      have hw : SafeHere w := by
        apply hv'.putIndex
        have hvj : v'.index Address.inner = j := by
          simpa [v', RAM.Memory.putIndex, Address.output, Address.inner] using he
        rw [hvj]
        omega
      have hV := RAM.Block.Eval.op_incr v Address.output Address.output hv hv'
      have hW := RAM.Block.Eval.op_incr v' Address.inner Address.inner hv' hw
      refine ⟨by simp [RAM.Cond.test, he, hmreg, hj], w, ?_, hw, ?_, ?_, ?_, ?_⟩
      · simpa [RAM.Block.straight] using hV.seq (hW.seq (RAM.Block.Eval.skip hw))
      · intro a h1 h2 h3
        simpa [w, v', RAM.Memory.putIndex, h1, h3] using hf a h1 h2 h3
      · simpa [w, v', RAM.Memory.putIndex, Address.outer, Address.output, Address.inner] using ho
      · simp only [Address.inner] at he
        simp [w, v', RAM.Memory.putIndex, Address.inner, Address.output, he]
      · simp only [Address.output] at hp
        simp [w, v', RAM.Memory.putIndex, Address.output, Address.inner, hp, Nat.add_assoc]
    obtain ⟨v, eV, hv⟩ := RAM.Block.Eval.loop_invariant_exact
      (safe := SafeHere) (I := J) u m 2 hJ0 hInner (by
        intro w hw
        have hmreg : w.index Address.candidates = m :=
          (hw.2.1 _ (by decide) (by decide) (by decide)).trans hdimM
        exact ⟨by simp [RAM.Cond.test, hw.2.2.2.1, hmreg], hw.1⟩)
    obtain ⟨hv, hvf, hvo, _, hvp⟩ := hv
    let t := v.putIndex Address.outer (v.index Address.outer+1)
    have ht : SafeHere t := hv.putIndex _ _ (by rw [hvo]; omega)
    have eT := RAM.Block.Eval.op_incr v Address.outer Address.outer hv ht
    refine ⟨t, ?_, ht, ?_, ?_, ?_⟩
    · have hcost : 1 + (m * (2 + 2) + 1 + 1) = 4 * m + 3 := by omega
      simpa only [hcost] using eU.seq (eV.seq eT)
    · intro a h1 h2 h3
      simpa [t, RAM.Memory.putIndex, h2] using hvf a h1 h2 h3
    · simp [t, RAM.Memory.putIndex, hvo]
    · simp only [Address.output] at hvp
      simp [t, RAM.Memory.putIndex, Address.output, Address.outer, hvp, origin, Nat.succ_mul,
        Nat.add_assoc]
  obtain ⟨t, ht, htInv⟩ := RAM.Block.Eval.loop_invariant_exact
    (safe := SafeHere) (I := Inv) s3 n (4*m+3) hInv0 hcpu (by
      intro w hw
      have hnreg : w.index Address.voters = n :=
        (hw.2.1 _ (by decide) (by decide) (by decide)).trans hdimN
      exact ⟨by simp [RAM.Cond.test, hw.2.2.1, hnreg], hw.1⟩)
  refine ⟨t, ?_, htInv.2.2.2, htInv.1.1, htInv.2.1⟩
  simpa [outputPointer, Body, Inner, Nat.add_assoc] using hpre.seq ht

private theorem recordMinimum_with_safety {safe : RAM.Memory ℚ → Prop}
    (s : RAM.Memory ℚ) (candidate : ℕ) (hs : safe s)
    (hset : safe (s.putData Scalar.best (s.data candidate))) (hzero : s.data Scalar.zero = 0) (hbest : 0 ≤ s.data Scalar.best) :
    ∃ (steps : ℕ) (t : RAM.Memory ℚ),
      RAM.Block.Eval safe (recordMinimum candidate) s steps t ∧ steps ≤ 5 ∧
      t.data Scalar.best = (if s.data Scalar.best = 0 then s.data candidate
        else min (s.data candidate) (s.data Scalar.best)) ∧
      (∀ r, r ≠ Scalar.best → t.data r = s.data r) ∧ t.index = s.index := by
  by_cases hb : 0 < s.data Scalar.best
  · have test : (RAM.Cond.scalarLT Scalar.zero Scalar.best).test s = true := by
      simp [RAM.Cond.test, hzero, hb]
    by_cases hc : s.data candidate < s.data Scalar.best
    · have better : (RAM.Cond.scalarLT candidate Scalar.best).test s = true := by
        simp [RAM.Cond.test, hc]
      let t := s.putData Scalar.best (s.data candidate)
      have copy := RAM.Block.Eval.op_copy s Scalar.best candidate hs hset
      have inner := RAM.Block.Eval.branchTrue (b := RAM.Block.skip) better copy
      have outer := RAM.Block.Eval.branchTrue (b := RAM.Block.op (.copy Scalar.best candidate)) test inner
      exact ⟨5, t, outer, le_rfl,
        by simp [t, RAM.Memory.putData, hb.ne', min_eq_left hc.le],
        fun r hr => by simp [t, RAM.Memory.putData, hr], rfl⟩
    · have worse : (RAM.Cond.scalarLT candidate Scalar.best).test s = false := by
        simp [RAM.Cond.test, hc]
      have inner := RAM.Block.Eval.branchFalse
        (a := RAM.Block.op (.copy Scalar.best candidate)) worse (RAM.Block.Eval.skip hs)
      have outer := RAM.Block.Eval.branchTrue (b := RAM.Block.op (.copy Scalar.best candidate)) test inner
      exact ⟨3, s, outer, by decide,
        by simp [hb.ne', min_eq_right (le_of_not_gt hc)], fun _ _ => rfl, rfl⟩
  · have test : (RAM.Cond.scalarLT Scalar.zero Scalar.best).test s = false := by
      simp [RAM.Cond.test, hzero, hb]
    have he : s.data Scalar.best = 0 := le_antisymm (le_of_not_gt hb) hbest
    let t := s.putData Scalar.best (s.data candidate)
    have copy := RAM.Block.Eval.op_copy s Scalar.best candidate hs hset
    have outer := RAM.Block.Eval.branchFalse
      (a := RAM.Block.branch (.scalarLT candidate Scalar.best) (.op (.copy Scalar.best candidate)) .skip)
      test copy
    exact ⟨2, t, outer, by decide, by simp [t, RAM.Memory.putData, he],
      fun r hr => by simp [t, RAM.Memory.putData, hr], rfl⟩

theorem recordMinimum_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (candidate : ℕ)
    (hs : s.AllData P) (hzero : s.data Scalar.zero = 0) (hbest : 0 ≤ s.data Scalar.best) :
    ∃ (steps : ℕ) (t : RAM.Memory ℚ),
      RAM.Block.Eval (RAM.Memory.AllData P) (recordMinimum candidate) s steps t ∧ steps ≤ 5 ∧
      t.data Scalar.best = (if s.data Scalar.best = 0 then s.data candidate
        else min (s.data candidate) (s.data Scalar.best)) ∧
      (∀ r, r ≠ Scalar.best → t.data r = s.data r) ∧ t.index = s.index :=
  recordMinimum_with_safety s candidate hs (hs.putData _ (hs candidate)) hzero hbest

private def MemoryBound (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ) : Prop :=
  s.AllData P ∧ ∀ a, s.index a ≤ cap

private theorem MemoryBound.store {P : ℚ → Prop} {cap a v} {s : RAM.Memory ℚ}
    (hs : MemoryBound P cap s) (hv : P v) :
    MemoryBound P cap (s.putData a v) :=
  ⟨hs.1.putData a hv, hs.2⟩

private theorem MemoryBound.setAddress {P : ℚ → Prop} {cap a v} {s : RAM.Memory ℚ}
    (hs : MemoryBound P cap s) (hv : v ≤ cap) :
    MemoryBound P cap (s.putIndex a v) := by
  refine ⟨hs.1, fun r => ?_⟩
  by_cases h : r = a
  · simpa [RAM.Memory.putIndex, h] using hv
  · simpa [RAM.Memory.putIndex, h] using hs.2 r

private def cellData (b : Bool) : ℚ := if b then 1 else 0

/-- An in-place update writes the Boolean OR and preserves all other table cells. -/
theorem shiftCell_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (old moved : Bool)
    (hSource : s.index Address.source ≠ Scalar.oldCell)
    (hTargetOld : s.index Address.target ≠ Scalar.oldCell)
    (hTargetMoved : s.index Address.target ≠ Scalar.shiftedCell)
    (hOld : s.data (s.index Address.target) = cellData old)
    (hMoved : s.data (s.index Address.source) = cellData moved) :
    ∃ k t, RAM.Block.Eval (MemoryBound P cap) shiftCell s k t ∧ k ≤ 5 ∧
      t.data (s.index Address.target) = cellData (old || moved) ∧
      (∀ a, a ≠ s.index Address.target → a ≠ Scalar.oldCell → a ≠ Scalar.shiftedCell →
         t.data a = s.data a) ∧ t.index = s.index := by
  let u := s.putData Scalar.oldCell (s.data (s.index Address.target))
  let v := u.putData Scalar.shiftedCell (u.data (u.index Address.source))
  have hSourceRead : u.data (u.index Address.source) = cellData moved := by
    simpa [u, RAM.Memory.putData, hSource] using hMoved
  have hu : MemoryBound P cap u := hs.store (hs.1 _)
  have hv : MemoryBound P cap v := hu.store (hu.1 _)
  have huEval := RAM.Block.Eval.op_load s Scalar.oldCell Address.target hs hu
  have hvEval := RAM.Block.Eval.op_load u Scalar.shiftedCell Address.source hu hv
  have hprefix : RAM.Block.Eval (MemoryBound P cap)
      (.straight [.load Scalar.oldCell Address.target, .load Scalar.shiftedCell Address.source]) s 2 v := by
    simpa only [RAM.Block.straight, Nat.add_zero] using huEval.seq (hvEval.seq (RAM.Block.Eval.skip hv))
  have hvOld : v.data Scalar.oldCell = cellData old := by
    simp [v, u, RAM.Memory.putData, Scalar.oldCell, Scalar.shiftedCell, hOld]
  have hvMoved : v.data Scalar.shiftedCell = cellData moved := by
    simpa [v, RAM.Memory.putData] using hSourceRead
  have hvTarget : v.data (s.index Address.target) = cellData old := by
    simpa [v, u, RAM.Memory.putData, hTargetOld, hTargetMoved] using hOld
  have hframe (a : ℕ) (h1 : a ≠ Scalar.oldCell) (h2 : a ≠ Scalar.shiftedCell) :
      v.data a = s.data a := by
    simp [v, u, RAM.Memory.putData, h1, h2]
  by_cases hUpdate : cellData old < cellData moved
  · have htest : (RAM.Cond.scalarLT Scalar.oldCell Scalar.shiftedCell).test v = true := by
      simp [RAM.Cond.test, hvOld, hvMoved, hUpdate]
    let t := v.putData (v.index Address.target) (v.data Scalar.shiftedCell)
    have ht : MemoryBound P cap t := hv.store (hv.1 _)
    have htEval := RAM.Block.Eval.op_store v Address.target Scalar.shiftedCell hv ht
    have hbranch := RAM.Block.Eval.branchTrue (b := RAM.Block.skip) htest htEval
    have hbool : cellData (old || moved) = cellData moved := by
      cases old <;> cases moved <;> first | rfl | norm_num [cellData] at hUpdate
    have hIndex : v.index Address.target = s.index Address.target := rfl
    exact ⟨5, t, hprefix.seq hbranch, le_rfl,
      by simp [t, RAM.Memory.putData, hIndex, hvMoved, hbool],
      fun a ha h1 h2 => by simpa [t, RAM.Memory.putData, hIndex, ha] using hframe a h1 h2, rfl⟩
  · have htest : (RAM.Cond.scalarLT Scalar.oldCell Scalar.shiftedCell).test v = false := by
      simp [RAM.Cond.test, hvOld, hvMoved, hUpdate]
    have hbranch := RAM.Block.Eval.branchFalse
      (a := RAM.Block.op (.store Address.target Scalar.shiftedCell)) htest (RAM.Block.Eval.skip hv)
    have hbool : cellData (old || moved) = cellData old := by
      cases old <;> cases moved <;> first | rfl | norm_num [cellData] at hUpdate
    exact ⟨3, v, hprefix.seq hbranch, by decide, hvTarget.trans hbool.symm,
      fun a _ h1 h2 => hframe a h1 h2, rfl⟩

theorem readOriginalCost_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) :
    ∃ k, k ≤ 3 ∧ RAM.Block.Eval (MemoryBound P cap) readOriginalCost s k
      (s.putData Scalar.cost (s.data (if s.index Address.cost < s.index Address.scratchLimit
        then s.index Address.savedCost else s.index Address.cost))) := by
  by_cases h : s.index Address.cost < s.index Address.scratchLimit
  · have htest : (RAM.Cond.addrLT Address.cost Address.scratchLimit).test s = true := by
      simp [RAM.Cond.test, h]
    have hload := RAM.Block.Eval.op_load s Scalar.cost Address.savedCost hs (hs.store (hs.1 _))
    have he := RAM.Block.Eval.branchTrue (b := RAM.Block.op (.load Scalar.cost Address.cost)) htest hload
    refine ⟨3, le_rfl, ?_⟩
    simpa only [readOriginalCost, if_pos h] using he
  · have htest : (RAM.Cond.addrLT Address.cost Address.scratchLimit).test s = false := by
      simp [RAM.Cond.test, h]
    have hload := RAM.Block.Eval.op_load s Scalar.cost Address.cost hs (hs.store (hs.1 _))
    have he := RAM.Block.Eval.branchFalse (a := RAM.Block.op (.load Scalar.cost Address.savedCost)) htest hload
    refine ⟨2, by decide, ?_⟩
    simpa only [readOriginalCost, if_neg h] using he

private theorem ramInput_eq {n m : ℕ} (E : RationalElection n m) :
    E.ramInput = ((E.budget : ℚ) :: E.costList.map (fun k : ℕ => (k : ℚ))) ++
      (List.finRange n).flatMap (fun i => (List.finRange m).map (E.utility i)) := by
  change ((E.budget : ℚ) :: List.map id
    (E.costList.flatMap fun k : ℕ => [(k : ℚ)])) ++ _ = _
  rw [List.map_id, ← List.map_eq_flatMap]

/-- The exact data positions and sizes of the part of the encoding read by the block. -/
theorem ramStart_budget {n m : ℕ} (E : RationalElection n m) :
    E.ramStart.data Scalar.budget = (E.budget : ℚ) := by
  rfl

theorem ramStart_cost {n m : ℕ} (E : RationalElection n m) (c : Fin m) :
    E.ramStart.data (1 + c.val) = (E.cost c : ℚ) := by
  let costs : List ℚ := E.costList.map fun k : ℕ => (k : ℚ)
  let utilities := (List.finRange n).flatMap fun i => (List.finRange m).map (E.utility i)
  have hcost : costs.length = m := by
    simp only [costs, RationalElection.costList, List.length_map, List.length_finRange]
  have hlen : c.val < costs.length := hcost.symm ▸ c.isLt
  change (E.ramInput[1+c.val]?).getD 0 = _
  rw [ramInput_eq, List.cons_append, Nat.add_comm 1 c.val, List.getElem?_cons_succ]
  change ((costs ++ utilities)[c.val]?).getD 0 = _
  calc
    ((costs ++ utilities)[c.val]?).getD 0 = (costs[c.val]?).getD 0 :=
      congrArg (fun q : Option ℚ => q.getD 0) (List.getElem?_append_left hlen)
    _ = (E.cost c : ℚ) := by
      have hs : costs[c.val]? = some (costs[c.val]'hlen) := List.getElem?_eq_getElem hlen
      rw [hs, Option.getD_some]
      simp only [costs, RationalElection.costList, List.getElem_map, List.getElem_finRange]
      exact congrArg (fun c : Fin m => (E.cost c : ℚ)) (Fin.ext rfl)

theorem ramInput_length {n m : ℕ} (E : RationalElection n m) :
    E.ramInput.length = 1 + m + n * m := by
  have hsize : ((List.finRange n).flatMap fun i => (List.finRange m).map (E.utility i)).length = n*m := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
      Nat.nsmul_eq_mul]
  rw [ramInput_eq]
  simp only [List.length_append, List.length_cons, List.length_map,
    RationalElection.costList, List.length_finRange, hsize]
  omega

theorem ramInput_length_le_bits {n m : ℕ} (E : RationalElection n m) :
    1 + m + n * m ≤ E.inputBits := by
  have h := List.length_le_sum_of_one_le (E.ramInput.map RAM.ratBits) (by
    intro k hk
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hk
    unfold RAM.ratBits
    omega)
  rw [List.length_map, ramInput_length] at h
  unfold RationalElection.inputBits RAM.totalBits
  omega

private theorem value_le_sum_of_mem (l : List ℕ) {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
      simp only [List.mem_cons] at hx
      simp only [List.sum_cons]
      rcases hx with rfl | hx
      · omega
      · have := ih hx
        omega

theorem ramStart_scalarBits {n m : ℕ} (E : RationalElection n m) (a : ℕ) :
    RAM.ratBits (E.ramStart.data a) ≤ E.inputBits := by
  change RAM.ratBits (E.ramInput[a]?.getD 0) ≤ E.inputBits
  cases h : E.ramInput[a]? with
  | none =>
      have hbit := ramInput_length_le_bits E
      have hn := E.voters_pos
      have hm := E.candidates_pos
      have hnm : m ≤ n*m := by simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
      simp only [h, Option.getD_none]
      change 3 ≤ E.inputBits
      omega
  | some q =>
      have hmem := List.mem_of_getElem? h
      have hbound := value_le_sum_of_mem (E.ramInput.map RAM.ratBits)
        (List.mem_map.mpr ⟨q, hmem, rfl⟩)
      unfold RationalElection.inputBits RAM.totalBits
      simp only [h, Option.getD_some]
      omega

theorem ramStart_addressBits {n m : ℕ} (E : RationalElection n m) (a : ℕ) :
    (E.ramStart.index a).log2 ≤ E.inputBits := by
  unfold RationalElection.inputBits
  rcases a with _ | _ | a
  · change n.log2 ≤ _
    omega
  · change m.log2 ≤ _
    omega
  · change 0 ≤ _
    omega

/-- The initial registers meet both size bounds even before entering the threshold block. -/
theorem ramStart_safe {n m : ℕ} (E : RationalElection n m) : Safe E 1 1 E.ramStart.memory := by
  simp only [Safe, RAM.polyBound, pow_one, one_mul]
  refine ⟨fun a => ?_, fun a => ?_, fun _ => ⟨fun a => ?_, fun a => ?_⟩⟩
  · have := ramStart_scalarBits E a
    change RAM.ratBits (E.ramStart.data a) ≤ _
    omega
  · have := ramStart_addressBits E a
    change (E.ramStart.index a).log2 ≤ _
    omega
  · exact (ramStart_scalarBits E a).trans (Nat.le_succ _)
  · exact (ramStart_addressBits E a).trans (Nat.le_succ _)

private def workMaximum {n m : ℕ} (E : RationalElection n m) : ℕ :=
  E.costList.sum + 2 * E.budget + 3

private def DataInvariant {n m : ℕ} (E : RationalElection n m) (q : ℚ) : Prop :=
  q ∈ E.ramInput ∨ ∃ x : ℕ, x ≤ workMaximum E ∧ q = (x : ℚ)

private noncomputable def addressLimit {n m : ℕ} (E : RationalElection n m) : ℕ := by
  classical
  exact resultAddress n m + m + 64 + if E.unitCosts then 0 else 2 * E.budget + 1

private theorem ratBits_natCast (x : ℕ) : RAM.ratBits (x : ℚ) = 3 + x.log2 := by
  simp [RAM.ratBits]

private theorem castInput_lt {n m : ℕ} (E : RationalElection n m) (x : ℕ) (hx : 0 < x)
    (hmem : (x : ℚ) ∈ E.ramInput) : x < 2 ^ E.inputBits := by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hmem
  have he : E.ramStart.data a = (x : ℚ) := by
    change (E.ramInput[a]?).getD 0 = _
    rw [ha]
    rfl
  have hb := ramStart_scalarBits E a
  rw [he, ratBits_natCast] at hb
  exact (Nat.log2_lt hx.ne').mp (by omega)

private theorem sum_le_length_mul (l : List ℕ) (bound : ℕ) (h : ∀ x ∈ l, x ≤ bound) :
    l.sum ≤ l.length * bound := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have hx := h x (List.mem_cons_self : x ∈ x::l)
      have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem workMaximum_lt {n m : ℕ} (E : RationalElection n m) :
    workMaximum E < 2 ^ (2 * E.inputBits + 4) := by
  let U := (2 : ℕ)^E.inputBits
  have hU : 0 < U := Nat.pow_pos (by decide)
  have hUm : m ≤ U := by
    have h₁ := ramInput_length_le_bits E
    have h₂ := Nat.lt_two_pow_self (n := E.inputBits)
    dsimp [U]
    omega
  have hb : E.budget ≤ U := (castInput_lt E E.budget E.budget_pos (by
    rw [ramInput_eq, List.cons_append]
    exact List.mem_cons_self)).le
  have hcost : ∀ x ∈ E.costList, x ≤ U := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    apply (castInput_lt E (E.cost c) (E.cost_pos c) ?_).le
    rw [ramInput_eq, List.cons_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨E.cost c, List.mem_map.mpr ⟨c, by simp, rfl⟩, rfl⟩))
  have hsum := sum_le_length_mul E.costList U hcost
  have hlen : E.costList.length = m := by simp [RationalElection.costList]
  rw [hlen] at hsum
  have hsum' := hsum.trans (Nat.mul_le_mul_right U hUm)
  have hU' : U ≤ U*U := by simpa using Nat.mul_le_mul_left U (show 1 ≤ U from hU)
  have hU'' : 1 ≤ U*U := hU.trans_le hU'
  rw [show 2 * E.inputBits + 4 = E.inputBits + E.inputBits + 4 by omega, pow_add, pow_add]
  change workMaximum E < U*U*16
  unfold workMaximum
  omega

private theorem dataInvariant_scalarBits {n m : ℕ} (E : RationalElection n m) {q : ℚ}
    (h : DataInvariant E q) : RAM.ratBits q ≤ 128 * (E.inputBits+1) := by
  rcases h with hmem | ⟨x, hx, rfl⟩
  · obtain ⟨a, ha⟩ := List.getElem?_of_mem hmem
    have he : E.ramStart.data a = q := by
      change (E.ramInput[a]?).getD 0 = _
      rw [ha]
      rfl
    have hb := ramStart_scalarBits E a
    rw [he] at hb
    omega
  · rw [ratBits_natCast]
    by_cases h : x = 0
    · subst x
      change 3 ≤ _
      omega
    · have hl := (Nat.log2_lt h).mpr (hx.trans_lt (workMaximum_lt E))
      omega

private theorem ramStart_dataInvariant {n m : ℕ} (E : RationalElection n m) :
    E.ramStart.memory.AllData (DataInvariant E) := by
  intro a
  change DataInvariant E ((E.ramInput[a]?).getD 0)
  cases h : E.ramInput[a]? with
  | none => exact Or.inr ⟨0, Nat.zero_le _, rfl⟩
  | some q => exact Or.inl (List.mem_of_getElem? h)

theorem memoryBound_implies_safe {n m : ℕ} (E : RationalElection n m) {s : RAM.Memory ℚ}
    (hs : MemoryBound (DataInvariant E) (addressLimit E) s) : Safe E 128 1 s := by
  classical
  have hlen := ramInput_length_le_bits E
  have hbig : addressLimit E ≤ 128 * (E.inputBits+E.budget+1) := by
    unfold addressLimit resultAddress
    split <;> omega
  have hsmall (hu : E.unitCosts) : addressLimit E ≤ 128 * (E.inputBits+1) := by
    simp only [addressLimit, if_pos hu, resultAddress, Nat.add_zero]
    omega
  simp only [Safe, RAM.polyBound, pow_one]
  refine ⟨fun a => ?_, fun a => ?_, fun hu => ⟨fun a => dataInvariant_scalarBits E (hs.1 a), fun a => ?_⟩⟩
  · have h := dataInvariant_scalarBits E (hs.1 a)
    omega
  · exact (Nat.log2_le_self _).trans ((hs.2 a).trans hbig)
  · exact (Nat.log2_le_self _).trans ((hs.2 a).trans (hsmall hu))

private def CandidateInput {n m : ℕ} (E : RationalElection n m) (base : ℕ)
    (s : RAM.Memory ℚ) : Prop :=
  (∀ a < 16, s.data (base + 1 + a) = E.ramStart.data a) ∧
  ∀ a, 16 ≤ a → a ≤ m → s.data a = E.ramStart.data a

private def CandidateCursor (m base i : ℕ) (s : RAM.Memory ℚ) : Prop :=
  s.index Address.candidates = m ∧ s.index Address.output = base ∧
    s.index Address.scratchLimit = 16 ∧ s.index Address.outer = i ∧
    s.index Address.cost = i+1 ∧ s.index Address.savedCost = base+1+(i+1)

/-- The cost lookup uses the backup for overwritten input registers and the original encoding
at all other addresses. -/
theorem readCandidateCost_correct {n m : ℕ} (E : RationalElection n m)
    (P : ℚ → Prop) (cap base : ℕ) (c : Fin m) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hbase : 16 ≤ base) (hinput : CandidateInput E base s)
    (hcur : CandidateCursor m base c.val s) :
    ∃ k, k ≤ 3 ∧ let t := s.putData Scalar.cost (E.cost c : ℚ)
    RAM.Block.Eval (MemoryBound P cap) readOriginalCost s k t ∧
      CandidateCursor m base c.val t ∧ CandidateInput E base t := by
  obtain ⟨k, hk, heval⟩ := readOriginalCost_correct P cap s hs
  have hold : E.ramStart.data (c.val+1) = (E.cost c : ℚ) := by
    simpa only [Nat.add_comm] using ramStart_cost E c
  obtain ⟨hdim, hout, hlim, houter, hcost, hsave⟩ := hcur
  rw [hcost, hlim, hsave] at heval
  have hval : s.data (if c.val+1 < 16 then base+1+(c.val+1) else c.val+1) = (E.cost c : ℚ) := by
    by_cases h : c.val+1 < 16
    · rw [if_pos h, hinput.1 _ h, hold]
    · rw [if_neg h, hinput.2 _ (Nat.le_of_not_gt h) (Nat.succ_le_of_lt c.isLt), hold]
  rw [hval] at heval
  refine ⟨k, hk, heval, ⟨hdim, hout, hlim, houter, hcost, hsave⟩, ?_, ?_⟩
  · intro a ha
    have hne : base+1+a ≠ Scalar.cost := by unfold Scalar.cost; omega
    simpa [RAM.Memory.putData, hne] using hinput.1 a ha
  · intro a hlow hhigh
    have hne : a ≠ Scalar.cost := by unfold Scalar.cost; omega
    simpa [RAM.Memory.putData, hne] using hinput.2 a hlow hhigh

private def CursorFrame (s t : RAM.Memory ℚ) : Prop :=
  t.data = s.data ∧ ∀ a, a ≠ Address.outer → a ≠ Address.cost → a ≠ Address.savedCost →
    t.index a = s.index a

private theorem candidatePrologue_correct (P : ℚ → Prop) (cap m base : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hdim : s.index Address.candidates = m)
    (hbase : s.index Address.output = base) (hlimit : s.index Address.scratchLimit = 16)
    (hcap : base+2 ≤ cap) :
    ∃ t, RAM.Block.Eval (MemoryBound P cap) candidatePrologue s 4 t ∧
      CandidateCursor m base 0 t ∧ CursorFrame s t := by
  let a := s.putIndex Address.outer 0
  let b := a.putIndex Address.cost 1
  let c := b.putIndex Address.savedCost (b.index Address.output + 1)
  let t := c.putIndex Address.savedCost (c.index Address.savedCost + 1)
  have ha : MemoryBound P cap a := hs.setAddress (by omega)
  have hb : MemoryBound P cap b := ha.setAddress (by omega)
  have hB : b.index Address.output = base := by
    simpa [b, a, Address.outer, Address.cost, Address.output] using hbase
  have hc : MemoryBound P cap c := hb.setAddress (by rw [hB]; omega)
  have hC : c.index Address.savedCost = base+1 := by simp [c, hB]
  have ht : MemoryBound P cap t := hc.setAddress (by rw [hC]; omega)
  have eA := RAM.Block.Eval.op_addrConst s Address.outer 0 hs ha
  have eB := RAM.Block.Eval.op_addrConst a Address.cost 1 ha hb
  have eC := RAM.Block.Eval.op_incr b Address.savedCost Address.output hb hc
  have eT := RAM.Block.Eval.op_incr c Address.savedCost Address.savedCost hc ht
  have hframe : CursorFrame s t := ⟨rfl, fun r h1 h2 h3 => by simp [t, c, b, a, h1, h2, h3]⟩
  refine ⟨t, eA.seq (eB.seq (eC.seq (eT.seq (RAM.Block.Eval.skip ht)))), ?_, hframe⟩
  refine ⟨(hframe.2 _ (by decide) (by decide) (by decide)).trans hdim,
    (hframe.2 _ (by decide) (by decide) (by decide)).trans hbase,
    (hframe.2 _ (by decide) (by decide) (by decide)).trans hlimit, ?_, ?_, ?_⟩
  · simp [t, c, b, a, Address.outer, Address.cost, Address.savedCost]
  · simp [t, c, b, a, Address.outer, Address.cost, Address.savedCost]
  · simp [t, hC]

private theorem candidateAdvance_correct (P : ℚ → Prop) (cap m base i : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hcur : CandidateCursor m base i s)
    (hi : i < m) (hcap : base+2+m ≤ cap) :
    ∃ t, RAM.Block.Eval (MemoryBound P cap) candidateAdvance s 3 t ∧
      CandidateCursor m base (i+1) t ∧ CursorFrame s t := by
  obtain ⟨hdim, hout, hlim, houter, hcost, hsave⟩ := hcur
  let a := s.putIndex Address.outer (s.index Address.outer + 1)
  let b := a.putIndex Address.cost (a.index Address.cost + 1)
  let t := b.putIndex Address.savedCost (b.index Address.savedCost + 1)
  have ha : MemoryBound P cap a := hs.setAddress (by rw [houter]; omega)
  have hc : a.index Address.cost = i+1 := by simpa [a, Address.outer, Address.cost] using hcost
  have hb : MemoryBound P cap b := ha.setAddress (by rw [hc]; omega)
  have hS : b.index Address.savedCost = base+1+(i+1) := by
    simpa [b, a, Address.savedCost, Address.outer, Address.cost] using hsave
  have ht : MemoryBound P cap t := hb.setAddress (by rw [hS]; omega)
  have eA := RAM.Block.Eval.op_incr s Address.outer Address.outer hs ha
  have eB := RAM.Block.Eval.op_incr a Address.cost Address.cost ha hb
  have eT := RAM.Block.Eval.op_incr b Address.savedCost Address.savedCost hb ht
  have hframe : CursorFrame s t := ⟨rfl, fun r h1 h2 h3 => by simp [t, b, a, h1, h2, h3]⟩
  refine ⟨t, eA.seq (eB.seq (eT.seq (RAM.Block.Eval.skip ht))), ?_, hframe⟩
  refine ⟨(hframe.2 _ (by decide) (by decide) (by decide)).trans hdim,
    (hframe.2 _ (by decide) (by decide) (by decide)).trans hout,
    (hframe.2 _ (by decide) (by decide) (by decide)).trans hlim, ?_, ?_, ?_⟩
  · simpa [t, b, a, Address.outer, Address.cost, Address.savedCost] using houter
  · simpa [t, b, a, Address.outer, Address.cost, Address.savedCost] using hc
  · simp [t, hS, Nat.add_assoc]

/-- Run a candidate pass from a data invariant preserved by the three cursor updates. -/
theorem forCandidates_correct (P : ℚ → Prop) (cap m base bound : ℕ) (s : RAM.Memory ℚ)
    (body : RAM.Block) (I : ℕ → RAM.Memory ℚ → Prop) (hs : MemoryBound P cap s)
    (hdim : s.index Address.candidates = m) (hbase : s.index Address.output = base)
    (hlimit : s.index Address.scratchLimit = 16) (hcap : base+2+m ≤ cap)
    (hinit : I 0 s)
    (hframe : ∀ i {u v}, CursorFrame u v → I i u → I i v)
    (hstep : ∀ i < m, ∀ u, MemoryBound P cap u → CandidateCursor m base i u → I i u →
      ∃ k v, k ≤ bound ∧ RAM.Block.Eval (MemoryBound P cap) (.seq readOriginalCost body) u k v ∧
        CandidateCursor m base i v ∧ I (i+1) v) :
    ∃ k t, k ≤ m*(bound+5)+5 ∧ RAM.Block.Eval (MemoryBound P cap) (forCandidates body) s k t ∧
      CandidateCursor m base m t ∧ I m t := by
  obtain ⟨u, hpre, hcursor, huframe⟩ := candidatePrologue_correct P cap m base s hs hdim hbase hlimit
    ((Nat.le_add_right (base+2) m).trans hcap)
  let Inv (i : ℕ) (w : RAM.Memory ℚ) := MemoryBound P cap w ∧ CandidateCursor m base i w ∧ I i w
  have hInv : Inv 0 u := ⟨hpre.safe_end, hcursor, hframe 0 huframe hinit⟩
  let B := RAM.Block.seq readOriginalCost (.seq body candidateAdvance)
  have hbody : ∀ i < m, ∀ w, Inv i w → (RAM.Cond.addrLT Address.outer Address.candidates).test w = true ∧
      ∃ v k, k ≤ bound+3 ∧ RAM.Block.Eval (MemoryBound P cap) B w k v ∧ Inv (i+1) v := by
    intro i hi w hw
    obtain ⟨hsafe, hcur, hI⟩ := hw
    obtain ⟨k, v, hk, hforward, hvcur, hvI⟩ := hstep i hi w hsafe hcur hI
    obtain ⟨t, ht, htcur, htframe⟩ := candidateAdvance_correct P cap m base i v hforward.safe_end hvcur hi hcap
    have htest : (RAM.Cond.addrLT Address.outer Address.candidates).test w = true := by
      simp [RAM.Cond.test, hcur.1, hcur.2.2.2.1, hi]
    refine ⟨htest, t, k+3, by omega, ?_, ht.safe_end, htcur, hframe (i+1) htframe hvI⟩
    cases hforward with
    | seq first rest =>
      simpa [B, Nat.add_assoc] using first.seq (rest.seq ht)
  have hstop : ∀ w, Inv m w → (RAM.Cond.addrLT Address.outer Address.candidates).test w = false ∧
      MemoryBound P cap w := by
    intro w hw
    exact ⟨by simp [RAM.Cond.test, hw.2.1.1, hw.2.1.2.2.2.1], hw.1⟩
  obtain ⟨t, k, hk, ht, _, htcur, htI⟩ := RAM.Block.Eval.loop_invariant Inv u m (bound+3) hInv hbody hstop
  have he : RAM.Block.Eval (MemoryBound P cap) (forCandidates body) s (4+k) t := hpre.seq ht
  refine ⟨4+k, t, ?_, he, htcur, htI⟩
  rw [show bound+3+2 = bound+5 by omega] at hk
  omega

theorem saveRange_correct (P : ℚ → Prop) (cap first count : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s)
    (hsource : first + count ≤ s.index Address.saved)
    (hcap : s.index Address.saved + count ≤ cap) :
    ∃ t, RAM.Block.Eval (MemoryBound P cap) (saveRange first count) s (2 * count) t ∧
      t.index Address.saved = s.index Address.saved + count ∧
      (∀ a, a ≠ Address.saved → t.index a = s.index a) ∧
      (∀ i < count, t.data (s.index Address.saved + i) = s.data (first+i)) ∧
      (∀ a, a < s.index Address.saved ∨ s.index Address.saved + count ≤ a →
        t.data a = s.data a) := by
  induction count generalizing s first with
  | zero =>
      refine ⟨s, ?_, by simp, fun a ha => rfl, ?_, fun a ha => rfl⟩
      · simpa [saveRange, RAM.Block.straight] using RAM.Block.Eval.skip hs
      · intro i hi
        omega
  | succ count ih =>
      let base := s.index Address.saved
      let v := s.putData base (s.data first)
      let w := v.putIndex Address.saved (base+1)
      have hv : MemoryBound P cap v := hs.store (hs.1 first)
      have hw : MemoryBound P cap w := hv.setAddress (by omega)
      have ev := RAM.Block.Eval.op_store s Address.saved first hs hv
      have ew := RAM.Block.Eval.op_incr v Address.saved Address.saved hv hw
      have hwbase : w.index Address.saved = base+1 := by simp [w, RAM.Memory.putIndex]
      have hwsource : first+1+count ≤ w.index Address.saved := by rw [hwbase]; omega
      have hwcap : w.index Address.saved + count ≤ cap := by rw [hwbase]; omega
      obtain ⟨t, et, htptr, htaddr, htdata, htframe⟩ := ih (first+1) w hw hwsource hwcap
      refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
      · have hc : 1 + (1 + 2 * count) = 2 * (count+1) := by omega
        simpa only [saveRange, List.range'_succ, Nat.mul_one, Nat.add_comm first 1,
          List.flatMap_cons, List.cons_append, List.nil_append, RAM.Block.straight, hc]
          using ev.seq (ew.seq et)
      · rw [htptr, hwbase]
        dsimp [base]
        omega
      · intro a ha
        rw [htaddr a ha]
        simp [w,v,RAM.Memory.putIndex,RAM.Memory.putData,ha]
      · intro i hi
        cases i with
        | zero =>
            have hcur := htframe base (Or.inl (by rw [hwbase]; omega))
            simpa [base, w, v, RAM.Memory.putIndex, RAM.Memory.putData] using hcur
        | succ i =>
            have hi' : i < count := by omega
            have hcur := htdata i hi'
            have hx : first+1+i ≠ base := by omega
            rw [hwbase, show w.data (first+1+i) = s.data (first+1+i) by
              simp [w,v,RAM.Memory.putIndex,RAM.Memory.putData,hx]] at hcur
            simpa [base, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcur
      · intro a ha
        have hwframe : a < w.index Address.saved ∨ w.index Address.saved + count ≤ a := by
          rw [hwbase]
          rcases ha with ha | ha
          · left; dsimp [base]; omega
          · right; dsimp [base]; omega
        have ha' : a ≠ base := by rcases ha with ha | ha <;> dsimp [base] <;> omega
        rw [htframe a hwframe]
        simp [w,v,RAM.Memory.putIndex,RAM.Memory.putData,ha']

/-- Back up the low registers before using any of them as work cells. -/
theorem saveScalars_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hbase : 16 ≤ s.index Address.output)
    (hcap : s.index Address.output + 17 ≤ cap) :
    ∃ t, RAM.Block.Eval (MemoryBound P cap) saveScalars s 33 t ∧
      t.index Address.saved = s.index Address.output+17 ∧
      (∀ a, a ≠ Address.saved → t.index a = s.index a) ∧
      (∀ i < 16, t.data (s.index Address.output+1+i) = s.data i) ∧
      (∀ a, a ≤ s.index Address.output ∨ s.index Address.output+17 ≤ a → t.data a = s.data a) := by
  let u := s.putIndex Address.saved (s.index Address.output+1)
  have hu : MemoryBound P cap u := hs.setAddress (by omega)
  have huIndex : u.index Address.saved = s.index Address.output+1 := by simp [u]
  have eU := RAM.Block.Eval.op_incr s Address.saved Address.output hs hu
  obtain ⟨t, eT, hptr, haddr, hbackup, hframe⟩ := saveRange_correct P cap 0 16 u hu
    (by rw [huIndex]; omega) (by rw [huIndex]; omega)
  refine ⟨t, eU.seq eT, ?_, ?_, ?_, ?_⟩
  · rw [hptr, huIndex]
  · intro a ha
    simpa [u, ha] using haddr a ha
  · intro i hi
    simpa only [huIndex, u, RAM.Memory.putIndex_data, Nat.zero_add] using hbackup i hi
  · intro a ha
    have h : a < u.index Address.saved ∨ u.index Address.saved+16 ≤ a := by rw [huIndex]; omega
    simpa only [u, RAM.Memory.putIndex_data] using hframe a h

/-- Initialize only the scalar cells and guard register used by the cost pass. -/
theorem initializeScan_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hcap : 16 ≤ cap) (hzero : P 0) (hone : P 1) :
    ∃ t, RAM.Block.Eval (MemoryBound P cap) initializeScan s 6 t ∧
      t.data Scalar.zero = 0 ∧ t.data Scalar.one = 1 ∧ t.data Scalar.total = 0 ∧
      t.data Scalar.nonunit = 0 ∧ t.data Scalar.best = 0 ∧
      t.index Address.scratchLimit = 16 ∧
      (∀ a, a ≠ Address.scratchLimit → t.index a = s.index a) ∧
      (∀ a, a = 0 ∨ 6 ≤ a → t.data a = s.data a) := by
  let s₁ := s.putIndex Address.scratchLimit 16
  let s₂ := s₁.putData Scalar.zero 0
  let s₃ := s₂.putData Scalar.one 1
  let s₄ := s₃.putData Scalar.total 0
  let s₅ := s₄.putData Scalar.nonunit 0
  let t := s₅.putData Scalar.best 0
  have h₁ : MemoryBound P cap s₁ := hs.setAddress hcap
  have h₂ : MemoryBound P cap s₂ := h₁.store hzero
  have h₃ : MemoryBound P cap s₃ := h₂.store hone
  have h₄ : MemoryBound P cap s₄ := h₃.store hzero
  have h₅ : MemoryBound P cap s₅ := h₄.store hzero
  have ht : MemoryBound P cap t := h₅.store hzero
  have e₁ := RAM.Block.Eval.op_addrConst s Address.scratchLimit 16 hs h₁
  have e₂ := RAM.Block.Eval.op_const s₁ Scalar.zero 0 h₁ h₂
  have e₃ := RAM.Block.Eval.op_const s₂ Scalar.one 1 h₂ h₃
  have e₄ := RAM.Block.Eval.op_const s₃ Scalar.total 0 h₃ h₄
  have e₅ := RAM.Block.Eval.op_const s₄ Scalar.nonunit 0 h₄ h₅
  have eT := RAM.Block.Eval.op_const s₅ Scalar.best 0 h₅ ht
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (eT.seq (RAM.Block.Eval.skip ht))))))
  · simp [t, s₅, s₄, s₃, s₂, Scalar.zero, Scalar.one, Scalar.total, Scalar.nonunit, Scalar.best]
  · simp [t, s₅, s₄, s₃, Scalar.one, Scalar.total, Scalar.nonunit, Scalar.best]
  · simp [t, s₅, s₄, Scalar.total, Scalar.nonunit, Scalar.best]
  · simp [t, s₅, Scalar.nonunit, Scalar.best]
  · simp [t]
  · simp [t, s₅, s₄, s₃, s₂, s₁]
  · intro a ha
    simp [t, s₅, s₄, s₃, s₂, s₁, ha]
  · intro a ha
    have e1 : a ≠ Scalar.zero := by unfold Scalar.zero; omega
    have e2 : a ≠ Scalar.one := by unfold Scalar.one; omega
    have e3 : a ≠ Scalar.total := by unfold Scalar.total; omega
    have e4 : a ≠ Scalar.nonunit := by unfold Scalar.nonunit; omega
    have e5 : a ≠ Scalar.best := by unfold Scalar.best; omega
    simp [t, s₅, s₄, s₃, s₂, s₁, e1, e2, e3, e4, e5]

theorem restoreRange_correct (P : ℚ → Prop) (cap first count : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s)
    (hsource : first + count ≤ s.index Address.saved)
    (hcap : s.index Address.saved + count ≤ cap) :
    ∃ t, RAM.Block.Eval (MemoryBound P cap) (restoreRange first count) s (2 * count) t ∧
      t.index Address.saved = s.index Address.saved + count ∧
      (∀ a, a ≠ Address.saved → t.index a = s.index a) ∧
      (∀ i < count, t.data (first+i) = s.data (s.index Address.saved+i)) ∧
      (∀ a, a < first ∨ first + count ≤ a → t.data a = s.data a) := by
  induction count generalizing s first with
  | zero =>
      refine ⟨s, ?_, by simp, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
      · simpa [restoreRange, RAM.Block.straight] using RAM.Block.Eval.skip hs
      · intro i hi
        omega
  | succ count ih =>
      let base := s.index Address.saved
      let v := s.putData first (s.data base)
      let w := v.putIndex Address.saved (base+1)
      have hv : MemoryBound P cap v := hs.store (hs.1 base)
      have hw : MemoryBound P cap w := hv.setAddress (by omega)
      have ev := RAM.Block.Eval.op_load s first Address.saved hs hv
      have ew := RAM.Block.Eval.op_incr v Address.saved Address.saved hv hw
      have hwbase : w.index Address.saved = base+1 := by simp [w, RAM.Memory.putIndex]
      have hwsource : first+1+count ≤ w.index Address.saved := by rw [hwbase]; omega
      have hwcap : w.index Address.saved + count ≤ cap := by rw [hwbase]; omega
      obtain ⟨t, et, htptr, htaddr, htdata, htframe⟩ := ih (first+1) w hw hwsource hwcap
      refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
      · have hc : 1 + (1 + 2 * count) = 2 * (count+1) := by omega
        simpa only [restoreRange, List.range'_succ, Nat.mul_one, Nat.add_comm first 1,
          List.flatMap_cons, List.cons_append, List.nil_append, RAM.Block.straight, hc]
          using ev.seq (ew.seq et)
      · rw [htptr, hwbase]
        dsimp [base]
        omega
      · intro a ha
        rw [htaddr a ha]
        simp [w,v,RAM.Memory.putIndex,RAM.Memory.putData,ha]
      · intro i hi
        cases i with
        | zero =>
            have hcur := htframe first (Or.inl (by omega))
            simpa [base, w, v, RAM.Memory.putIndex, RAM.Memory.putData] using hcur
        | succ i =>
            have hcur := htdata i (by omega)
            have hx : base+1+i ≠ first := by dsimp [base]; omega
            rw [hwbase, show w.data (base+1+i) = s.data (base+1+i) by
              simp [w,v,RAM.Memory.putIndex,RAM.Memory.putData,hx]] at hcur
            simpa [base, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcur
      · intro a ha
        have houtside : a < first+1 ∨ first+1+count ≤ a := by omega
        have hne : a ≠ first := by omega
        rw [htframe a houtside]
        simp [w,v,RAM.Memory.putIndex,RAM.Memory.putData,hne]

/-- Full-fit elections take the single comparison and keep the zero already in `best`. -/
theorem compute_fit_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hfit : s.data Scalar.total ≤ s.data Scalar.budget) :
    RAM.Block.Eval (MemoryBound P cap) compute s 1 s := by
  have htest : (RAM.Cond.scalarLT Scalar.budget Scalar.total).test s = false := by
    simp [RAM.Cond.test, not_lt.mpr hfit]
  exact RAM.Block.Eval.branchFalse htest (RAM.Block.Eval.skip hs)

/-- A unit-cost election with excess supply has next threshold exactly one over budget. -/
theorem compute_unit_excess_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hfit : s.data Scalar.budget < s.data Scalar.total)
    (hflag : s.data Scalar.nonunit ≤ s.data Scalar.zero)
    (hnew : P (s.data Scalar.budget + s.data Scalar.one)) :
    RAM.Block.Eval (MemoryBound P cap) compute s 4
      (s.putData Scalar.best (s.data Scalar.budget + s.data Scalar.one)) := by
  have htest : (RAM.Cond.scalarLT Scalar.budget Scalar.total).test s = true := by
    simp [RAM.Cond.test, hfit]
  have hunit : (RAM.Cond.scalarLT Scalar.zero Scalar.nonunit).test s = false := by
    simp [RAM.Cond.test, not_lt.mpr hflag]
  have hadd := RAM.Block.Eval.op_add s Scalar.best Scalar.budget Scalar.one hs (hs.store hnew)
  exact RAM.Block.Eval.branchTrue htest (RAM.Block.Eval.branchFalse hunit hadd)

theorem storeAndRestore_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (houtput : 16 ≤ s.index Address.output)
    (hcap : s.index Address.output + 17 ≤ cap) :
    ∃ t, RAM.Block.Eval (MemoryBound P cap) (.seq (.op (.store Address.output Scalar.best))
        restoreScalars) s 34 t ∧
      t.data (s.index Address.output) = s.data Scalar.best ∧
      (∀ a < 16, t.data a = s.data (s.index Address.output + 1 + a)) ∧
      (∀ a, 16 ≤ a → a ≠ s.index Address.output → t.data a = s.data a) ∧
      (∀ a, a ≠ Address.saved → t.index a = s.index a) := by
  let pointer := s.index Address.output
  let u := s.putData pointer (s.data Scalar.best)
  let v := u.putIndex Address.saved (pointer+1)
  have hu : MemoryBound P cap u := hs.store (hs.1 Scalar.best)
  have hv : MemoryBound P cap v := hu.setAddress (by dsimp [pointer]; omega)
  have eU := RAM.Block.Eval.op_store s Address.output Scalar.best hs hu
  have eV := RAM.Block.Eval.op_incr u Address.saved Address.output hu hv
  have hbase : v.index Address.saved = pointer+1 := by simp [v, RAM.Memory.putIndex]
  obtain ⟨t, eT, _, haddr, hdata, hframe⟩ := restoreRange_correct P cap 0 16 v hv
    (by rw [hbase]; dsimp [pointer]; omega) (by rw [hbase]; dsimp [pointer]; omega)
  refine ⟨t, eU.seq (eV.seq eT), ?_, ?_, ?_, ?_⟩
  · rw [hframe pointer (Or.inr (by simpa [pointer] using houtput))]
    simp [v, u, RAM.Memory.putIndex, RAM.Memory.putData, pointer]
  · intro a ha
    have he := hdata a ha
    have hne : pointer + 1 + a ≠ pointer := by omega
    simpa [hbase, v, u, RAM.Memory.putIndex, RAM.Memory.putData, hne] using he
  · intro a ha hne
    have he := hframe a (Or.inr (by simpa using ha))
    simpa [v, u, RAM.Memory.putIndex, RAM.Memory.putData, pointer, hne] using he
  · intro a ha
    simpa [v, u, RAM.Memory.putIndex, RAM.Memory.putData, ha] using haddr a ha

/-- The cost pass updates its total, unit flag, and smallest expensive singleton. -/
theorem scanCostBody_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hzero : s.data Scalar.zero = 0)
    (hbest : 0 ≤ s.data Scalar.best) (hpone : P 1)
    (hsum : P (s.data Scalar.total + s.data Scalar.cost)) :
    ∃ k t, k ≤ 11 ∧ RAM.Block.Eval (MemoryBound P cap) scanCostBody s k t ∧
      t.index = s.index ∧ t.data Scalar.total = s.data Scalar.total + s.data Scalar.cost ∧
      t.data Scalar.nonunit = (if s.data Scalar.one < s.data Scalar.cost then 1 else s.data Scalar.nonunit) ∧
      t.data Scalar.best = (if s.data Scalar.budget < s.data Scalar.cost then
        if s.data Scalar.best = 0 then s.data Scalar.cost else min (s.data Scalar.cost) (s.data Scalar.best)
        else s.data Scalar.best) ∧
      ∀ a, a ≠ Scalar.total → a ≠ Scalar.nonunit → a ≠ Scalar.best → t.data a = s.data a := by
  let u := s.putData Scalar.total (s.data Scalar.total + s.data Scalar.cost)
  have hu : MemoryBound P cap u := hs.store hsum
  have eU := RAM.Block.Eval.op_add s Scalar.total Scalar.total Scalar.cost hs hu
  have hset : ∃ k v, k ≤ 3 ∧ RAM.Block.Eval (MemoryBound P cap)
        (.branch (.scalarLT Scalar.one Scalar.cost) (.op (.const Scalar.nonunit 1)) .skip) u k v ∧
      v.index = s.index ∧ v.data Scalar.total = s.data Scalar.total + s.data Scalar.cost ∧
      v.data Scalar.nonunit = (if s.data Scalar.one < s.data Scalar.cost then 1 else s.data Scalar.nonunit) ∧
      ∀ a, a ≠ Scalar.total → a ≠ Scalar.nonunit → v.data a = s.data a := by
    have huOne : u.data Scalar.one = s.data Scalar.one := by
      simpa only [u] using RAM.Memory.putData_ne s (show Scalar.one ≠ Scalar.total from by decide) _
    have huCost : u.data Scalar.cost = s.data Scalar.cost := by
      simpa only [u] using RAM.Memory.putData_ne s (show Scalar.cost ≠ Scalar.total from by decide) _
    have htest : (RAM.Cond.scalarLT Scalar.one Scalar.cost).test u = decide (s.data Scalar.one < s.data Scalar.cost) := by
      rw [RAM.Cond.test, huOne, huCost]
    by_cases h : s.data Scalar.one < s.data Scalar.cost
    · let v := u.putData Scalar.nonunit 1
      have hv : MemoryBound P cap v := hu.store hpone
      have ev := RAM.Block.Eval.op_const u Scalar.nonunit 1 hu hv
      have htrue : (RAM.Cond.scalarLT Scalar.one Scalar.cost).test u = true := by simp [htest, h]
      have eb := RAM.Block.Eval.branchTrue (b := RAM.Block.skip) htrue ev
      exact ⟨3, v, le_rfl, eb, rfl, by simp [v, u, Scalar.total, Scalar.nonunit],
        by simp [v, h], fun a h1 h2 => by simp [v, u, h1, h2]⟩
    · have hfalse : (RAM.Cond.scalarLT Scalar.one Scalar.cost).test u = false := by simp [htest, h]
      have eb := RAM.Block.Eval.branchFalse (a := RAM.Block.op (.const Scalar.nonunit 1))
        hfalse (RAM.Block.Eval.skip hu)
      exact ⟨1, u, by decide, eb, rfl, by simp [u], by simp [u, h, Scalar.nonunit, Scalar.total],
        fun a h1 _ => by simp [u, h1]⟩
  obtain ⟨k, v, hk, ev, hvi, hvt, hvflag, hframe⟩ := hset
  have hz : v.data Scalar.zero = 0 := (hframe _ (by decide) (by decide)).trans hzero
  have hb : v.data Scalar.best = s.data Scalar.best := hframe _ (by decide) (by decide)
  have hc : v.data Scalar.cost = s.data Scalar.cost := hframe _ (by decide) (by decide)
  have hbgt : (RAM.Cond.scalarLT Scalar.budget Scalar.cost).test v =
      decide (s.data Scalar.budget < s.data Scalar.cost) := by
    simp [RAM.Cond.test, hc, hframe Scalar.budget (by decide) (by decide)]
  by_cases h : s.data Scalar.budget < s.data Scalar.cost
  · have hv : MemoryBound P cap v := ev.safe_end
    obtain ⟨j, t, et, hj, htbest, htframe, hti⟩ := recordMinimum_with_safety v Scalar.cost hv
      (hv.store (hv.1 _)) hz (hb.symm ▸ hbest)
    have et' : RAM.Block.Eval (MemoryBound P cap)
        (.branch (.scalarLT Scalar.budget Scalar.cost) (recordMinimum Scalar.cost) .skip) v (1+j+1) t :=
      RAM.Block.Eval.branchTrue (by simp [hbgt, h]) et
    exact ⟨1+(k+(1+j+1)), t, by omega, eU.seq (ev.seq et'), hti.trans hvi,
      (htframe _ (by decide)).trans hvt, (htframe _ (by decide)).trans hvflag,
      by simpa [h, hb, hc] using htbest, fun a h1 h2 h3 => (htframe a h3).trans (hframe a h1 h2)⟩
  · have et : RAM.Block.Eval (MemoryBound P cap)
        (.branch (.scalarLT Scalar.budget Scalar.cost) (recordMinimum Scalar.cost) .skip) v 1 v :=
      RAM.Block.Eval.branchFalse (by simp [hbgt, h]) (RAM.Block.Eval.skip ev.safe_end)
    exact ⟨1+(k+1), v, by omega, eU.seq (ev.seq et), hvi, hvt, hvflag,
      by simpa [h] using hb, fun a h1 h2 _ => hframe a h1 h2⟩

private structure CostSummary where
  total : ℕ := 0
  nonunit : Bool := false
  expensive : ℕ := 0

private def extendCost (budget : ℕ) (summary : CostSummary) (candidate : ℕ) : CostSummary :=
  ⟨summary.total + candidate,
    if 1 < candidate then true else summary.nonunit,
    if budget < candidate then
      if summary.expensive = 0 then candidate else min candidate summary.expensive
    else summary.expensive⟩

private def prefixCost {n m : ℕ} (E : RationalElection n m) (i : ℕ) : CostSummary :=
  (E.costList.take i).foldl (extendCost E.budget) {}

private theorem costList_length {n m : ℕ} (E : RationalElection n m) : E.costList.length = m := by
  simp only [RationalElection.costList, List.length_map, List.length_finRange]

private theorem prefixCost_next {n m : ℕ} (E : RationalElection n m) (c : Fin m) :
    prefixCost E (c.val+1) = extendCost E.budget (prefixCost E c.val) (E.cost c) := by
  have h : c.val < E.costList.length := by rw [costList_length]; exact c.isLt
  have he : E.costList[c.val]'h = E.cost c := by
    simp only [RationalElection.costList, List.getElem_map, List.getElem_finRange]
    exact congrArg E.cost (Fin.ext rfl)
  rw [prefixCost, List.take_succ_eq_append_getElem h, List.foldl_append, he]
  rfl

private theorem foldCost_total (budget : ℕ) (costs : List ℕ) (init : CostSummary) :
    (costs.foldl (extendCost budget) init).total = init.total + costs.sum := by
  induction costs generalizing init with
  | nil => simp
  | cons c costs ih => simp [List.foldl_cons, ih, extendCost, Nat.add_assoc]

private theorem prefixCost_total_le {n m : ℕ} (E : RationalElection n m) (i : ℕ) :
    (prefixCost E i).total ≤ E.costList.sum := by
  have hle (l r : List ℕ) (h : l.Sublist r) : l.sum ≤ r.sum := by
    induction h with
    | slnil => rfl
    | cons a _ ih => simp only [List.sum_cons]; omega
    | cons_cons a _ ih => simpa only [List.sum_cons] using Nat.add_le_add_left ih a
  simpa only [prefixCost, foldCost_total, Nat.zero_add] using
    hle _ _ (E.costList.take_sublist i)

private theorem prefixCost_full_total {n m : ℕ} (E : RationalElection n m) :
    (prefixCost E m).total = E.costList.sum := by
  rw [prefixCost, foldCost_total, List.take_of_length_le (costList_length E).le]
  exact Nat.zero_add _

private theorem prefixCost_unit_flag {n m : ℕ} (E : RationalElection n m) (hu : E.unitCosts) (i : ℕ) :
    (prefixCost E i).nonunit = false := by
  have hflag (l : List ℕ) (hl : ∀ c ∈ l, c = 1) (init : CostSummary) :
      (l.foldl (extendCost E.budget) init).nonunit = init.nonunit := by
    induction l generalizing init with
    | nil => rfl
    | cons c l ih =>
        have hc := hl c List.mem_cons_self
        rw [List.foldl_cons, ih (fun a ha => hl a (List.mem_cons_of_mem c ha))]
        simp [extendCost, hc]
  unfold prefixCost
  rw [hflag]
  intro c hc
  have hc' := (List.take_sublist _ _).subset hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc'
  exact hu d

private def MinimumOrZero (P : ℕ → Prop) (t : ℕ) : Prop :=
  (t = 0 ∧ ∀ s, ¬ P s) ∨ (P t ∧ ∀ s, P s → t ≤ s)

private theorem MinimumOrZero.congr {P Q : ℕ → Prop} {t : ℕ}
    (h : MinimumOrZero P t) (hPQ : ∀ s, P s ↔ Q s) : MinimumOrZero Q t := by
  have he : P = Q := funext fun s => propext (hPQ s)
  exact he ▸ h

private theorem MinimumOrZero.insert {P : ℕ → Prop} {t c : ℕ}
    (h : MinimumOrZero P t) (hpos : ∀ x, P x → 0 < x) :
    MinimumOrZero (fun x => P x ∨ x = c) (if t = 0 then c else min c t) := by
  rcases h with ⟨rfl, hempty⟩ | ⟨hchosen, hleast⟩
  · simp only [ite_true]
    refine Or.inr ⟨Or.inr rfl, ?_⟩
    rintro x (hx | rfl)
    · exact (hempty x hx).elim
    · exact le_rfl
  · rw [if_neg (hpos t hchosen).ne']
    refine Or.inr ⟨?_, ?_⟩
    · rcases le_total c t with hct | htc
      · exact Or.inr (min_eq_left hct)
      · exact Or.inl (by rw [min_eq_right htc]; exact hchosen)
    · rintro x (hx | rfl)
      · exact (min_le_right ..).trans (hleast x hx)
      · exact min_le_left ..

private theorem foldCost_expensive (b : ℕ) (costs : List ℕ) (init : CostSummary)
    {P : ℕ → Prop} (hinit : MinimumOrZero P init.expensive) (hp : ∀ x, P x → b < x) :
    MinimumOrZero (fun c => P c ∨ c ∈ costs ∧ b < c)
      (costs.foldl (extendCost b) init).expensive := by
  induction costs generalizing init P with
  | nil => exact hinit.congr (fun c => by simp)
  | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hx : b < x
      · have hupdated := hinit.insert (fun c hc => (Nat.zero_le _).trans_lt (hp c hc)) (c := x)
        have hmatch : MinimumOrZero (fun c => P c ∨ c = x) (extendCost b init x).expensive := by
          simpa only [extendCost, if_pos hx] using hupdated
        have hpos (c : ℕ) (hc : P c ∨ c = x) : b < c := by
          rcases hc with hc | rfl
          · exact hp c hc
          · exact hx
        refine (ih _ hmatch hpos).congr (fun c => ?_)
        constructor
        · rintro ((hc | rfl) | ⟨hc, hu⟩)
          · exact Or.inl hc
          · exact Or.inr ⟨List.mem_cons_self, hx⟩
          · exact Or.inr ⟨List.mem_cons_of_mem _ hc, hu⟩
        · rintro (hc | ⟨hc, hu⟩)
          · exact Or.inl (Or.inl hc)
          · rcases List.mem_cons.mp hc with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨h, hu⟩
      · have hmatch : MinimumOrZero P (extendCost b init x).expensive := by
          simpa only [extendCost, if_neg hx] using hinit
        refine (ih _ hmatch hp).congr (fun c => ?_)
        constructor
        · rintro (hc | ⟨hc, hu⟩)
          · exact Or.inl hc
          · exact Or.inr ⟨List.mem_cons_of_mem _ hc, hu⟩
        · rintro (hc | ⟨hc, hu⟩)
          · exact Or.inl hc
          · rcases List.mem_cons.mp hc with rfl | h
            · exact (hx hu).elim
            · exact Or.inr ⟨h, hu⟩

private theorem prefixCost_full_expensive {n m : ℕ} (E : RationalElection n m) :
    MinimumOrZero (fun c => c ∈ E.costList ∧ E.budget < c) (prefixCost E m).expensive := by
  rw [prefixCost, List.take_of_length_le (costList_length E).le]
  have hinit : MinimumOrZero (fun _ => False) ({} : CostSummary).expensive :=
    Or.inl ⟨rfl, fun _ h => h⟩
  exact (foldCost_expensive E.budget E.costList {} hinit (fun _ h => h.elim)).congr
    (fun c => by simp)

open Lean4CStheory.Algorithms.DynamicProgramming in
/-- A total above twice the budget can be the first infeasible cost only as a single project. -/
theorem threshold_from_two_searches (b : ℕ) (costs : List ℕ)
    (hpositive : ∀ c ∈ costs, 0 < c) (t : ℕ)
    (ht : MinimumOrZero (fun c => (c ∈ costs ∧ b < c) ∨
      (b < c ∧ c ≤ 2*b ∧ SubsetSum.Reachable costs c)) t) :
    t = (BudgetThreshold.compute b costs).ret.getD 0 := by
  let P (c : ℕ) := (c ∈ costs ∧ b < c) ∨ (b < c ∧ c ≤ 2*b ∧ SubsetSum.Reachable costs c)
  have hPS (c : ℕ) (h : P c) : b < c ∧ SubsetSum.Reachable costs c := by
    rcases h with ⟨hc, hb⟩ | ⟨hb, _, hR⟩
    · exact ⟨hb, [c], List.singleton_sublist.mpr hc, by simp⟩
    · exact ⟨hb, hR⟩
  cases hret : (BudgetThreshold.compute b costs).ret with
  | none =>
      have hfit := (BudgetThreshold.compute_eq_none_iff b costs).mp hret
      rcases ht with ⟨rfl, _⟩ | ⟨ht, _⟩
      · rfl
      · obtain ⟨hlt, xs, hsub, hsum⟩ := hPS t ht
        have hle (small big : List ℕ) (h : small.Sublist big) : small.sum ≤ big.sum := by
          induction h with
          | slnil => rfl
          | cons c _ ih => simp only [List.sum_cons]; omega
          | cons_cons c _ ih => simpa only [List.sum_cons] using Nat.add_le_add_left ih c
        have hh := hle xs costs hsub
        omega
  | some r =>
      obtain ⟨hrb, hrReach, hrLeast⟩ := (BudgetThreshold.compute_eq_some_iff b r costs).mp hret
      have hrP : P r := by
        by_cases hsmall : r ≤ 2*b
        · exact Or.inr ⟨hrb, hsmall, hrReach⟩
        · obtain ⟨xs, hsub, hsum⟩ := hrReach
          cases xs with
          | nil => simp at hsum; omega
          | cons x xs =>
              have hhead : x ∈ costs := hsub.subset List.mem_cons_self
              have hxpos := hpositive x hhead
              simp only [List.sum_cons] at hsum
              by_cases hx : b < x
              · have hxR : SubsetSum.Reachable costs x := ⟨[x], List.singleton_sublist.mpr hhead, by simp⟩
                exact Or.inl ⟨by rwa [show x = r by have := hrLeast x hx hxR; omega] at hhead,
                  by omega⟩
              · have htail : SubsetSum.Reachable costs xs.sum :=
                  ⟨xs, ((List.Sublist.refl xs).cons x).trans hsub, rfl⟩
                have hl := hrLeast xs.sum (by omega) htail
                omega
      rcases ht with ⟨_, hempty⟩ | ⟨htP, htLeast⟩
      · exact (hempty r hrP).elim
      · have htR := hPS t htP
        exact (hrLeast t htR.1 htR.2).antisymm' (htLeast r hrP)

private theorem foldCost_nonunit (b : ℕ) (costs : List ℕ) (init : CostSummary) :
    (costs.foldl (extendCost b) init).nonunit =
      (init.nonunit || costs.any (fun cost => decide (1 < cost))) := by
  induction costs generalizing init with
  | nil => simp
  | cons c costs ih =>
      by_cases hc : 1 < c
      · simp [List.foldl_cons, ih, extendCost, hc]
      · simp [List.foldl_cons, ih, extendCost, hc]

private theorem prefixCost_nonunit_of_not_unit {n m : ℕ} (E : RationalElection n m)
    (h : ¬ E.unitCosts) : (prefixCost E m).nonunit = true := by
  classical
  obtain ⟨c, hc⟩ := not_forall.mp h
  have hc' : 1 < E.cost c := by have := E.cost_pos c; omega
  have hx : E.cost c ∈ E.costList := List.mem_map.mpr ⟨c, by simp, rfl⟩
  have ha : E.costList.any (fun cost => decide (1 < cost)) = true :=
    List.any_eq_true.mpr ⟨E.cost c, hx, decide_eq_true hc'⟩
  rw [prefixCost, List.take_of_length_le (costList_length E).le, foldCost_nonunit, ha]
  rfl

private structure ScanState {n m : ℕ} (E : RationalElection n m) (base : ℕ)
    (seed : RAM.Memory ℚ) (i : ℕ) (s : RAM.Memory ℚ) : Prop where
  input : CandidateInput E base s
  zero : s.data Scalar.zero = 0
  one : s.data Scalar.one = 1
  budget : s.data Scalar.budget = (E.budget : ℚ)
  total : s.data Scalar.total = ((prefixCost E i).total : ℚ)
  nonunit : s.data Scalar.nonunit = cellData (prefixCost E i).nonunit
  best : s.data Scalar.best = ((prefixCost E i).expensive : ℚ)
  high : ∀ a, 16 ≤ a → s.data a = seed.data a
  saved : s.index Address.saved = base+17
  address : ∀ a, a < 2 ∨ 32 ≤ a → s.index a = seed.index a

/-- Read every candidate exactly once and preserve the input and backup regions. -/
theorem scanCosts_correct {n m : ℕ} (E : RationalElection n m) (base : ℕ)
    (s : RAM.Memory ℚ) (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hdim : s.index Address.candidates = m) (hout : s.index Address.output = base)
    (hlim : s.index Address.scratchLimit = 16) (hbase : 16 ≤ base)
    (hroom : base+2+m ≤ addressLimit E) (hInit : ScanState E base s 0 s) :
    ∃ k t, k ≤ 19*m+5 ∧ RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) scanCosts s k t ∧
      CandidateCursor m base m t ∧ ScanState E base s m t := by
  let P := DataInvariant E
  let cap := addressLimit E
  let I := ScanState E base s
  have hIFrame (i : ℕ) {u v : RAM.Memory ℚ} (hframe : CursorFrame u v) (hI : I i u) : I i v := by
    obtain ⟨hdata, hindex⟩ := hframe
    refine ⟨⟨by rw [hdata]; exact hI.input.1, by rw [hdata]; exact hI.input.2⟩,
      by rw [hdata]; exact hI.zero, by rw [hdata]; exact hI.one, by rw [hdata]; exact hI.budget,
      by rw [hdata]; exact hI.total, by rw [hdata]; exact hI.nonunit, by rw [hdata]; exact hI.best,
      by rw [hdata]; exact hI.high,
      (hindex _ (by decide) (by decide) (by decide)).trans hI.saved, ?_⟩
    intro a ha
    exact (hindex a (by unfold Address.outer; omega) (by unfold Address.cost; omega)
      (by unfold Address.savedCost; omega)).trans (hI.address a ha)
  have hStep : ∀ i < m, ∀ w, MemoryBound P cap w → CandidateCursor m base i w → I i w →
      ∃ k t, k ≤ 14 ∧ RAM.Block.Eval (MemoryBound P cap) (.seq readOriginalCost scanCostBody) w k t ∧
        CandidateCursor m base i t ∧ I (i+1) t := by
    intro i hi w hw hcur hI
    let c : Fin m := ⟨i, hi⟩
    let v := w.putData Scalar.cost (E.cost c : ℚ)
    obtain ⟨j, hj, eread, hvcur, hvinput⟩ :=
      readCandidateCost_correct E P cap base c w hw hbase hI.input hcur
    have hv : MemoryBound P cap v := eread.safe_end
    have hvframe (a : ℕ) (ha : a ≠ Scalar.cost) : v.data a = w.data a := by simp [v, ha]
    have hvCost : v.data Scalar.cost = (E.cost c : ℚ) := by simp [v]
    have hvZero : v.data Scalar.zero = 0 := (hvframe _ (by decide)).trans hI.zero
    have hvOne : v.data Scalar.one = 1 := (hvframe _ (by decide)).trans hI.one
    have hvTotal : v.data Scalar.total = ((prefixCost E i).total : ℚ) :=
      (hvframe _ (by decide)).trans hI.total
    have hvNonunit : v.data Scalar.nonunit = cellData (prefixCost E i).nonunit :=
      (hvframe _ (by decide)).trans hI.nonunit
    have hvBest : v.data Scalar.best = ((prefixCost E i).expensive : ℚ) :=
      (hvframe _ (by decide)).trans hI.best
    have hvBudget : v.data Scalar.budget = (E.budget : ℚ) :=
      (hvframe _ (by decide)).trans hI.budget
    have hNext : prefixCost E (i+1) = extendCost E.budget (prefixCost E i) (E.cost c) :=
      prefixCost_next E c
    have hvBest₀ : 0 ≤ v.data Scalar.best := by rw [hvBest]; positivity
    have hOne : P (1 : ℚ) := Or.inr ⟨1, by unfold workMaximum; omega, by norm_num⟩
    have hSum : P (v.data Scalar.total + v.data Scalar.cost) := by
      rw [hvTotal, hvCost, ← Nat.cast_add]
      refine Or.inr ⟨_, ?_, rfl⟩
      have h := prefixCost_total_le E (i+1)
      rw [hNext] at h
      exact h.trans (by unfold workMaximum; omega)
    obtain ⟨k,t,hk,et,hti,htt,htflag,htbest,htframe⟩ :=
      scanCostBody_correct P cap v hv hvZero hvBest₀ hOne hSum
    have hFrameHigh (a : ℕ) (ha : 16 ≤ a) : t.data a = v.data a :=
      htframe a (by unfold Scalar.total; omega) (by unfold Scalar.nonunit; omega)
        (by unfold Scalar.best; omega)
    have htInput : CandidateInput E base t := by
      refine ⟨fun a ha => ?_, fun a ha ham => ?_⟩
      · rw [hFrameHigh _ (by omega)]
        exact hvinput.1 a ha
      · exact (hFrameHigh a ha).trans (hvinput.2 a ha ham)
    refine ⟨j+k, t, by omega, eread.seq et, ?_, htInput, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [CandidateCursor, hti] using hvcur
    · exact (htframe _ (by decide) (by decide) (by decide)).trans hvZero
    · exact (htframe _ (by decide) (by decide) (by decide)).trans hvOne
    · exact (htframe _ (by decide) (by decide) (by decide)).trans hvBudget
    · rw [htt, hvTotal, hvCost, hNext]
      simp [extendCost]
    · rw [htflag, hvOne, hvCost, hvNonunit, hNext]
      by_cases h : 1 < E.cost c
      · have h' : (1 : ℚ) < (E.cost c : ℚ) := by exact_mod_cast h
        simp [extendCost, cellData, h, h']
      · have h' : ¬ (1 : ℚ) < (E.cost c : ℚ) := by exact_mod_cast h
        simp [extendCost, h, h']
    · rw [htbest, hvBudget, hvCost, hvBest, hNext]
      push_cast
      simp only [extendCost, Nat.cast_lt, Nat.cast_eq_zero]
      split_ifs <;> simp
    · intro a ha
      exact (hFrameHigh a ha).trans ((hvframe a (by unfold Scalar.cost; omega)).trans (hI.high a ha))
    · rw [hti]
      exact hI.saved
    · intro a ha
      rw [hti]
      exact hI.address a ha
  obtain ⟨k,t,hk,ht,htcur,htstate⟩ := forCandidates_correct P cap m base 14 s scanCostBody I
    hs hdim hout hlim hroom hInit hIFrame hStep
  exact ⟨k,t,by simpa only [Nat.mul_comm m 19] using hk,ht,htcur,htstate⟩

/-- Widen the safety predicate on each intermediate state of a structured evaluation. -/
theorem eval_weaken {P Q : RAM.Memory ℚ → Prop} {b : RAM.Block}
    {s t : RAM.Memory ℚ} {k : ℕ} (h : RAM.Block.Eval P b s k t)
    (hPQ : ∀ v, P v → Q v) : RAM.Block.Eval Q b s k t := by
  induction h with
  | skip hs => exact .skip (hPQ _ hs)
  | op hs ht he => exact .op (hPQ _ hs) (hPQ _ ht) he
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branchTrue hc _ ih => exact .branchTrue hc ih
  | branchFalse hc _ ih => exact .branchFalse hc ih
  | loopFalse hc hs => exact .loopFalse hc (hPQ _ hs)
  | loopTrue hc _ _ ih₁ ih₂ => exact .loopTrue hc ih₁ ih₂

private theorem addressLimit_room {n m : ℕ} (E : RationalElection n m) :
    resultAddress n m+64 ≤ addressLimit E := by
  unfold addressLimit
  omega

private theorem outputPointer_bounded {n m : ℕ} (E : RationalElection n m) :
    ∃ t : RAM.Memory ℚ, RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E))
        outputPointer E.ramStart.memory (35 + n * (4 * m + 5) + 1) t ∧
      t.index Address.output = resultAddress n m ∧ t.data = E.ramStart.data ∧
      (∀ a, a ≠ Address.output → a ≠ Address.outer → a ≠ Address.inner →
        t.index a = E.ramStart.index a) := by
  obtain ⟨t, ht, hptr, hd, hframe⟩ := outputPointer_correct E
  refine ⟨t, eval_weaken ht ?_, hptr, hd, hframe⟩
  intro v hv
  refine ⟨?_, fun a => (hv.2 a).trans ?_⟩
  · unfold RAM.Memory.AllData
    rw [hv.1]
    exact ramStart_dataInvariant E
  · have h := addressLimit_room E
    omega

/-- Set up the cost pass and keep a copy of each input word that may be overwritten. -/
theorem prepareInitial_correct {n m : ℕ} (E : RationalElection n m) :
    let base := resultAddress n m
    ∃ t : RAM.Memory ℚ, RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E))
        prepareInitial E.ramStart.memory (75 + n*(4*m+5)) t ∧
      t.index Address.output = base ∧ t.index Address.saved = base+17 ∧
      t.index Address.scratchLimit = 16 ∧ ScanState E base t 0 t ∧
      (∀ a, 16 ≤ a → (a ≤ base ∨ base+17 ≤ a) → t.data a = E.ramStart.data a) ∧
      (∀ a, a < 2 ∨ 32 ≤ a → t.index a = E.ramStart.index a) := by
  let base := resultAddress n m
  have hbase : 33 ≤ base := by dsimp [base, resultAddress]; omega
  have hroom : base+64 ≤ addressLimit E := addressLimit_room E
  obtain ⟨u, eu, huo, hud, hui⟩ := outputPointer_bounded E
  obtain ⟨v, ev, hvs, hvi, hvbackup, hvframe⟩ := saveScalars_correct (DataInvariant E)
    (addressLimit E) u eu.safe_end (by rw [huo]; omega) (by rw [huo]; omega)
  have hP0 : DataInvariant E (0 : ℚ) := Or.inr ⟨0, by omega, by norm_num⟩
  have hP1 : DataInvariant E (1 : ℚ) := Or.inr ⟨1, by unfold workMaximum; omega, by norm_num⟩
  obtain ⟨t, et, hzero, hone, htotal, hnonunit, hbest, hlimit, hindex, hframe⟩ :=
    initializeScan_correct (DataInvariant E) (addressLimit E) v ev.safe_end (by omega) hP0 hP1
  have htotalSteps : 35 + n*(4*m+5)+1+(33+6) = 75+n*(4*m+5) := by omega
  have heval : RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) prepareInitial
      E.ramStart.memory (75 + n*(4*m+5)) t := by
    simpa only [prepareInitial, htotalSteps] using eu.seq (ev.seq et)
  have hTptr : t.index Address.output = base :=
    (hindex _ (by decide)).trans ((hvi _ (by decide)).trans huo)
  have hTsaved : t.index Address.saved = base+17 :=
    (hindex _ (by decide)).trans (hvs.trans (congrArg (·+17) huo))
  have hhigh (a : ℕ) (ha : 16 ≤ a) (hr : a ≤ base ∨ base+17 ≤ a) :
      t.data a = E.ramStart.data a := by
    rw [hframe a (Or.inr (by omega)), hvframe a (by simpa only [huo] using hr), hud]
  have hbackup : CandidateInput E base t := by
    refine ⟨fun a ha => ?_, fun a ha ham => ?_⟩
    · rw [hframe _ (Or.inr (by omega))]
      simpa only [huo, hud] using hvbackup a ha
    · apply hhigh a ha (Or.inl ?_)
      dsimp only [base, resultAddress]
      omega
  have hbgt : t.data Scalar.budget = (E.budget : ℚ) := by
    rw [hframe Scalar.budget (Or.inl rfl),
      hvframe Scalar.budget (Or.inl (by rw [huo]; unfold Scalar.budget; omega)),
      hud, ramStart_budget]
  have hI : ScanState E base t 0 t :=
    ⟨hbackup, hzero, hone, hbgt, htotal, hnonunit, hbest, fun _ _ => rfl, hTsaved, fun _ _ => rfl⟩
  refine ⟨t, heval, hTptr, hTsaved, hlimit, hI, hhigh, ?_⟩
  intro a ha
  have ho : a ≠ Address.output := by unfold Address.output; omega
  have hout : a ≠ Address.outer := by unfold Address.outer; omega
  have hin : a ≠ Address.inner := by unfold Address.inner; omega
  have hsav : a ≠ Address.saved := by unfold Address.saved; omega
  have hlim : a ≠ Address.scratchLimit := by unfold Address.scratchLimit; omega
  exact (hindex a hlim).trans ((hvi a hsav).trans (hui a ho hout hin))

/-- Advance a pointer by an integral scalar count, leaving every other pointer unchanged. -/
theorem advancePointer_correct {n m : ℕ} (E : RationalElection n m) (up : Bool) (addr fuel : ℕ)
    (s : RAM.Memory ℚ) (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hroom : up = true → s.index addr + fuel ≤ addressLimit E)
    (hfuel : fuel ≤ workMaximum E) (hoff : s.data Scalar.offset = (fuel : ℚ))
    (hzero : s.data Scalar.zero = 0) (hone : s.data Scalar.one = 1) :
    ∃ t : RAM.Memory ℚ, RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E))
        (advancePointer up addr) s (4*fuel+1) t ∧
      t.index addr = (if up then s.index addr+fuel else s.index addr-fuel) ∧
      t.data Scalar.offset = 0 ∧ (∀ a, a ≠ addr → t.index a = s.index a) ∧
      (∀ a, a ≠ Scalar.offset → t.data a = s.data a) := by
  let Safe := MemoryBound (DataInvariant E) (addressLimit E)
  let loc (i : ℕ) := if up then s.index addr+i else s.index addr-i
  let Inv (i : ℕ) (v : RAM.Memory ℚ) := Safe v ∧ v.index addr = loc i ∧
    v.data Scalar.offset = ((fuel-i : ℕ) : ℚ) ∧ (∀ a, a ≠ addr → v.index a = s.index a) ∧
    (∀ a, a ≠ Scalar.offset → v.data a = s.data a)
  have hInit : Inv 0 s := ⟨hs, by simp [loc], by simpa using hoff, fun _ _ => rfl, fun _ _ => rfl⟩
  let Body := RAM.Block.straight [advancePointerInstr up addr, .sub Scalar.offset Scalar.offset Scalar.one]
  have hStep : ∀ i < fuel, ∀ v, Inv i v → (RAM.Cond.scalarLT Scalar.zero Scalar.offset).test v = true ∧
      ∃ t, RAM.Block.Eval Safe Body v 2 t ∧ Inv (i+1) t := by
    intro i hi v h
    obtain ⟨hv, hvptr, hvoff, hvindex, hvframe⟩ := h
    have hVZero : v.data Scalar.zero = 0 := (hvframe _ (by decide)).trans hzero
    have hVOne : v.data Scalar.one = 1 := (hvframe _ (by decide)).trans hone
    have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.offset).test v = true := by
      have hpos : 0 < fuel-i := by omega
      simp [RAM.Cond.test, hVZero, hvoff, hpos]
    let w := v.putIndex addr (loc (i+1))
    have hw : Safe w := hv.setAddress (by
      cases hup : up
      · simp only [loc, hup, Bool.false_eq_true, if_false]
        exact (Nat.sub_le ..).trans (hs.2 _)
      · simp only [loc, hup, if_true]
        exact (Nat.add_le_add_left (Nat.succ_le_of_lt hi) _).trans (hroom hup))
    have ew : RAM.Block.Eval Safe (.op (advancePointerInstr up addr)) v 1 w := by
      cases hup : up
      · have hloc : v.index addr-1 = loc (i+1) := by
          rw [hvptr]
          simp only [loc, hup, Bool.false_eq_true, if_false]
          omega
        have hw' : Safe (v.putIndex addr (v.index addr-1)) := by rw [hloc]; exact hw
        simpa only [w, advancePointerInstr, hup, Bool.false_eq_true, if_false, hloc] using
          RAM.Block.Eval.op_decr v addr addr hv hw'
      · have hloc : v.index addr+1 = loc (i+1) := by
          rw [hvptr]
          simp only [loc, hup, if_true]
          omega
        have hw' : Safe (v.putIndex addr (v.index addr+1)) := by rw [hloc]; exact hw
        simpa only [w, advancePointerInstr, hup, if_true, hloc] using
          RAM.Block.Eval.op_incr v addr addr hv hw'
    let t := w.putData Scalar.offset (w.data Scalar.offset-w.data Scalar.one)
    have hval : w.data Scalar.offset-w.data Scalar.one = ((fuel-(i+1) : ℕ) : ℚ) := by
      change v.data Scalar.offset-v.data Scalar.one = _
      rw [hvoff, hVOne, show fuel-i = fuel-(i+1)+1 by omega, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
    have hvalP : DataInvariant E ((fuel-(i+1) : ℕ) : ℚ) :=
      Or.inr ⟨fuel-(i+1), (Nat.sub_le ..).trans hfuel, rfl⟩
    have ht : Safe t := hw.store (hval.symm ▸ hvalP)
    have et := RAM.Block.Eval.op_sub w Scalar.offset Scalar.offset Scalar.one hw ht
    refine ⟨hTest, t, ew.seq (et.seq (RAM.Block.Eval.skip ht)), ht, ?_, ?_, ?_, ?_⟩
    · simp [t, w]
    · simp [t, hval]
    · intro a ha
      simpa [t, w, ha] using hvindex a ha
    · intro a ha
      simpa [t, w, ha] using hvframe a ha
  obtain ⟨t, et, ht, hptr, hval, hi, hd⟩ := RAM.Block.Eval.loop_invariant_exact (safe := Safe) (I := Inv)
    s fuel 2 hInit hStep (by
      intro v hv
      have hVZero : v.data Scalar.zero = 0 := (hv.2.2.2.2 _ (by decide)).trans hzero
      exact ⟨by simp [RAM.Cond.test, hVZero, hv.2.2.1], hv.1⟩)
  refine ⟨t, ?_, hptr, by simpa using hval, hi, hd⟩
  simpa only [advancePointer, Body, Nat.mul_comm fuel 4] using et

private theorem dataInvariant_nat {n m : ℕ} (E : RationalElection n m) (x : ℕ)
    (hx : x ≤ workMaximum E) : DataInvariant E (x : ℚ) := Or.inr ⟨x, hx, rfl⟩

private def TableFrame (base cutoff : ℕ) (s t : RAM.Memory ℚ) : Prop :=
  (∀ a, a ≠ Address.tableStart → a ≠ Address.tableEnd → t.index a = s.index a) ∧
    ∀ a, a ≠ Scalar.cutoff → a ≠ Scalar.remaining → a < base ∨ base+cutoff < a →
      t.data a = s.data a

/-- Initialize the subset-sum table for the empty selection. -/
theorem initializeTable_correct {n m : ℕ} (E : RationalElection n m) (base : ℕ)
    (s : RAM.Memory ℚ) (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hsaved : s.index Address.saved = base) (hbase : 16 ≤ base)
    (hroom : base+2*E.budget ≤ addressLimit E) (hb : s.data Scalar.budget = (E.budget : ℚ))
    (hz : s.data Scalar.zero = 0) (ho : s.data Scalar.one = 1) :
    ∃ t : RAM.Memory ℚ, RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E))
        initializeTable s (10*E.budget+6) t ∧
      t.index Address.tableStart = base ∧ t.index Address.tableEnd = base+2*E.budget ∧
      t.data Scalar.cutoff = ((2*E.budget : ℕ) : ℚ) ∧
      (∀ j ≤ 2*E.budget, t.data (base+j) = if j = 0 then 1 else 0) ∧
      TableFrame base (2*E.budget) s t := by
  let cap := addressLimit E
  let P := DataInvariant E
  let L := 2*E.budget
  let Safe := MemoryBound P cap
  let a := s.putIndex Address.tableStart (s.index Address.saved)
  let b := a.putIndex Address.tableEnd (a.index Address.saved)
  let c := b.putData (b.index Address.tableEnd) (b.data Scalar.one)
  let d := c.putData Scalar.cutoff (c.data Scalar.budget + c.data Scalar.budget)
  let u := d.putData Scalar.remaining (d.data Scalar.cutoff)
  have ha : Safe a := hs.setAddress (by rw [hsaved]; omega)
  have haSaved : a.index Address.saved = base := by simpa [a, Address.saved, Address.tableStart] using hsaved
  have hbEnd : b.index Address.tableEnd = base := by simp [b, haSaved]
  have hbSafe : Safe b := ha.setAddress (by rw [haSaved]; omega)
  have hc : Safe c := hbSafe.store (hbSafe.1 _)
  have hcFrame (r : ℕ) (hr : r ≠ base) : c.data r = s.data r := by
    change (b.putData (b.index Address.tableEnd) (b.data Scalar.one)).data r = b.data r
    rw [hbEnd, RAM.Memory.putData_ne b hr]
  have hcAt : c.data base = s.data Scalar.one := by
    change (b.putData (b.index Address.tableEnd) (b.data Scalar.one)).data base = b.data Scalar.one
    rw [hbEnd, RAM.Memory.putData_same]
  have hcBudget : c.data Scalar.budget = (E.budget : ℚ) :=
    (hcFrame _ (by unfold Scalar.budget; omega)).trans hb
  have hsum : c.data Scalar.budget + c.data Scalar.budget = (L : ℚ) := by
    rw [hcBudget]
    push_cast [L]
    ring
  have hdSafe : Safe d := hc.store (hsum.symm ▸ dataInvariant_nat E L (by unfold workMaximum; omega))
  have hu : Safe u := hdSafe.store (hdSafe.1 _)
  have eA := RAM.Block.Eval.op_addrCopy s Address.tableStart Address.saved hs ha
  have eB := RAM.Block.Eval.op_addrCopy a Address.tableEnd Address.saved ha hbSafe
  have eC := RAM.Block.Eval.op_store b Address.tableEnd Scalar.one hbSafe hc
  have eD := RAM.Block.Eval.op_add c Scalar.cutoff Scalar.budget Scalar.budget hc hdSafe
  have eU := RAM.Block.Eval.op_copy d Scalar.remaining Scalar.cutoff hdSafe hu
  have ePre : RAM.Block.Eval Safe
      (.straight [.addrCopy Address.tableStart Address.saved, .addrCopy Address.tableEnd Address.saved,
        .store Address.tableEnd Scalar.one, .add Scalar.cutoff Scalar.budget Scalar.budget,
        .copy Scalar.remaining Scalar.cutoff]) s 5 u :=
    eA.seq (eB.seq (eC.seq (eD.seq (eU.seq (RAM.Block.Eval.skip hu)))))
  let Inv (i : ℕ) (v : RAM.Memory ℚ) :=
    Safe v ∧ v.index Address.tableStart = base ∧ v.index Address.tableEnd = base+i ∧
      v.data Scalar.cutoff = (L : ℚ) ∧ v.data Scalar.remaining = ((L-i : ℕ) : ℚ) ∧
      v.data Scalar.zero = 0 ∧ v.data Scalar.one = 1 ∧
      (∀ j ≤ i, v.data (base+j) = if j = 0 then 1 else 0) ∧ TableFrame base i s v
  have hInit : Inv 0 u := by
    have hZero : Scalar.zero ≠ base := by unfold Scalar.zero; omega
    have hOne : Scalar.one ≠ base := by unfold Scalar.one; omega
    have hCut : base ≠ Scalar.cutoff := by unfold Scalar.cutoff; omega
    have hRemain : base ≠ Scalar.remaining := by unfold Scalar.remaining; omega
    have hS : u.index Address.tableStart = base := by
      simpa [u, d, c, b, a, Address.tableStart, Address.tableEnd, Address.saved] using hsaved
    refine ⟨hu, hS, by simp [u, d, c, hbEnd], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [u, d, Scalar.cutoff, Scalar.remaining] using hsum
    · simpa [u, d] using hsum
    · have hd0 : u.data Scalar.zero = c.data Scalar.zero := by
        simp only [u, d, RAM.Memory.putData_ne _ (show Scalar.zero ≠ Scalar.remaining by decide),
          RAM.Memory.putData_ne _ (show Scalar.zero ≠ Scalar.cutoff by decide)]
      exact hd0.trans ((hcFrame _ hZero).trans hz)
    · have hd1 : u.data Scalar.one = c.data Scalar.one := by
        simp only [u, d, RAM.Memory.putData_ne _ (show Scalar.one ≠ Scalar.remaining by decide),
          RAM.Memory.putData_ne _ (show Scalar.one ≠ Scalar.cutoff by decide)]
      exact hd1.trans ((hcFrame _ hOne).trans ho)
    · intro j hj
      have h : j = 0 := by omega
      subst j
      simp only [Nat.add_zero, ite_true]
      have hdu : u.data base = c.data base := by simp only [u, d, RAM.Memory.putData_ne _ hRemain,
        RAM.Memory.putData_ne _ hCut]
      exact hdu.trans (hcAt.trans ho)
    · intro r h1 h2
      simp [u, d, c, b, a, h1, h2]
    · intro r h1 h2 hr
      have h3 : r ≠ base := by omega
      have hdu : u.data r = c.data r := by
        simp only [u, d, RAM.Memory.putData_ne _ h1, RAM.Memory.putData_ne _ h2]
      exact hdu.trans (hcFrame r h3)
  let Body := RAM.Block.straight [.incr Address.tableEnd Address.tableEnd,
    .store Address.tableEnd Scalar.zero, .sub Scalar.remaining Scalar.remaining Scalar.one]
  have hStep : ∀ i < L, ∀ v, Inv i v →
      (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test v = true ∧
        ∃ t, RAM.Block.Eval Safe Body v 3 t ∧ Inv (i+1) t := by
    intro i hi v hv
    obtain ⟨hSafe, hStart, hEnd, hCut, hRem, hZero, hOne, hTable, hFrame⟩ := hv
    have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test v = true := by
      have hpos : 0 < L-i := by omega
      simp [RAM.Cond.test, hZero, hRem, hpos]
    let va := v.putIndex Address.tableEnd (v.index Address.tableEnd+1)
    let vb := va.putData (va.index Address.tableEnd) (va.data Scalar.zero)
    let t := vb.putData Scalar.remaining (vb.data Scalar.remaining - vb.data Scalar.one)
    have hva : Safe va := hSafe.setAddress (by rw [hEnd]; dsimp [L, cap] at *; omega)
    have hvb : Safe vb := hva.store (hva.1 _)
    have hEndA : va.index Address.tableEnd = base+(i+1) := by simp [va, hEnd, Nat.add_assoc]
    have hStore (r : ℕ) (hr : r ≠ base+(i+1)) : vb.data r = v.data r := by
      change (va.putData (va.index Address.tableEnd) (va.data Scalar.zero)).data r = va.data r
      rw [hEndA, RAM.Memory.putData_ne _ hr]
    have hStoreAt : vb.data (base+(i+1)) = v.data Scalar.zero := by
      change (va.putData (va.index Address.tableEnd) (va.data Scalar.zero)).data (base+(i+1)) = va.data Scalar.zero
      rw [hEndA, RAM.Memory.putData_same]
    have hRemain : vb.data Scalar.remaining - vb.data Scalar.one = ((L-(i+1) : ℕ) : ℚ) := by
      rw [hStore _ (by unfold Scalar.remaining; omega), hStore _ (by unfold Scalar.one; omega), hOne, hRem]
      have hNum : L-i = L-(i+1)+1 := by omega
      rw [hNum, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have ht : Safe t := hvb.store (hRemain.symm ▸ dataInvariant_nat E (L-(i+1)) (by
      unfold workMaximum
      dsimp [L]
      omega))
    have eVA := RAM.Block.Eval.op_incr v Address.tableEnd Address.tableEnd hSafe hva
    have eVB := RAM.Block.Eval.op_store va Address.tableEnd Scalar.zero hva hvb
    have eT := RAM.Block.Eval.op_sub vb Scalar.remaining Scalar.remaining Scalar.one hvb ht
    have hData (r : ℕ) (h1 : r ≠ base+(i+1)) (h2 : r ≠ Scalar.remaining) : t.data r = v.data r := by
      simpa [t, h2] using hStore r h1
    have hIndex (r : ℕ) (h1 : r ≠ Address.tableEnd) : t.index r = v.index r := by simp [t, vb, va, h1]
    refine ⟨hTest, t, eVA.seq (eVB.seq (eT.seq (RAM.Block.Eval.skip ht))), ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hIndex _ (by decide)).trans hStart
    · exact hEndA
    · exact (hData _ (by unfold Scalar.cutoff; omega) (by decide)).trans hCut
    · simp [t, hRemain]
    · exact (hData _ (by unfold Scalar.zero; omega) (by decide)).trans hZero
    · exact (hData _ (by unfold Scalar.one; omega) (by decide)).trans hOne
    · intro j hj
      by_cases h : j ≤ i
      · rw [hData _ (by omega) (by unfold Scalar.remaining; omega)]
        exact hTable j h
      · have e : j = i+1 := by omega
        subst j
        have hh : base+(i+1) ≠ Scalar.remaining := by unfold Scalar.remaining; omega
        simp only [t, RAM.Memory.putData_ne _ hh, hStoreAt, hZero, Nat.succ_ne_zero, if_false]
    · intro r h1 h2
      exact (hIndex r h2).trans (hFrame.1 r h1 h2)
    · intro r h1 h2 h3
      have hne : r ≠ base+(i+1) := by omega
      exact (hData r hne h2).trans (hFrame.2 r h1 h2 (by omega))
  have hStop : ∀ t, Inv L t → (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test t = false ∧ Safe t := by
    intro t h
    exact ⟨by simp [RAM.Cond.test, h.2.2.2.2.1, h.2.2.2.2.2.1], h.1⟩
  obtain ⟨t, et, ht, hspos, hepos, hcut, _, _, _, htable, hframe⟩ :=
    RAM.Block.Eval.loop_invariant_exact (safe := Safe) (I := Inv) u L 3 hInit hStep hStop
  have htime : 5+(L*(3+2)+1) = 10*E.budget+6 := by dsimp [L]; omega
  refine ⟨t, ?_, hspos, hepos, hcut, htable, hframe⟩
  simpa only [initializeTable, Body, htime] using ePre.seq et

private def SeekFrame (s t : RAM.Memory ℚ) : Prop :=
  (∀ a, a ≠ Address.source → a ≠ Address.target → t.index a = s.index a) ∧
    ∀ a, a ≠ Scalar.offset → a ≠ Scalar.remaining → t.data a = s.data a

/-- Position the two cursors used in the descending subset-sum update. -/
theorem shiftSetup_correct {n m : ℕ} (E : RationalElection n m) (c : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hc : c ≤ 2*E.budget) (hcost : s.data Scalar.cost = (c : ℚ))
    (hcut : s.data Scalar.cutoff = ((2*E.budget : ℕ) : ℚ))
    (hzero : s.data Scalar.zero = 0) (hone : s.data Scalar.one = 1) :
    ∃ t : RAM.Memory ℚ, RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E))
        shiftSetup s (4*c+6) t ∧
      t.index Address.target = s.index Address.tableEnd ∧
      t.index Address.source = s.index Address.tableEnd-c ∧
      t.data Scalar.remaining = ((2*E.budget-c+1 : ℕ) : ℚ) ∧ SeekFrame s t := by
  let P := DataInvariant E
  let cap := addressLimit E
  let Safe := MemoryBound P cap
  let a := s.putIndex Address.target (s.index Address.tableEnd)
  let b := a.putIndex Address.source (a.index Address.tableEnd)
  let u := b.putData Scalar.offset (b.data Scalar.cost)
  have ha : Safe a := hs.setAddress (hs.2 _)
  have hb : Safe b := ha.setAddress (ha.2 _)
  have hu : Safe u := hb.store (hb.1 _)
  have eA := RAM.Block.Eval.op_addrCopy s Address.target Address.tableEnd hs ha
  have eB := RAM.Block.Eval.op_addrCopy a Address.source Address.tableEnd ha hb
  have eU := RAM.Block.Eval.op_copy b Scalar.offset Scalar.cost hb hu
  have ePre : RAM.Block.Eval Safe
      (.straight [.addrCopy Address.target Address.tableEnd,
        .addrCopy Address.source Address.tableEnd, .copy Scalar.offset Scalar.cost]) s 3 u :=
    eA.seq (eB.seq (eU.seq (RAM.Block.Eval.skip hu)))
  have uOff : u.data Scalar.offset = (c : ℚ) := by simpa [u, b, a] using hcost
  have uZero : u.data Scalar.zero = 0 := by simpa [u, b, a, Scalar.zero, Scalar.offset] using hzero
  have uOne : u.data Scalar.one = 1 := by simpa [u, b, a, Scalar.one, Scalar.offset] using hone
  have uSource : u.index Address.source = s.index Address.tableEnd := by
    simp [u, b, a, Address.tableEnd, Address.target]
  have uTarget : u.index Address.target = s.index Address.tableEnd := by
    simp [u, b, a, Address.source, Address.target]
  have hcmax : c ≤ workMaximum E := by unfold workMaximum; omega
  obtain ⟨v,ev,hVP,vOff,vIndex,vData⟩ := advancePointer_correct E false Address.source c u hu
    (by intro h; cases h) hcmax uOff uZero uOne
  have hV : Safe v := ev.safe_end
  have hVCost : v.data Scalar.cost = (c : ℚ) := by
    rw [vData _ (by decide)]
    simpa [u, b, a, Scalar.cost, Scalar.offset] using hcost
  have hVCut : v.data Scalar.cutoff = ((2*E.budget : ℕ) : ℚ) := by
    rw [vData _ (by decide)]
    simpa [u, b, a, Scalar.cutoff, Scalar.offset] using hcut
  have hVOne : v.data Scalar.one = 1 := (vData _ (by decide)).trans uOne
  let w := v.putData Scalar.remaining (v.data Scalar.cutoff - v.data Scalar.cost)
  let t := w.putData Scalar.remaining (w.data Scalar.remaining + w.data Scalar.one)
  have hWData : v.data Scalar.cutoff - v.data Scalar.cost = ((2*E.budget-c : ℕ) : ℚ) := by
    rw [hVCut, hVCost, Nat.cast_sub hc]
  have hw : Safe w := hV.store (hWData.symm ▸ Or.inr ⟨2*E.budget-c,
    by unfold workMaximum; omega, rfl⟩)
  have hTData : w.data Scalar.remaining + w.data Scalar.one = ((2*E.budget-c+1 : ℕ) : ℚ) := by
    rw [show w.data Scalar.remaining = ((2*E.budget-c : ℕ) : ℚ) by simpa only [w, RAM.Memory.putData_same] using hWData,
      show w.data Scalar.one = 1 by simpa only [w, RAM.Memory.putData_ne _ (show Scalar.one ≠ Scalar.remaining by decide)] using hVOne,
      Nat.cast_add, Nat.cast_one]
  have ht : Safe t := hw.store (hTData.symm ▸ Or.inr ⟨2*E.budget-c+1,
    by unfold workMaximum; omega, rfl⟩)
  have eW := RAM.Block.Eval.op_sub v Scalar.remaining Scalar.cutoff Scalar.cost hV hw
  have eT := RAM.Block.Eval.op_add w Scalar.remaining Scalar.remaining Scalar.one hw ht
  have ePost : RAM.Block.Eval Safe
      (.straight [.sub Scalar.remaining Scalar.cutoff Scalar.cost,
        .add Scalar.remaining Scalar.remaining Scalar.one]) v 2 t :=
    eW.seq (eT.seq (RAM.Block.Eval.skip ht))
  have htime : 3+(4*c+1+2) = 4*c+6 := by omega
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [shiftSetup, htime] using ePre.seq (ev.seq ePost)
  · exact (vIndex _ (by decide)).trans uTarget
  · change v.index Address.source = _
    simpa [uSource] using hVP
  · simp [t, hTData]
  · intro r h1 h2
    have hv := vIndex r h1
    simpa [t, w, u, b, a, h1, h2] using hv
  · intro r h1 h2
    have hv := vData r h1
    simpa [t, w, u, b, a, h1, h2] using hv

private def ShiftFrame (base cutoff : ℕ) (s t : RAM.Memory ℚ) : Prop :=
  (∀ a, a ≠ Address.target → a ≠ Address.source → t.index a = s.index a) ∧
    ∀ a, a ≠ Scalar.oldCell → a ≠ Scalar.shiftedCell → a ≠ Scalar.remaining →
      a < base ∨ base+cutoff < a → t.data a = s.data a

/-- Descending addresses let an in-place Boolean update read exclusively from the prior table. -/
theorem shiftLoop_correct {n m : ℕ} (E : RationalElection n m) (base c : ℕ)
    (old : ℕ → Bool) (s : RAM.Memory ℚ)
    (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hbase : 16 ≤ base) (hc₀ : 0 < c) (hc : c ≤ 2*E.budget)
    (htarget : s.index Address.target = base+2*E.budget)
    (hsource : s.index Address.source = base+2*E.budget-c)
    (hremain : s.data Scalar.remaining = ((2*E.budget-c+1 : ℕ) : ℚ))
    (hzero : s.data Scalar.zero = 0) (hone : s.data Scalar.one = 1)
    (htable : ∀ j ≤ 2*E.budget, s.data (base+j) = cellData (old j)) :
    ∃ k t, k ≤ (2*E.budget-c+1)*10+1 ∧
      RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) shiftLoop s k t ∧
      (∀ j ≤ 2*E.budget, t.data (base+j) =
        cellData (if c ≤ j then old j || old (j-c) else old j)) ∧
      ShiftFrame base (2*E.budget) s t := by
  let L := 2*E.budget
  let count := L-c+1
  let Safe := MemoryBound (DataInvariant E) (addressLimit E)
  let Inv (i : ℕ) (v : RAM.Memory ℚ) := Safe v ∧
    v.index Address.target = base+L-i ∧ v.index Address.source = base+L-c-i ∧
    v.data Scalar.remaining = ((count-i : ℕ) : ℚ) ∧
    (∀ j ≤ L, v.data (base+j) = cellData (if L-i < j then old j || old (j-c) else old j)) ∧
    ShiftFrame base L s v
  have hInit : Inv 0 s := by
    refine ⟨hs, ?_, ?_, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · simpa [L] using htarget
    · simpa [L] using hsource
    · simpa [count, L] using hremain
    · intro j hj
      simpa only [Nat.sub_zero, if_neg (Nat.not_lt_of_ge hj)] using htable j hj
  have hcount : count ≤ L := by dsimp [count]; omega
  have hZeroAt {v : RAM.Memory ℚ} (hf : ShiftFrame base L s v) : v.data Scalar.zero = 0 :=
    (hf.2 Scalar.zero (by decide) (by decide) (by decide) (Or.inl (by unfold Scalar.zero; omega))).trans hzero
  have hOneAt {v : RAM.Memory ℚ} (hf : ShiftFrame base L s v) : v.data Scalar.one = 1 :=
    (hf.2 Scalar.one (by decide) (by decide) (by decide) (Or.inl (by unfold Scalar.one; omega))).trans hone
  have hStep : ∀ i < count, ∀ v, Inv i v →
      (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test v = true ∧
        ∃ t k, k ≤ 8 ∧ RAM.Block.Eval Safe (.seq shiftCell shiftAdvance) v k t ∧ Inv (i+1) t := by
    intro i hi v hv
    obtain ⟨hSafe,hT,hS,hR,hTable,hFrame⟩ := hv
    have hpos : 0 < count-i := by omega
    have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test v = true := by
      simp [RAM.Cond.test, hZeroAt hFrame, hR, hpos]
    let j := L-i
    have hj : j ≤ L := by dsimp [j]; omega
    have hci : c ≤ j := by dsimp [j, count] at *; omega
    have hT' : v.index Address.target = base+j := by rw [hT]; dsimp [j]; omega
    have hS' : v.index Address.source = base+(j-c) := by rw [hS]; dsimp [j]; omega
    have hOld : v.data (v.index Address.target) = cellData (old j) := by
      rw [hT', hTable j hj]
      dsimp [j]
      simp
    have hMoved : v.data (v.index Address.source) = cellData (old (j-c)) := by
      rw [hS', hTable (j-c) (by omega)]
      have hnot : ¬ L-i < j-c := by dsimp [j]; omega
      simp [hnot]
    obtain ⟨cellSteps,w,eCell,hCellSteps,hV,hF,hIdx⟩ := shiftCell_correct (DataInvariant E)
      (addressLimit E) v hSafe (old j) (old (j-c))
      (by rw [hS']; unfold Scalar.oldCell; omega)
      (by rw [hT']; unfold Scalar.oldCell; omega)
      (by rw [hT']; unfold Scalar.shiftedCell; omega) hOld hMoved
    have hw : Safe w := eCell.safe_end
    let x := w.putIndex Address.target (w.index Address.target - 1)
    let y := x.putIndex Address.source (x.index Address.source - 1)
    let t := y.putData Scalar.remaining (y.data Scalar.remaining - y.data Scalar.one)
    have hx : Safe x := hw.setAddress ((Nat.sub_le ..).trans (hw.2 _))
    have hy : Safe y := hx.setAddress ((Nat.sub_le ..).trans (hx.2 _))
    have hR' : w.data Scalar.remaining = ((count-i : ℕ) : ℚ) :=
      (hF _ (by rw [hT']; unfold Scalar.remaining; omega) (by decide) (by decide)).trans hR
    have hOne' : w.data Scalar.one = 1 :=
      (hF _ (by rw [hT']; unfold Scalar.one; omega) (by decide) (by decide)).trans (hOneAt hFrame)
    have hNewR : y.data Scalar.remaining-y.data Scalar.one = ((count-(i+1) : ℕ) : ℚ) := by
      change w.data Scalar.remaining-w.data Scalar.one = _
      rw [hR', hOne', show count-i = count-(i+1)+1 by omega, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
    have ht : Safe t := hy.store (hNewR.symm ▸ dataInvariant_nat E (count-(i+1)) (by
      unfold workMaximum
      dsimp [count, L]
      omega))
    have eX := RAM.Block.Eval.op_decr w Address.target Address.target hw hx
    have eY := RAM.Block.Eval.op_decr x Address.source Address.source hx hy
    have eT := RAM.Block.Eval.op_sub y Scalar.remaining Scalar.remaining Scalar.one hy ht
    have eAdvance : RAM.Block.Eval Safe shiftAdvance w 3 t :=
      eX.seq (eY.seq (eT.seq (RAM.Block.Eval.skip ht)))
    have hRestoreData (a : ℕ) (ha : a ≠ Scalar.remaining) : t.data a = w.data a := by
      simp [t, y, x, ha]
    have hRestoreIndex (a : ℕ) (ha : a ≠ Address.target) (hb : a ≠ Address.source) :
        t.index a = v.index a := by simpa [t, y, x, ha, hb] using congrFun hIdx a
    refine ⟨hTest,t,cellSteps+3,by omega,eCell.seq eAdvance,ht,?_,?_,?_,?_,?_,?_⟩
    · have ht' : t.index Address.target = w.index Address.target-1 := by
        simp [t, y, x, Address.target, Address.source]
      rw [ht', hIdx, hT]
      omega
    · have ht' : t.index Address.source = w.index Address.source-1 := by
        simp [t, y, x, Address.target, Address.source]
      rw [ht', hIdx, hS]
      omega
    · simp [t, hNewR]
    · intro a ha
      rw [hRestoreData (base+a) (by unfold Scalar.remaining; omega)]
      by_cases he : a = j
      · subst a
        have hlt : L-(i+1) < j := by dsimp [j]; omega
        rw [← hT', hV, if_pos hlt]
      · have hpreserved : w.data (base+a) = v.data (base+a) :=
          hF _ (by rw [hT']; omega) (by unfold Scalar.oldCell; omega) (by unfold Scalar.shiftedCell; omega)
        rw [hpreserved, hTable a ha]
        have hiff : (L-i < a) ↔ (L-(i+1) < a) := by dsimp [j] at he; omega
        simp only [hiff]
    · intro a ha hb
      exact (hRestoreIndex a ha hb).trans (hFrame.1 a ha hb)
    · intro a ha hb hr ho
      have hne : a ≠ v.index Address.target := by rw [hT']; omega
      exact (hRestoreData a hr).trans ((hF a hne ha hb).trans (hFrame.2 a ha hb hr ho))
  have hStop : ∀ t, Inv count t → (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test t = false ∧ Safe t := by
    intro t ht
    exact ⟨by simp [RAM.Cond.test, hZeroAt ht.2.2.2.2.2, ht.2.2.2.1], ht.1⟩
  obtain ⟨t,k,hk,et,_,_,_,_,hTable,hFrame⟩ := RAM.Block.Eval.loop_invariant (safe := Safe)
    Inv s count 8 hInit hStep hStop
  refine ⟨k,t,hk,et,?_,hFrame⟩
  intro j hj
  rw [hTable j hj]
  have hiff : L-count < j ↔ c ≤ j := by dsimp [count]; omega
  simp only [hiff]

private def ShiftTableFrame (base cutoff : ℕ) (s t : RAM.Memory ℚ) : Prop :=
  (∀ a, a ≠ Address.target → a ≠ Address.source → t.index a = s.index a) ∧
    ∀ a, a ≠ Scalar.oldCell → a ≠ Scalar.shiftedCell → a ≠ Scalar.remaining → a ≠ Scalar.offset →
      a < base ∨ base+cutoff < a → t.data a = s.data a

/-- A candidate pass either shifts the table or leaves it fixed when the cost is beyond the cutoff. -/
theorem tableCostBody_correct {n m : ℕ} (E : RationalElection n m) (base c : ℕ)
    (old : ℕ → Bool) (s : RAM.Memory ℚ)
    (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hbase : 16 ≤ base) (hc : 0 < c)
    (hEnd : s.index Address.tableEnd = base+2*E.budget)
    (hCost : s.data Scalar.cost = (c : ℚ)) (hCut : s.data Scalar.cutoff = ((2*E.budget : ℕ) : ℚ))
    (hZero : s.data Scalar.zero = 0) (hOne : s.data Scalar.one = 1)
    (hTable : ∀ j ≤ 2*E.budget, s.data (base+j) = cellData (old j)) :
    ∃ k t, k ≤ 20*E.budget+18 ∧
      RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) tableCostBody s k t ∧
      (∀ j ≤ 2*E.budget, t.data (base+j) =
        cellData (if c ≤ j then old j || old (j-c) else old j)) ∧
      ShiftTableFrame base (2*E.budget) s t := by
  by_cases h : c ≤ 2*E.budget
  · obtain ⟨u, eU, hTarget, hSource, hRemaining, hFrame⟩ := shiftSetup_correct E c s hs h hCost hCut hZero hOne
    have hUZero := (hFrame.2 Scalar.zero (by decide) (by decide)).trans hZero
    have hUOne := (hFrame.2 Scalar.one (by decide) (by decide)).trans hOne
    have hUTable (j : ℕ) (hj : j ≤ 2*E.budget) : u.data (base+j) = cellData (old j) :=
      (hFrame.2 _ (by unfold Scalar.offset; omega) (by unfold Scalar.remaining; omega)).trans (hTable _ hj)
    obtain ⟨k,t,hk,eT,hTTable,hTFrame⟩ := shiftLoop_correct E base c old u eU.safe_end hbase hc h
      (hTarget.trans hEnd) (hSource.trans (congrArg (·-c) hEnd)) hRemaining hUZero hUOne hUTable
    have htest : (RAM.Cond.scalarLT Scalar.cutoff Scalar.cost).test s = false := by
      have hc' : ¬ ((2*E.budget : ℕ) : ℚ) < (c : ℚ) := by exact_mod_cast Nat.not_lt_of_ge h
      rw [RAM.Cond.test, hCost, hCut]
      exact decide_eq_false hc'
    have e := RAM.Block.Eval.branchFalse (a := RAM.Block.skip) htest (eU.seq eT)
    refine ⟨1+(4*c+6+k), t, by omega, e, hTTable, ?_, ?_⟩
    · intro r ht hs
      exact (hTFrame.1 r ht hs).trans (hFrame.1 r hs ht)
    · intro r hOld hMoved hRemaining hOffset hr
      exact (hTFrame.2 r hOld hMoved hRemaining hr).trans (hFrame.2 r hOffset hRemaining)
  · have htest : (RAM.Cond.scalarLT Scalar.cutoff Scalar.cost).test s = true := by
      have hc' : ((2*E.budget : ℕ) : ℚ) < (c : ℚ) := by exact_mod_cast Nat.lt_of_not_ge h
      rw [RAM.Cond.test, hCost, hCut]
      exact decide_eq_true hc'
    have e := RAM.Block.Eval.branchTrue (b := shiftTable) htest (RAM.Block.Eval.skip hs)
    refine ⟨2,s,by omega,e,?_,fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
    intro j hj
    simpa only [if_neg (show ¬ c ≤ j from fun hc => h (hc.trans hj))] using hTable j hj

private noncomputable def prefixReachable {n m : ℕ} (E : RationalElection n m) (i j : ℕ) : Bool := by
  classical
  exact decide (SubsetSum.Reachable (E.costList.take i).reverse j)

private theorem prefixReachable_step {n m : ℕ} (E : RationalElection n m) (c : Fin m) (j : ℕ) :
    prefixReachable E (c.val+1) j = (if E.cost c ≤ j then
      prefixReachable E c.val j || prefixReachable E c.val (j-E.cost c) else prefixReachable E c.val j) := by
  classical
  have h : c.val < E.costList.length := by rw [costList_length]; exact c.isLt
  have he : E.costList[c.val]'h = E.cost c := by
    simp only [RationalElection.costList, List.getElem_map, List.getElem_finRange]
    exact congrArg E.cost (Fin.ext rfl)
  have hprefix : (E.costList.take (c.val+1)).reverse = E.cost c :: (E.costList.take c.val).reverse := by
    rw [List.take_succ_eq_append_getElem h, List.reverse_append, List.reverse_singleton, he]
    rfl
  unfold prefixReachable
  simp only [hprefix, SubsetSum.reachable_cons_iff]
  by_cases hcost : E.cost c ≤ j
  · by_cases hp : SubsetSum.Reachable (E.costList.take c.val).reverse j <;>
      by_cases hq : SubsetSum.Reachable (E.costList.take c.val).reverse (j-E.cost c) <;>
        simp [hcost, hp, hq]
  · simp [hcost]

private theorem reachable_reverse (costs : List ℕ) (j : ℕ) :
    SubsetSum.Reachable costs.reverse j ↔ SubsetSum.Reachable costs j := by
  constructor <;> rintro ⟨xs,hx,hs⟩
  · exact ⟨xs.reverse, by simpa using List.reverse_sublist.mpr hx, by simpa using hs⟩
  · exact ⟨xs.reverse, List.reverse_sublist.mpr hx, by simpa using hs⟩

private theorem prefixReachable_full {n m : ℕ} (E : RationalElection n m) (j : ℕ) :
    prefixReachable E m j = true ↔ SubsetSum.Reachable E.costList j := by
  unfold prefixReachable
  simp [List.take_of_length_le (costList_length E).le, reachable_reverse]

private structure TablePassState {n m : ℕ} (E : RationalElection n m) (output : ℕ)
    (seed : RAM.Memory ℚ) (i : ℕ) (s : RAM.Memory ℚ) : Prop where
  input : CandidateInput E output s
  start : s.index Address.tableStart = output+17
  endIndex : s.index Address.tableEnd = output+17+2*E.budget
  cutoff : s.data Scalar.cutoff = ((2*E.budget : ℕ) : ℚ)
  low : ∀ a < 6, s.data a = seed.data a
  high : ∀ a, 16 ≤ a → a < output+17 ∨ output+17+2*E.budget < a → s.data a = seed.data a
  address : ∀ a, a < 2 ∨ 32 ≤ a → s.index a = seed.index a
  table : ∀ j ≤ 2*E.budget, s.data (output+17+j) = cellData (prefixReachable E i j)

/-- Execute one descending table update for each candidate while keeping the input encoding. -/
theorem subsetPass_correct {n m : ℕ} (E : RationalElection n m) (output : ℕ)
    (s : RAM.Memory ℚ) (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hdim : s.index Address.candidates = m) (hout : s.index Address.output = output)
    (hlim : s.index Address.scratchLimit = 16) (hbase : 16 ≤ output) (hOutput : m ≤ output)
    (hroom : output+2+m ≤ addressLimit E) (hZero : s.data Scalar.zero = 0) (hOne : s.data Scalar.one = 1)
    (hInit : TablePassState E output s 0 s) :
    ∃ k t, k ≤ m*(20*E.budget+26)+5 ∧
      RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) (forCandidates tableCostBody) s k t ∧
      CandidateCursor m output m t ∧ TablePassState E output s m t := by
  let P := DataInvariant E
  let cap := addressLimit E
  let Inv := TablePassState E output s
  have hIFrame (i : ℕ) {u v : RAM.Memory ℚ} (hframe : CursorFrame u v) (hI : Inv i u) : Inv i v := by
    obtain ⟨hd, hi⟩ := hframe
    refine ⟨⟨by rw [hd]; exact hI.input.1, by rw [hd]; exact hI.input.2⟩,
      (hi _ (by decide) (by decide) (by decide)).trans hI.start,
      (hi _ (by decide) (by decide) (by decide)).trans hI.endIndex,
      by rw [hd]; exact hI.cutoff, by rw [hd]; exact hI.low, by rw [hd]; exact hI.high,
      fun a ha => ?_, by rw [hd]; exact hI.table⟩
    exact (hi a (by unfold Address.outer; omega) (by unfold Address.cost; omega)
      (by unfold Address.savedCost; omega)).trans (hI.address a ha)
  have hStep : ∀ i < m, ∀ w, MemoryBound P cap w → CandidateCursor m output i w → Inv i w →
      ∃ k t, k ≤ 20*E.budget+21 ∧ RAM.Block.Eval (MemoryBound P cap) (.seq readOriginalCost tableCostBody) w k t ∧
        CandidateCursor m output i t ∧ Inv (i+1) t := by
    intro i hi w hw hcur hI
    let c : Fin m := ⟨i,hi⟩
    let v := w.putData Scalar.cost (E.cost c : ℚ)
    obtain ⟨j,hj,eRead,hVCur,hVInput⟩ := readCandidateCost_correct E P cap output c w hw hbase hI.input hcur
    have hVData (a : ℕ) (ha : a ≠ Scalar.cost) : v.data a = w.data a := by simp [v,ha]
    have hVTable (r : ℕ) (hr : r ≤ 2*E.budget) :
        v.data (output+17+r) = cellData (prefixReachable E i r) :=
      (hVData _ (by unfold Scalar.cost; omega)).trans (hI.table r hr)
    have hVZero : v.data Scalar.zero = 0 := (hVData _ (by decide)).trans ((hI.low _ (by decide)).trans hZero)
    have hVOne : v.data Scalar.one = 1 := (hVData _ (by decide)).trans ((hI.low _ (by decide)).trans hOne)
    have hVCut : v.data Scalar.cutoff = ((2*E.budget : ℕ) : ℚ) := (hVData _ (by decide)).trans hI.cutoff
    have hVCost : v.data Scalar.cost = (E.cost c : ℚ) := by simp [v]
    obtain ⟨k,t,hk,et,hTTable,hTFrame⟩ := tableCostBody_correct E (output+17) (E.cost c) (prefixReachable E i)
      v eRead.safe_end (by omega) (E.cost_pos c) hI.endIndex hVCost hVCut hVZero hVOne hVTable
    have hArrayHigh (a : ℕ) (ha : 16 ≤ a) (hf : a < output+17 ∨ output+17+2*E.budget < a) :
        t.data a = v.data a := hTFrame.2 a (by unfold Scalar.oldCell; omega)
      (by unfold Scalar.shiftedCell; omega) (by unfold Scalar.remaining; omega)
      (by unfold Scalar.offset; omega) hf
    have hTInput : CandidateInput E output t :=
      ⟨fun a ha => (hArrayHigh _ (by omega) (Or.inl (by omega))).trans (hVInput.1 a ha),
        fun a ha ham => (hArrayHigh _ ha (Or.inl (by omega))).trans (hVInput.2 a ha ham)⟩
    have hTIndex : CandidateCursor m output i t := by
      obtain ⟨ha,hb,hc,hd,he,hf⟩ := hVCur
      refine ⟨(hTFrame.1 _ (by decide) (by decide)).trans ha,
        (hTFrame.1 _ (by decide) (by decide)).trans hb,(hTFrame.1 _ (by decide) (by decide)).trans hc,
        (hTFrame.1 _ (by decide) (by decide)).trans hd,(hTFrame.1 _ (by decide) (by decide)).trans he,
        (hTFrame.1 _ (by decide) (by decide)).trans hf⟩
    refine ⟨j+k,t,by omega,eRead.seq et,hTIndex,hTInput,
      (hTFrame.1 _ (by decide) (by decide)).trans hI.start,
      (hTFrame.1 _ (by decide) (by decide)).trans hI.endIndex,?_,?_,?_,?_,?_⟩
    · exact (hTFrame.2 _ (by decide) (by decide) (by decide) (by decide)
        (Or.inl (by unfold Scalar.cutoff; omega))).trans hVCut
    · intro a ha
      refine (hTFrame.2 a (by unfold Scalar.oldCell; omega) (by unfold Scalar.shiftedCell; omega)
        (by unfold Scalar.remaining; omega) (by unfold Scalar.offset; omega) (Or.inl (by omega))).trans ?_
      exact (hVData a (by unfold Scalar.cost; omega)).trans (hI.low a ha)
    · intro a ha hf
      exact (hArrayHigh a ha hf).trans ((hVData a (by unfold Scalar.cost; omega)).trans (hI.high a ha hf))
    · intro a ha
      exact (hTFrame.1 a (by unfold Address.target; omega) (by unfold Address.source; omega)).trans
        (hI.address a ha)
    · intro r hr
      rw [prefixReachable_step E c r]
      exact hTTable r hr
  obtain ⟨k,t,hk,et,hcur,hI⟩ := forCandidates_correct P cap m output (20*E.budget+21)
    s tableCostBody Inv hs hdim hout hlim hroom hInit hIFrame hStep
  have hcount : 20*E.budget+21+5 = 20*E.budget+26 := by omega
  exact ⟨k,t,by simpa only [hcount] using hk,et,hcur,hI⟩

private theorem prefixReachable_zero {n m : ℕ} (E : RationalElection n m) (j : ℕ) :
    cellData (prefixReachable E 0 j) = (if j=0 then 1 else 0) := by
  classical
  have h : SubsetSum.Reachable [] j ↔ j = 0 := by
    simp [SubsetSum.Reachable, eq_comm]
  unfold prefixReachable cellData
  simp only [List.take_zero, List.reverse_nil, decide_eq_true_eq, h]

/-- Initialize the table and process the full input list, preserving the budget and saved words. -/
theorem prepareSubset_correct {n m : ℕ} (E : RationalElection n m) (seed s : RAM.Memory ℚ)
    (hnotUnit : ¬ E.unitCosts) (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hcur : CandidateCursor m (resultAddress n m) m s)
    (hI : ScanState E (resultAddress n m) seed m s) :
    ∃ k t, k ≤ m*(20*E.budget+26)+10*E.budget+11 ∧
      RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) prepareSubset s k t ∧
      CandidateCursor m (resultAddress n m) m t ∧ TablePassState E (resultAddress n m) s m t := by
  let output := resultAddress n m
  let tableBase := output+17
  have hOutput : 33+m ≤ output := by unfold output resultAddress; omega
  have hArrayRoom : tableBase+2*E.budget+1 ≤ addressLimit E := by
    classical
    simp only [addressLimit, if_neg hnotUnit]
    dsimp [output, tableBase]
    omega
  have hCursorRoom : output+2+m ≤ addressLimit E := by unfold output addressLimit; omega
  obtain ⟨u,eInit,hUStart,hUEnd,hUCut,hUTable,hUFrame⟩ := initializeTable_correct E tableBase s hs hI.saved
    (by unfold tableBase; omega) (by omega) hI.budget hI.zero hI.one
  have hUInput : CandidateInput E output u := by
    refine ⟨fun a ha => ?_,fun a ha ham => ?_⟩
    · have hu : u.data (output+1+a) = s.data (output+1+a) := hUFrame.2 _
        (by unfold Scalar.cutoff; omega) (by unfold Scalar.remaining; omega)
        (Or.inl (by unfold tableBase; omega))
      exact hu.trans (hI.input.1 a ha)
    · have hu : u.data a = s.data a := hUFrame.2 _
        (by unfold Scalar.cutoff; omega) (by unfold Scalar.remaining; omega)
        (Or.inl (by unfold tableBase; omega))
      exact hu.trans (hI.input.2 a ha ham)
  have hUState : TablePassState E output u 0 u := by
    refine ⟨hUInput,hUStart,hUEnd,hUCut,fun _ _ => rfl,fun _ _ _ => rfl, fun _ _ => rfl,?_⟩
    intro j hj
    rw [prefixReachable_zero]
    exact hUTable j hj
  have hUDim : u.index Address.candidates = m := (hUFrame.1 _ (by decide) (by decide)).trans hcur.1
  have hUOutput : u.index Address.output = output := (hUFrame.1 _ (by decide) (by decide)).trans hcur.2.1
  have hULim : u.index Address.scratchLimit = 16 := (hUFrame.1 _ (by decide) (by decide)).trans hcur.2.2.1
  have hULow (a : ℕ) (ha : a < 6) : u.data a = s.data a := hUFrame.2 _
    (by unfold Scalar.cutoff; omega) (by unfold Scalar.remaining; omega)
    (Or.inl (by unfold tableBase; omega))
  obtain ⟨k,t,hk,eT,hTCur,hTPass⟩ := subsetPass_correct E output u eInit.safe_end hUDim hUOutput hULim
    (by omega) (by omega) hCursorRoom ((hULow _ (by decide)).trans hI.zero)
    ((hULow _ (by decide)).trans hI.one) hUState
  refine ⟨10*E.budget+6+k,t,by omega,eInit.seq eT,hTCur,hTPass.input,hTPass.start,hTPass.endIndex,
    hTPass.cutoff,?_,?_,?_,hTPass.table⟩
  · exact fun a ha => (hTPass.low a ha).trans (hULow a ha)
  · intro a ha hf
    exact (hTPass.high a ha hf).trans (hUFrame.2 a (by unfold Scalar.cutoff; omega)
      (by unfold Scalar.remaining; omega) hf)
  · intro a ha
    exact (hTPass.address a ha).trans (hUFrame.1 a (by unfold Address.tableStart; omega)
      (by unfold Address.tableEnd; omega))

private def ScanSetupFrame (s t : RAM.Memory ℚ) : Prop :=
  (∀ a, a ≠ Address.target → t.index a = s.index a) ∧
    ∀ a, a ≠ Scalar.selectedCost → a ≠ Scalar.offset → a ≠ Scalar.remaining → t.data a = s.data a

/-- Start the upward scan at the first budget-infeasible sum. -/
theorem scanSetup_correct {n m : ℕ} (E : RationalElection n m) (base : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hStart : s.index Address.tableStart = base) (hroom : base+E.budget+1 ≤ addressLimit E)
    (hBudget : s.data Scalar.budget = (E.budget : ℚ)) (hZero : s.data Scalar.zero = 0)
    (hOne : s.data Scalar.one = 1) :
    ∃ t : RAM.Memory ℚ, RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E))
        scanSetup s (4*E.budget+9) t ∧
      t.index Address.target = base+E.budget+1 ∧
      t.data Scalar.selectedCost = ((E.budget+1 : ℕ) : ℚ) ∧
      t.data Scalar.remaining = (E.budget : ℚ) ∧ ScanSetupFrame s t := by
  let Safe := MemoryBound (DataInvariant E) (addressLimit E)
  let a := s.putIndex Address.target (s.index Address.tableStart)
  let b := a.putData Scalar.selectedCost (a.data Scalar.budget + a.data Scalar.one)
  let u := b.putData Scalar.offset (b.data Scalar.selectedCost)
  have ha : Safe a := hs.setAddress (hs.2 _)
  have hamount : a.data Scalar.budget+a.data Scalar.one = ((E.budget+1 : ℕ) : ℚ) := by
    simp [a, hBudget, hOne]
  have hmax : E.budget+1 ≤ workMaximum E := by unfold workMaximum; omega
  have hb : Safe b := ha.store (hamount.symm ▸ dataInvariant_nat E (E.budget+1) hmax)
  have hu : Safe u := hb.store (hb.1 _)
  have eA := RAM.Block.Eval.op_addrCopy s Address.target Address.tableStart hs ha
  have eB := RAM.Block.Eval.op_add a Scalar.selectedCost Scalar.budget Scalar.one ha hb
  have eU := RAM.Block.Eval.op_copy b Scalar.offset Scalar.selectedCost hb hu
  have ePrefix : RAM.Block.Eval Safe (.straight [.addrCopy Address.target Address.tableStart,
      .add Scalar.selectedCost Scalar.budget Scalar.one, .copy Scalar.offset Scalar.selectedCost]) s 3 u :=
    eA.seq (eB.seq (eU.seq (RAM.Block.Eval.skip hu)))
  have huOffset : u.data Scalar.offset = ((E.budget+1 : ℕ) : ℚ) := by simp [u, b, hamount]
  have huTarget : u.index Address.target = base := by simp [u, b, a, hStart]
  have huZero : u.data Scalar.zero = 0 := by
    simpa [u, b, a, Scalar.zero, Scalar.offset, Scalar.selectedCost] using hZero
  have huOne : u.data Scalar.one = 1 := by
    simpa [u, b, a, Scalar.one, Scalar.offset, Scalar.selectedCost] using hOne
  obtain ⟨v,ev,hvPtr,_,hvIndex,hvData⟩ := advancePointer_correct E true Address.target (E.budget+1) u hu
    (fun _ => by rw [huTarget]; omega) hmax huOffset huZero huOne
  have hv : Safe v := ev.safe_end
  let t := v.putData Scalar.remaining (v.data Scalar.budget)
  have ht : Safe t := hv.store (hv.1 _)
  have eT := RAM.Block.Eval.op_copy v Scalar.remaining Scalar.budget hv ht
  have hTime : 3+(4*(E.budget+1)+1+1) = 4*E.budget+9 := by omega
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [scanSetup, hTime] using ePrefix.seq (ev.seq eT)
  · simpa [t, huTarget, Nat.add_assoc] using hvPtr
  · rw [show t.data Scalar.selectedCost = v.data Scalar.selectedCost by
      simp [t, Scalar.selectedCost, Scalar.remaining], hvData _ (by decide)]
    simpa [u, b, Scalar.selectedCost, Scalar.offset] using hamount
  · simp only [t, RAM.Memory.putData_same]
    rw [hvData _ (by decide)]
    simpa [u, b, a, Scalar.budget, Scalar.offset, Scalar.selectedCost] using hBudget
  · intro r hr
    simpa [t, u, b, a, hr] using hvIndex r hr
  · intro r h1 h2 h3
    simpa [t, u, b, a, h1, h2, h3] using hvData r h2

/-- Read a reachable-sum flag and update the least infeasible cost only if the flag is set. -/
theorem scanCell_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ) (reachable : Bool)
    (hs : MemoryBound P cap s) (hzero : s.data Scalar.zero = 0)
    (hbest : 0 ≤ s.data Scalar.best) (hcell : s.data (s.index Address.target) = cellData reachable) :
    ∃ k t, k ≤ 8 ∧ RAM.Block.Eval (MemoryBound P cap) scanCell s k t ∧
      t.data Scalar.best = (if reachable then if s.data Scalar.best = 0 then s.data Scalar.selectedCost
        else min (s.data Scalar.selectedCost) (s.data Scalar.best) else s.data Scalar.best) ∧
      t.index = s.index ∧
      (∀ a, a ≠ Scalar.oldCell → a ≠ Scalar.best → t.data a = s.data a) := by
  let u := s.putData Scalar.oldCell (s.data (s.index Address.target))
  have hu : MemoryBound P cap u := hs.store (hs.1 _)
  have eU := RAM.Block.Eval.op_load s Scalar.oldCell Address.target hs hu
  have hframe₀ (a : ℕ) (ha : a ≠ Scalar.oldCell) : u.data a = s.data a := by simp [u, ha]
  have huCell : u.data Scalar.oldCell = cellData reachable := by simpa only [u, RAM.Memory.putData_same] using hcell
  have huZero : u.data Scalar.zero = 0 := (hframe₀ _ (by decide)).trans hzero
  have huBest : u.data Scalar.best = s.data Scalar.best := hframe₀ _ (by decide)
  have huSelected : u.data Scalar.selectedCost = s.data Scalar.selectedCost := hframe₀ _ (by decide)
  cases reachable with
  | false =>
      have htest : (RAM.Cond.scalarLT Scalar.zero Scalar.oldCell).test u = false := by
        simp [RAM.Cond.test, huZero, huCell, cellData]
      have he := RAM.Block.Eval.branchFalse (a := recordMinimum Scalar.selectedCost) htest
        (RAM.Block.Eval.skip hu)
      exact ⟨2,u,by decide,eU.seq he,huBest,rfl,fun a ha _ => hframe₀ a ha⟩
  | true =>
      have htest : (RAM.Cond.scalarLT Scalar.zero Scalar.oldCell).test u = true := by
        simp [RAM.Cond.test, huZero, huCell, cellData]
      obtain ⟨k,t,et,hk,htBest,htFrame,htIndex⟩ := recordMinimum_with_safety u Scalar.selectedCost
        hu (hu.store (hu.1 _)) huZero (huBest.symm ▸ hbest)
      have he := RAM.Block.Eval.branchTrue (b := RAM.Block.skip) htest et
      refine ⟨1+(1+k+1),t,by omega,eU.seq he,?_,htIndex,?_⟩
      · simpa only [ite_true, huBest, huSelected] using htBest
      · intro a ha hb
        exact (htFrame a hb).trans (hframe₀ a ha)

/-- Move to the next table cell while updating the scalar sum and remaining count. -/
theorem scanAdvance_correct (P : ℚ → Prop) (cap : ℕ) (s : RAM.Memory ℚ)
    (hs : MemoryBound P cap s) (hroom : s.index Address.target+1 ≤ cap)
    (hadd : P (s.data Scalar.selectedCost+s.data Scalar.one))
    (hsub : P (s.data Scalar.remaining-s.data Scalar.one)) :
    ∃ t, RAM.Block.Eval (MemoryBound P cap) scanAdvance s 3 t ∧
      t.index Address.target = s.index Address.target+1 ∧
      t.data Scalar.selectedCost = s.data Scalar.selectedCost+s.data Scalar.one ∧
      t.data Scalar.remaining = s.data Scalar.remaining-s.data Scalar.one ∧
      (∀ a, a ≠ Address.target → t.index a = s.index a) ∧
      (∀ a, a ≠ Scalar.selectedCost → a ≠ Scalar.remaining → t.data a = s.data a) := by
  let u := s.putIndex Address.target (s.index Address.target+1)
  let v := u.putData Scalar.selectedCost (u.data Scalar.selectedCost+u.data Scalar.one)
  let t := v.putData Scalar.remaining (v.data Scalar.remaining-v.data Scalar.one)
  have hu : MemoryBound P cap u := hs.setAddress hroom
  have hv : MemoryBound P cap v := hu.store hadd
  have hSub : v.data Scalar.remaining-v.data Scalar.one = s.data Scalar.remaining-s.data Scalar.one := by
    simp [v, u, Scalar.remaining, Scalar.selectedCost, Scalar.one]
  have ht : MemoryBound P cap t := hv.store (hSub.symm ▸ hsub)
  have eu := RAM.Block.Eval.op_incr s Address.target Address.target hs hu
  have ev := RAM.Block.Eval.op_add u Scalar.selectedCost Scalar.selectedCost Scalar.one hu hv
  have et := RAM.Block.Eval.op_sub v Scalar.remaining Scalar.remaining Scalar.one hv ht
  refine ⟨t,eu.seq (ev.seq (et.seq (RAM.Block.Eval.skip ht))),?_,?_,?_,?_,?_⟩
  · simp [t,v,u]
  · simp [t,v,u,Scalar.selectedCost,Scalar.remaining]
  · simp [t,hSub]
  · intro a ha
    simp [t,v,u,ha]
  · intro a ha hb
    simp [t,v,u,ha,hb]

private def ScanLoopFrame (s t : RAM.Memory ℚ) : Prop :=
  (∀ a, a ≠ Address.target → t.index a = s.index a) ∧
    ∀ a, a ≠ Scalar.oldCell → a ≠ Scalar.best → a ≠ Scalar.selectedCost → a ≠ Scalar.remaining →
      t.data a = s.data a

/-- Scan the interval from `budget+1` to `2*budget`, retaining the least reachable sum. -/
theorem scanLoop_correct {n m : ℕ} (E : RationalElection n m) (base best : ℕ)
    (old : ℕ → Bool) (s : RAM.Memory ℚ)
    (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hbase : 16 ≤ base) (hroom : base+2*E.budget+1 ≤ addressLimit E)
    (htarget : s.index Address.target = base+E.budget+1)
    (hselected : s.data Scalar.selectedCost = ((E.budget+1 : ℕ) : ℚ))
    (hremaining : s.data Scalar.remaining = (E.budget : ℚ))
    (hzero : s.data Scalar.zero = 0) (hone : s.data Scalar.one = 1)
    (hbestData : s.data Scalar.best = (best : ℚ))
    (hbest : MinimumOrZero (fun c => c ∈ E.costList ∧ E.budget < c) best)
    (hTable : ∀ j ≤ 2*E.budget, s.data (base+j) = cellData (old j)) :
    ∃ (k : ℕ) (t : RAM.Memory ℚ) (result : ℕ), k ≤ 13*E.budget+1 ∧
      RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) scanLoop s k t ∧
      t.data Scalar.best = (result : ℚ) ∧
      MinimumOrZero (fun c => (c ∈ E.costList ∧ E.budget < c) ∨
        (E.budget < c ∧ c ≤ 2*E.budget ∧ old c = true)) result ∧ ScanLoopFrame s t := by
  let b := E.budget
  let Safe := MemoryBound (DataInvariant E) (addressLimit E)
  let Covered (i x : ℕ) : Prop := (x ∈ E.costList ∧ b < x) ∨ (b < x ∧ x ≤ b+i ∧ old x = true)
  let Inv (i : ℕ) (v : RAM.Memory ℚ) := Safe v ∧ v.index Address.target = base+(b+i+1) ∧
    v.data Scalar.selectedCost = ((b+i+1 : ℕ) : ℚ) ∧ v.data Scalar.remaining = ((b-i : ℕ) : ℚ) ∧
    ScanLoopFrame s v ∧ ∃ q : ℕ, v.data Scalar.best = (q : ℚ) ∧ MinimumOrZero (Covered i) q
  have hCovered0 : MinimumOrZero (Covered 0) best := hbest.congr (by
    intro j
    dsimp [Covered, b]
    constructor
    · exact Or.inl
    · rintro (h | ⟨hlt, hle, _⟩)
      · exact h
      · omega)
  have hInit : Inv 0 s := ⟨hs, by simpa [b, Nat.add_assoc] using htarget, by simpa [b] using hselected,
    by simpa [b] using hremaining, ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩, best, hbestData, hCovered0⟩
  have hZeroAt {v : RAM.Memory ℚ} (hFrame : ScanLoopFrame s v) : v.data Scalar.zero = 0 :=
    (hFrame.2 _ (by decide) (by decide) (by decide) (by decide)).trans hzero
  have hOneAt {v : RAM.Memory ℚ} (hFrame : ScanLoopFrame s v) : v.data Scalar.one = 1 :=
    (hFrame.2 _ (by decide) (by decide) (by decide) (by decide)).trans hone
  have hBody : ∀ i < b, ∀ v, Inv i v → (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test v = true ∧
      ∃ t k, k ≤ 11 ∧ RAM.Block.Eval Safe (.seq scanCell scanAdvance) v k t ∧ Inv (i+1) t := by
    intro i hi v hv
    obtain ⟨hSafe,hVPtr,hVSelected,hVRemaining,hVFrame,q,hVBest,hVMin⟩ := hv
    let j := b+i+1
    have hj : j ≤ 2*b := by dsimp [j]; omega
    have hCellData : v.data (v.index Address.target) = cellData (old j) := by
      rw [hVPtr, hVFrame.2 _ (by unfold Scalar.oldCell; omega) (by unfold Scalar.best; omega)
        (by unfold Scalar.selectedCost; omega) (by unfold Scalar.remaining; omega)]
      exact hTable j hj
    have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test v = true := by
      have hpos : 0 < b-i := by omega
      simp [RAM.Cond.test, hZeroAt hVFrame, hVRemaining, hpos]
    have hVBest₀ : 0 ≤ v.data Scalar.best := by rw [hVBest]; positivity
    obtain ⟨h,w,hh,eW,hWBest,hWIndex,hWFrame⟩ := scanCell_correct (DataInvariant E) (addressLimit E)
      v (old j) hSafe (hZeroAt hVFrame) hVBest₀ hCellData
    have hWSelected : w.data Scalar.selectedCost = (j : ℚ) :=
      (hWFrame _ (by decide) (by decide)).trans hVSelected
    have hWRemaining : w.data Scalar.remaining = ((b-i : ℕ) : ℚ) :=
      (hWFrame _ (by decide) (by decide)).trans hVRemaining
    have hWOne : w.data Scalar.one = 1 := (hWFrame _ (by decide) (by decide)).trans (hOneAt hVFrame)
    have hAdd : w.data Scalar.selectedCost+w.data Scalar.one = ((j+1 : ℕ) : ℚ) := by
      rw [hWSelected, hWOne]
      exact (Nat.cast_succ j).symm
    have hSub : w.data Scalar.remaining-w.data Scalar.one = ((b-(i+1) : ℕ) : ℚ) := by
      rw [hWRemaining, hWOne, show b-i = b-(i+1)+1 by omega, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
    have hAddP : DataInvariant E (w.data Scalar.selectedCost+w.data Scalar.one) :=
      hAdd.symm ▸ dataInvariant_nat E _ (by unfold workMaximum; dsimp [j,b] at *; omega)
    have hSubP : DataInvariant E (w.data Scalar.remaining-w.data Scalar.one) :=
      hSub.symm ▸ dataInvariant_nat E _ (by unfold workMaximum; dsimp [b]; omega)
    obtain ⟨t,eT,hTPtr,hTSelected,hTRemaining,hTIndex,hTFrame⟩ := scanAdvance_correct
      (DataInvariant E) (addressLimit E) w eW.safe_end (by rw [hWIndex,hVPtr]; omega) hAddP hSubP
    have hTBest := hTFrame Scalar.best (by decide) (by decide)
    refine ⟨hTest,t,h+3,by omega,eW.seq eT,eT.safe_end,?_,?_,hTRemaining.trans hSub,?_,?_⟩
    · rw [hTPtr,hWIndex,hVPtr]
      omega
    · rw [hTSelected,hAdd]
      congr 1
    · refine ⟨fun a ha => (hTIndex a ha).trans ((congrFun hWIndex a).trans (hVFrame.1 a ha)), ?_⟩
      intro a h1 h2 h3 h4
      exact (hTFrame a h3 h4).trans ((hWFrame a h1 h2).trans (hVFrame.2 a h1 h2 h3 h4))
    · cases hFlag : old j with
      | false =>
          refine ⟨q, ?_, hVMin.congr (fun x => ?_)⟩
          · rw [hTBest,hWBest,hFlag,hVBest]
            rfl
          · dsimp [Covered]
            constructor
            · rintro (he | ⟨hl,hu,hf⟩)
              · exact Or.inl he
              · exact Or.inr ⟨hl,by omega,hf⟩
            · rintro (he | ⟨hl,hu,hf⟩)
              · exact Or.inl he
              · have hne : x ≠ j := fun hx => by rw [hx,hFlag] at hf; cases hf
                exact Or.inr ⟨hl,by dsimp [j] at hne; omega,hf⟩
      | true =>
          have hpos (c : ℕ) (hc : Covered i c) : 0 < c :=
            (Nat.zero_le b).trans_lt (hc.elim And.right And.left)
          refine ⟨if q=0 then j else min j q, ?_, (hVMin.insert hpos).congr (fun x => ?_)⟩
          · rw [hTBest,hWBest,hFlag,hVBest,hVSelected]
            by_cases hq : q=0 <;> simp [j, hq, Nat.cast_min]
          · dsimp [Covered]
            constructor
            · rintro ((he | ⟨hl,hu,hf⟩) | rfl)
              · exact Or.inl he
              · exact Or.inr ⟨hl,by omega,hf⟩
              · exact Or.inr ⟨by dsimp [j]; omega,by dsimp [j]; omega,hFlag⟩
            · rintro (he | ⟨hl,hu,hf⟩)
              · exact Or.inl (Or.inl he)
              · by_cases hle : x ≤ b+i
                · exact Or.inl (Or.inr ⟨hl,hle,hf⟩)
                · exact Or.inr (by dsimp [j]; omega)
  have hStop : ∀ t, Inv b t → (RAM.Cond.scalarLT Scalar.zero Scalar.remaining).test t = false ∧ Safe t := by
    intro t h
    exact ⟨by simp [RAM.Cond.test,hZeroAt h.2.2.2.2.1,h.2.2.2.1], h.1⟩
  obtain ⟨t,k,hk,et,_,_,_,_,hFrame,q,hq,hqMin⟩ := RAM.Block.Eval.loop_invariant (safe := Safe)
    Inv s b 11 hInit hBody hStop
  refine ⟨k,t,q,?_,et,hq,?_,hFrame⟩
  · simpa only [b,Nat.mul_comm E.budget 13] using hk
  · exact hqMin.congr (fun x => by simp [Covered,b,two_mul])

private def ComputationFrame {n m : ℕ} (E : RationalElection n m) (s t : RAM.Memory ℚ) : Prop :=
  t.index Address.output = resultAddress n m ∧
  (∀ a, 16 ≤ a → a < resultAddress n m+17 ∨ resultAddress n m+17+2*E.budget < a →
    t.data a = s.data a) ∧
  ∀ a, a < 2 ∨ 32 ≤ a → t.index a = s.index a

/-- The general table path computes the exact least infeasible total cost. -/
theorem generalThreshold_correct {n m : ℕ} (E : RationalElection n m) (seed s : RAM.Memory ℚ)
    (hnotUnit : ¬ E.unitCosts) (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hcur : CandidateCursor m (resultAddress n m) m s)
    (hI : ScanState E (resultAddress n m) seed m s) :
    ∃ k t, k ≤ m*(20*E.budget+26)+27*E.budget+21 ∧
      RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) generalThreshold s k t ∧
      t.data Scalar.best = (((BudgetThreshold.compute E.budget E.costList).ret.getD 0 : ℕ) : ℚ) ∧
      ComputationFrame E s t := by
  let output := resultAddress n m
  let base := output+17
  have hBase : 50 ≤ base := by unfold base output resultAddress; omega
  have hArrayRoom : base+2*E.budget+1 ≤ addressLimit E := by
    classical
    simp only [addressLimit, if_neg hnotUnit]
    dsimp [output, base]
    omega
  obtain ⟨k,u,hk,eU,hUCur,hUPass⟩ := prepareSubset_correct E seed s hnotUnit hs hcur hI
  have hUBudget := (hUPass.low Scalar.budget (by decide)).trans hI.budget
  have hUZero := (hUPass.low Scalar.zero (by decide)).trans hI.zero
  have hUOne := (hUPass.low Scalar.one (by decide)).trans hI.one
  have hUBest := (hUPass.low Scalar.best (by decide)).trans hI.best
  obtain ⟨v,eV,hVPtr,hVSelected,hVRemaining,hVFrame⟩ := scanSetup_correct E base u eU.safe_end hUPass.start
    (by have := E.budget_pos; omega) hUBudget hUZero hUOne
  have hVZero := (hVFrame.2 Scalar.zero (by decide) (by decide) (by decide)).trans hUZero
  have hVOne := (hVFrame.2 Scalar.one (by decide) (by decide) (by decide)).trans hUOne
  have hVBest := (hVFrame.2 Scalar.best (by decide) (by decide) (by decide)).trans hUBest
  have hVTable (j : ℕ) (hj : j ≤ 2*E.budget) : v.data (base+j) = cellData (prefixReachable E m j) :=
    (hVFrame.2 _ (by unfold Scalar.selectedCost; omega) (by unfold Scalar.offset; omega)
      (by unfold Scalar.remaining; omega)).trans (hUPass.table j hj)
  obtain ⟨l,t,r,hl,eT,hTBest,hMin,hTFrame⟩ := scanLoop_correct E base (prefixCost E m).expensive
    (prefixReachable E m) v eV.safe_end (by omega) hArrayRoom hVPtr hVSelected hVRemaining
    hVZero hVOne hVBest (prefixCost_full_expensive E) hVTable
  have hPos (c : ℕ) (hc : c ∈ E.costList) : 0 < c := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    exact E.cost_pos d
  have hExp := threshold_from_two_searches E.budget E.costList hPos r
    (hMin.congr (fun c => by simp [prefixReachable_full]))
  have he : RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) generalThreshold s
      (k+(4*E.budget+9+l)) t := eU.seq (eV.seq eT)
  refine ⟨k+(4*E.budget+9+l),t,by omega,he,?_,?_,?_,?_⟩
  · exact hTBest.trans (congrArg (fun z : ℕ => (z : ℚ)) hExp)
  · exact (hTFrame.1 _ (by decide)).trans ((hVFrame.1 _ (by decide)).trans hUCur.2.1)
  · intro a ha hf
    have hOld : a ≠ Scalar.oldCell := by unfold Scalar.oldCell; omega
    have hBest : a ≠ Scalar.best := by unfold Scalar.best; omega
    have hSelected : a ≠ Scalar.selectedCost := by unfold Scalar.selectedCost; omega
    have hRemaining : a ≠ Scalar.remaining := by unfold Scalar.remaining; omega
    have hOffset : a ≠ Scalar.offset := by unfold Scalar.offset; omega
    exact (hTFrame.2 a hOld hBest hSelected hRemaining).trans
      ((hVFrame.2 a hSelected hOffset hRemaining).trans (hUPass.high a ha hf))
  · intro a ha
    have hTarget : a ≠ Address.target := by unfold Address.target; omega
    exact (hTFrame.1 a hTarget).trans ((hVFrame.1 a hTarget).trans (hUPass.address a ha))

theorem unitThresholdExpected {n m : ℕ} (E : RationalElection n m) (hu : E.unitCosts) :
    (BudgetThreshold.compute E.budget E.costList).ret.getD 0 =
      if E.budget < m then E.budget + 1 else 0 := by
  let cs := E.costList
  have hcs : cs = List.replicate m 1 := by
    change (List.finRange m).map E.cost = _
    have h : E.cost = fun _ : Fin m => 1 := funext hu
    simp [h]
  by_cases h : E.budget < m
  · have hs : (BudgetThreshold.compute E.budget cs).ret = some (E.budget + 1) := by
      apply (BudgetThreshold.compute_eq_some_iff E.budget _ cs).mpr
      refine ⟨by omega, ?_, fun s hs _ => by omega⟩
      let xs := cs.take (E.budget + 1)
      use xs, List.take_sublist _ _
      have hmin : min (E.budget+1) m = E.budget+1 := Nat.min_eq_left (Nat.succ_le_of_lt h)
      simp [xs, hcs, List.take_replicate, hmin]
    simp [h, cs] at hs ⊢
    rw [hs]
    rfl
  · have hs : (BudgetThreshold.compute E.budget cs).ret = none := by
      apply (BudgetThreshold.compute_eq_none_iff _ _).mpr
      simpa [hcs] using le_of_not_gt h
    simp [h, cs] at hs ⊢
    rw [hs]
    rfl

private theorem prefixCost_expensive_of_fits {n m : ℕ} (E : RationalElection n m)
    (hfit : E.costList.sum ≤ E.budget) (i : ℕ) : (prefixCost E i).expensive = 0 := by
  have hfold (l : List ℕ) (hl : ∀ c ∈ l, c ≤ E.budget) (init : CostSummary) :
      (l.foldl (extendCost E.budget) init).expensive = init.expensive := by
    induction l generalizing init with
    | nil => rfl
    | cons c l ih =>
        rw [List.foldl_cons, ih (fun d hd => hl d (List.mem_cons_of_mem c hd))]
        simp [extendCost, not_lt.mpr (hl c List.mem_cons_self)]
  have hlow (a : ℕ) (ha : a ∈ E.costList.take i) : a ≤ E.budget :=
    (value_le_sum_of_mem E.costList ((List.take_sublist i E.costList).subset ha)).trans hfit
  simpa [prefixCost] using hfold (E.costList.take i) hlow ({} : CostSummary)

/-- The full-fit and unit-cost branches compute the exact threshold in at most four operations. -/
theorem compute_cheap_correct {n m : ℕ} (E : RationalElection n m) (base : ℕ)
    (seed s : RAM.Memory ℚ) (hs : MemoryBound (DataInvariant E) (addressLimit E) s)
    (hI : ScanState E base seed m s) (hcheap : E.costList.sum ≤ E.budget ∨ E.unitCosts) :
    ∃ k t, k ≤ 4 ∧ RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) compute s k t ∧
      t.data Scalar.best = (((BudgetThreshold.compute E.budget E.costList).ret.getD 0 : ℕ) : ℚ) ∧
      (∀ a, a ≠ Scalar.best → t.data a = s.data a) ∧ t.index = s.index := by
  have ht : s.data Scalar.total = (E.costList.sum : ℚ) := by rw [hI.total, prefixCost_full_total]
  by_cases hfit : E.costList.sum ≤ E.budget
  · have hle : s.data Scalar.total ≤ s.data Scalar.budget := by
      rw [ht, hI.budget]
      exact_mod_cast hfit
    have he := compute_fit_correct (DataInvariant E) (addressLimit E) s hs hle
    have hret := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).mpr hfit
    refine ⟨1,s,by decide,he,?_,fun _ _ => rfl,rfl⟩
    rw [hI.best, prefixCost_expensive_of_fits E hfit, hret]
    rfl
  · have hu := hcheap.resolve_left hfit
    have hsum : E.costList.sum = m := by
      have hx : E.cost = fun _ : Fin m => 1 := funext hu
      simp [RationalElection.costList, hx]
    have hBudgetM : E.budget < m := by simpa [hsum] using Nat.lt_of_not_ge hfit
    have hLt : s.data Scalar.budget < s.data Scalar.total := by
      rw [ht, hI.budget, hsum]
      exact_mod_cast hBudgetM
    have hFlag : s.data Scalar.nonunit ≤ s.data Scalar.zero := by
      rw [hI.nonunit, prefixCost_unit_flag E hu, hI.zero, cellData]
      rfl
    have hNew : DataInvariant E (s.data Scalar.budget + s.data Scalar.one) := by
      rw [hI.budget, hI.one]
      refine Or.inr ⟨E.budget+1, by unfold workMaximum; omega, ?_⟩
      push_cast
      rfl
    let t := s.putData Scalar.best (s.data Scalar.budget + s.data Scalar.one)
    have he := compute_unit_excess_correct (DataInvariant E) (addressLimit E) s hs hLt hFlag hNew
    refine ⟨4,t,le_rfl,he,?_,fun a ha => by simp [t, ha],rfl⟩
    rw [unitThresholdExpected E hu, if_pos hBudgetM]
    simp [t, hI.budget, hI.one]

/-- The uniform threshold block is correct when all projects fit or all costs are one. -/
theorem thresholdBlock_correct_cheap {n m : ℕ} (E : RationalElection n m)
    (hcheap : E.costList.sum ≤ E.budget ∨ E.unitCosts) :
    ∃ (steps : ℕ) (out : RAM.Memory ℚ),
      RAM.Block.Eval (Safe E 128 1) thresholdBlock E.ramStart.memory steps out ∧
      out.data (resultAddress n m) = (((BudgetThreshold.compute E.budget E.costList).ret.getD 0 : ℕ) : ℚ) ∧
      (∀ a, a < resultAddress n m ∨ scratchEnd E ≤ a → out.data a = E.ramStart.data a) ∧
      (∀ a, a < 2 ∨ 32 ≤ a → out.index a = E.ramStart.index a) ∧
      steps ≤ RAM.polyBound 200 2 (E.inputBits + E.budget) ∧
      steps ≤ RAM.polyBound 200 2 (n + m) := by
  let base := resultAddress n m
  have hbase : 33 ≤ base := by unfold base resultAddress; omega
  have hroom : base+64 ≤ addressLimit E := addressLimit_room E
  obtain ⟨s, eStart, hOutStart, _, hLimit, hScanStart, hStartData, hStartIndex⟩ := prepareInitial_correct E
  have hDim : s.index Address.candidates = m :=
    (hStartIndex _ (Or.inl (by decide))).trans rfl
  have hCandidateRoom : base+2+m ≤ addressLimit E := by
    unfold addressLimit
    dsimp only [base]
    omega
  obtain ⟨k,t,hk,eScan,hCur,hI⟩ := scanCosts_correct E base s eStart.safe_end hDim hOutStart hLimit
    (by omega) hCandidateRoom hScanStart
  obtain ⟨j,v,hj,eCompute,hBest,hData,hIndex⟩ := compute_cheap_correct E base s t eScan.safe_end hI hcheap
  have hAddress : v.index Address.output = base := by rw [hIndex]; exact hCur.2.1
  obtain ⟨out, eRestore, hResult, hRestoreLow, hRestoreHigh, hRestoreIndex⟩ := storeAndRestore_correct
    (DataInvariant E) (addressLimit E) v eCompute.safe_end
    (by rw [hAddress]; omega) (by rw [hAddress]; omega)
  let steps := (75+n*(4*m+5)+k)+(j+34)
  have hEval : RAM.Block.Eval (MemoryBound (DataInvariant E) (addressLimit E)) thresholdBlock
      E.ramStart.memory steps out := (eStart.seq eScan).seq (eCompute.seq eRestore)
  have hBoundSmall : steps ≤ RAM.polyBound 200 2 (n+m) := by
    have hp := Nat.mul_le_mul (show n ≤ n+m by omega) (show 4*m+5 ≤ 4*(n+m)+5 by omega)
    have hSteps : steps ≤ (n+m)*(4*(n+m)+5)+19*(n+m)+118 := by dsimp [steps]; omega
    dsimp [RAM.polyBound]
    nlinarith only [hSteps]
  have hDimBound : n + m ≤ E.inputBits+E.budget := by
    have hn : n ≤ n*m := by simpa using Nat.mul_le_mul_left n E.candidates_pos
    have hLen := ramInput_length_le_bits E
    omega
  have hBoundLarge : steps ≤ RAM.polyBound 200 2 (E.inputBits+E.budget) :=
    hBoundSmall.trans (by unfold RAM.polyBound; gcongr)
  refine ⟨steps,out,eval_weaken hEval (fun _ h => memoryBound_implies_safe E h),?_,?_,?_,hBoundLarge,hBoundSmall⟩
  · simpa only [hAddress] using hResult.trans hBest
  · intro a ha
    by_cases hlow : a < 16
    · rw [hRestoreLow _ hlow, hAddress, hData _ (by unfold Scalar.best; omega)]
      exact hI.input.1 a hlow
    · have hne : a ≠ v.index Address.output := by
        rw [hAddress]
        unfold scratchEnd at ha
        change a < base ∨ base + 64 + (2*E.budget+1) ≤ a at ha
        omega
      rw [hRestoreHigh a (Nat.le_of_not_gt hlow) hne, hData _ (by unfold Scalar.best; omega),
        hI.high _ (Nat.le_of_not_gt hlow)]
      apply hStartData a (Nat.le_of_not_gt hlow)
      unfold scratchEnd at ha
      change a < base ∨ base + 64 + (2*E.budget+1) ≤ a at ha
      omega
  · intro a ha
    rw [hRestoreIndex _ (by unfold Address.saved; omega), hIndex, hI.address a ha, hStartIndex a ha]

private theorem generalStepBound {n m : ℕ} (E : RationalElection n m) (k q : ℕ)
    (hk : k ≤ 19*m+5) (hq : q ≤ m*(20*E.budget+26)+27*E.budget+21) :
    (75+n*(4*m+5)+k)+(q+4+34) ≤ RAM.polyBound 200 2 (E.inputBits+E.budget) := by
  let N := E.inputBits+E.budget
  have hLen := ramInput_length_le_bits E
  have hnMul : n ≤ n*m := by simpa using Nat.mul_le_mul_left n E.candidates_pos
  have hn : n ≤ N := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [N]; omega
  have hb : E.budget ≤ N := by dsimp [N]; omega
  have hnp := Nat.mul_le_mul hn (show 4*m+5 ≤ 4*N+5 from by omega)
  have hmp := Nat.mul_le_mul hm (show 20*E.budget+26 ≤ 20*N+26 from by omega)
  have hUpper : (75+n*(4*m+5)+k)+(q+4+34) ≤
      N*(4*N+5)+19*N+N*(20*N+26)+27*N+139 := by omega
  change (75+n*(4*m+5)+k)+(q+4+34) ≤ 200*(N+1)^2
  nlinarith only [hUpper]

/-- The block returns the proved threshold, preserves the input and dimension registers, and
admits a unit-cost operation count independent of the numerical budget. -/
theorem thresholdBlock_correct_with_bounds :
    ∀ {n m : ℕ} (E : RationalElection n m), ∃ (steps : ℕ) (out : RAM.Memory ℚ),
        RAM.Block.Eval (Safe E 128 1) thresholdBlock E.ramStart.memory steps out ∧
        out.data (resultAddress n m) =
          (((BudgetThreshold.compute E.budget E.costList).ret.getD 0 : ℕ) : ℚ) ∧
        (∀ a, a < resultAddress n m ∨ scratchEnd E ≤ a → out.data a = E.ramStart.data a) ∧
        (∀ a, a < 2 ∨ 32 ≤ a → out.index a = E.ramStart.index a) ∧
        steps ≤ RAM.polyBound 200 2 (E.inputBits + E.budget) ∧
        (E.unitCosts → steps ≤ RAM.polyBound 200 2 (n + m)) := by
  intro n m E
  by_cases hcheap : E.costList.sum ≤ E.budget ∨ E.unitCosts
  · obtain ⟨k,t,he,hout,hdata,hindex,hall,hunit⟩ := thresholdBlock_correct_cheap E hcheap
    exact ⟨k,t,he,hout,hdata,hindex,hall,fun _ => hunit⟩
  · have hnotUnit : ¬ E.unitCosts := fun h => hcheap (Or.inr h)
    have hnotFit : E.budget < E.costList.sum := Nat.lt_of_not_ge (fun h => hcheap (Or.inl h))
    let base := resultAddress n m
    have hbase : 33 ≤ base := by unfold base resultAddress; omega
    have hroom : base+64 ≤ addressLimit E := addressLimit_room E
    have hCandidateRoom : base+2+m ≤ addressLimit E := by
      unfold addressLimit
      dsimp only [base]
      omega
    obtain ⟨s,eStart,hOutStart,_,hLimit,hScanStart,hStartData,hStartIndex⟩ := prepareInitial_correct E
    have hDim : s.index Address.candidates = m := (hStartIndex _ (Or.inl (by decide))).trans rfl
    obtain ⟨k,v,hk,eScan,hCur,hI⟩ := scanCosts_correct E base s eStart.safe_end hDim hOutStart hLimit
      (by omega) hCandidateRoom hScanStart
    obtain ⟨q,t,hq,eG,hGValue,hGFrame⟩ := generalThreshold_correct E s v hnotUnit eScan.safe_end hCur hI
    have htestBudget : (RAM.Cond.scalarLT Scalar.budget Scalar.total).test v = true := by
      have hlt : (E.budget : ℚ) < (E.costList.sum : ℚ) := by exact_mod_cast hnotFit
      rw [RAM.Cond.test, hI.budget, hI.total, prefixCost_full_total]
      exact decide_eq_true hlt
    have htestUnits : (RAM.Cond.scalarLT Scalar.zero Scalar.nonunit).test v = true := by
      simp [RAM.Cond.test, hI.zero, hI.nonunit, prefixCost_nonunit_of_not_unit E hnotUnit, cellData]
    let Safe := MemoryBound (DataInvariant E) (addressLimit E)
    have eCompute : RAM.Block.Eval Safe compute v (q+4) t := by
      have eInner := RAM.Block.Eval.branchTrue (b := RAM.Block.op (.add Scalar.best Scalar.budget Scalar.one))
        htestUnits eG
      have e := RAM.Block.Eval.branchTrue (b := RAM.Block.skip) htestBudget eInner
      have htime : 1+(1+q+1)+1 = q+4 := by omega
      simpa only [compute, htime] using e
    obtain ⟨out,eRestore,hResult,hRestoreLow,hRestoreHigh,hRestoreIndex⟩ := storeAndRestore_correct
      (DataInvariant E) (addressLimit E) t eCompute.safe_end
      (by rw [hGFrame.1]; exact (by omega : 16 ≤ base))
      (by rw [hGFrame.1]; exact (by omega : base+17 ≤ addressLimit E))
    let steps := (75+n*(4*m+5)+k)+(q+4+34)
    have eAll : RAM.Block.Eval Safe thresholdBlock E.ramStart.memory steps out :=
      (eStart.seq eScan).seq (eCompute.seq eRestore)
    refine ⟨steps,out,eval_weaken eAll (fun _ h => memoryBound_implies_safe E h),?_,?_,?_,
      generalStepBound E k q hk hq,fun hu => (hnotUnit hu).elim⟩
    · simpa only [hGFrame.1] using hResult.trans hGValue
    · intro a ha
      by_cases hlow : a < 16
      · rw [hRestoreLow a hlow, hGFrame.1]
        have h := hGFrame.2.1 (base+1+a) (by omega) (Or.inl (by omega))
        exact h.trans (hI.input.1 a hlow)
      · have ha' : a < base ∨ base+64+(2*E.budget+1) ≤ a := ha
        have hne : a ≠ t.index Address.output := by rw [hGFrame.1]; change a ≠ base; omega
        have hGHigh := hGFrame.2.1 a (Nat.le_of_not_gt hlow)
          (show a < base+17 ∨ base+17+2*E.budget < a by omega)
        rw [hRestoreHigh a (Nat.le_of_not_gt hlow) hne,hGHigh,hI.high _ (Nat.le_of_not_gt hlow)]
        exact hStartData a (Nat.le_of_not_gt hlow) (by omega)
    · intro a ha
      rw [hRestoreIndex _ (by unfold Address.saved; omega),hGFrame.2.2 a ha,hI.address a ha,hStartIndex a ha]

theorem thresholdBlock_correct :
    ∃ (operationC operationD sizeC sizeD : ℕ),
      ∀ {n m : ℕ} (E : RationalElection n m), ∃ (steps : ℕ) (out : RAM.Memory ℚ),
        RAM.Block.Eval (Safe E sizeC sizeD) thresholdBlock E.ramStart.memory steps out ∧
        out.data (resultAddress n m) =
          (((BudgetThreshold.compute E.budget E.costList).ret.getD 0 : ℕ) : ℚ) ∧
        (∀ a, a < resultAddress n m ∨ scratchEnd E ≤ a → out.data a = E.ramStart.data a) ∧
        (∀ a, a < 2 ∨ 32 ≤ a → out.index a = E.ramStart.index a) ∧
        steps ≤ RAM.polyBound operationC operationD (E.inputBits + E.budget) ∧
        (E.unitCosts → steps ≤ RAM.polyBound operationC operationD (n + m)) :=
  ⟨200,2,128,1,fun E => thresholdBlock_correct_with_bounds E⟩

end ThresholdRAM
end AdditamentPB
