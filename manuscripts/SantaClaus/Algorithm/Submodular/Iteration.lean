import SantaClaus.Algorithm.Submodular.Round
import SantaClaus.Algorithm.Submodular.Threshold
import SantaClaus.Algorithm.RoundLoop
import Algorithms.SC.FiniteFieldElimination

/-! Fixed-target iteration from a maximum big matching. -/
noncomputable section
namespace SantaClaus.Submodular

def targetInput (I : SMInst) (h : ℕ) (T : ℚ) : Word :=
  pack [natBits I.n, natBits I.m, natBits h, ratBits T]

def targetReply (I : SMInst) : Option (SMAlloc I) → Word
  | none => pack [[false]]
  | some a => pack [[true], smOut I a]

def targetGuarantee (I : SMInst) (h : ℕ) (T : ℚ) : Option (SMAlloc I) → Prop
  | none => smOpt I < T
  | some a => T / (lossSC I.n h : ℚ) ≤ smScore I a

-- uses: singletonThreshold_bounds
theorem matchingOnly (I : SMInst) (h : ℕ) (T : ℚ) (hT : 0 < T)
    (hh : 1 ≤ h ∧ h ≤ roundsLog I.n) (hlarge : I.m ≤ lossSC I.n h) (hopt : T ≤ smOpt I) :
    ∃ a : SMAlloc I, (∀ i, ∃ g, a g = some i ∧ T / (lossSC I.n h : ℚ) ≤ I.v i {g}) ∧
      T / (lossSC I.n h : ℚ) ≤ smScore I a := by
  classical
  obtain ⟨threshold_nonneg, _, optimum_le⟩ := singletonThreshold_bounds I
  have bound := hopt.trans optimum_le
  have goods_pos : (0 : ℚ) < I.m := by
    by_contra! notPositive
    exact (not_le_of_gt hT) (bound.trans
      (mul_nonpos_of_nonpos_of_nonneg notPositive threshold_nonneg))
  have threshold_pos : 0 < singletonThreshold I := by
    by_contra! notPositive
    exact (not_le_of_gt hT) (bound.trans
      (mul_nonpos_of_nonneg_of_nonpos goods_pos.le notPositive))
  let candidates := insert 0 (Finset.univ.image (bottleneck I))
  obtain ⟨value, member, best⟩ := Finset.exists_mem_eq_sup'
    (s := candidates) ⟨0, Finset.mem_insert_self _ _⟩ id
  change singletonThreshold I = value at best
  obtain zero | hasMatching := Finset.mem_insert.mp member
  · exact (ne_of_gt threshold_pos (best.trans zero)).elim
  obtain ⟨matching, _, matchingValue⟩ := Finset.mem_image.mp hasMatching
  have optimumMatching := best.trans matchingValue.symm
  have loss_pos : (0 : ℚ) < lossSC I.n h := by
    exact goods_pos.trans_le (by exact_mod_cast hlarge)
  have enough : T / (lossSC I.n h : ℚ) ≤ bottleneck I matching := by
    rw [← optimumMatching]
    apply (div_le_iff₀ loss_pos).mpr
    exact bound.trans (by
      rw [mul_comm (singletonThreshold I)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlarge) threshold_nonneg)
  let alloc : SMAlloc I := fun g =>
    if chosen : ∃ i, matching i = g then some (Classical.choose chosen) else none
  have matched (i : Fin I.n) : alloc (matching i) = some i := by
    have chosen : ∃ j, matching j = matching i := ⟨i,rfl⟩
    exact (dite_eq_left chosen).trans
      (congrArg some (matching.injective (Classical.choose_spec chosen)))
  have singleton (i : Fin I.n) : T / (lossSC I.n h : ℚ) ≤ I.v i {matching i} :=
    enough.trans (Finset.inf'_le _ (Finset.mem_univ i))
  refine ⟨alloc, fun i => ⟨matching i, matched i, singleton i⟩, (le_smScore_iff I alloc _).mpr ?_⟩
  intro i
  exact (singleton i).trans ((I.valuation i).monotone
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, matched i⟩)))

/-- The same partial-allocation format represents both the big matching and
the retained small bundles. Big goods take precedence, and small goods
are outside the matching. -/
def RoundOutput.allocation {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s t) :
    Alloc s.projection.I :=
  fun g => if a.big g = none then a.small g else a.big g

theorem RoundOutput.finish {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s t)
    (covered : a.uncovered.card = 0) (floor : s.delta ≤ roundFloor s t) :
    s.target / (lossSC s.projection.I.n s.projection.h : ℚ) ≤
      smScore s.rawInstance a.allocation := by
  apply (le_smScore_iff _ _ _).mpr
  intro i
  change Agent s at i
  have bundle_mem (g : Good s) (assigned : a.allocation g = some i) :
      g ∈ smBundle s.rawInstance a.allocation i := by
    unfold smBundle
    exact (@Finset.mem_filter (Good s) (fun k => a.allocation k = some i)
      (fun k => @Option.instDecidableEq (Agent s) inferInstance (a.allocation k) (some i))
      Finset.univ g).mpr ⟨Finset.mem_univ _, assigned⟩
  have coveredAgent : i ∈ Augment.Owners a.big ∪ Augment.Owners a.small := by
    by_contra unassigned
    have mem : i ∈ a.uncovered := Finset.mem_compl.mpr unassigned
    rw [Finset.card_eq_zero.mp covered] at mem
    exact Finset.notMem_empty i mem
  have normalized : s.delta ≤ s.valuation i (smBundle s.rawInstance a.allocation i) := by
    rcases Finset.mem_union.mp coveredAgent with big | small
    · obtain ⟨g, matched⟩ := (Augment.mem a.big i).mp big
      have assigned : a.allocation g = some i :=
        (ite_eq_right (fun empty => (Option.some_ne_none i) (matched.symm.trans empty))).trans matched
      have includes : ({g} : Finset (Good s)) ⊆ smBundle s.rawInstance a.allocation i :=
        Finset.singleton_subset_iff.mpr (bundle_mem g assigned)
      have singleton := a.bigVal i g matched
      rw [s.singleton i g] at singleton
      exact singleton.trans ((s.valuation i).monotone includes)
    · have includes : goodsOf a.small i ⊆ smBundle s.rawInstance a.allocation i := by
        intro g member
        have smallOwns := (Finset.mem_filter.mp member).2
        have assigned : a.allocation g = some i :=
          (ite_eq_left (a.outside i g smallOwns)).trans smallOwns
        exact bundle_mem g assigned
      exact floor.trans ((a.value i small).trans ((s.valuation i).monotone includes))
  change s.delta ≤ min 1 (s.raw i (smBundle s.rawInstance a.allocation i) / s.target) at normalized
  have lower := (le_div_iff₀ s.target_pos).mp (le_min_iff.mp normalized).2
  change s.target / (lossSC s.projection.I.n s.projection.h : ℚ) ≤
    s.raw i (smBundle s.rawInstance a.allocation i)
  simpa only [SMExchangeInput.delta, one_div, div_eq_mul_inv, one_mul, mul_comm] using lower

theorem RoundOutput.finishAfterTrace {s : SMExchangeInput}
    (a : RoundOutput s (4 * roundsLog s.projection.I.n)) (uncovered : ℕ → ℕ)
    (start : uncovered 0 ≤ s.projection.I.n)
    (progress : ∀ t < 4 * roundsLog s.projection.I.n, 4 * uncovered (t + 1) ≤ 3 * uncovered t)
    (final : uncovered (4 * roundsLog s.projection.I.n) = a.uncovered.card)
    (floor : s.delta ≤ roundFloor s (4 * roundsLog s.projection.I.n)) :
    s.target / (lossSC s.projection.I.n s.projection.h : ℚ) ≤
      smScore s.rawInstance a.allocation :=
  a.finish (final.symm.trans (rounds_complete uncovered start progress)) floor


/-- Preserve the normalized instance, target and oracle while advancing the
big matching and the set of uncovered agents. -/
def RoundOutput.next {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s t) : SMExchangeInput where
  projection := RoundLoop.reset s.projection a.big a.small a.single a.bigVal
  raw := s.raw
  target := s.target
  target_pos := s.target_pos
  bits := s.bits
  bits_le := s.bits_le
  singleton := s.singleton

theorem RoundOutput.next_raw {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s t) :
    a.next.rawInstance = s.rawInstance := rfl

theorem RoundOutput.next_uncovered {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s t) :
    a.next.projection.R = a.uncovered := rfl

theorem RoundOutput.next_invariant {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s (t + 1)) :
    RoundInput a.next a.small (t + 1) := by
  refine ⟨a.outside, a.smallVal, a.disjoint, rfl, fun i hi => ⟨Nat.succ_pos t, ?_⟩⟩
  exact a.value i hi

theorem RoundOutput.finishAtLimit {s : SMExchangeInput}
    (a : RoundOutput s (4 * roundsLog s.projection.I.n)) (uncovered : ℕ → ℕ)
    (start : uncovered 0 ≤ s.projection.I.n)
    (progress : ∀ t < 4 * roundsLog s.projection.I.n, 4 * uncovered (t + 1) ≤ 3 * uncovered t)
    (final : uncovered (4 * roundsLog s.projection.I.n) = a.uncovered.card) :
    s.target / (lossSC s.projection.I.n s.projection.h : ℚ) ≤
      smScore s.rawInstance a.allocation := by
  have positive : 0 < 4 * roundsLog s.projection.I.n := by
    have bound := s.projection.depth
    omega
  exact a.finishAfterTrace uncovered start progress final
    (roundFloor_gt_bound s _ positive le_rfl).le

private theorem emptyOwners {I : Inst} :
    Augment.Owners (fun _ : Fin I.m => (none : Option (Fin I.n))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨g,hg⟩ := (Augment.mem _ _).mp hi
  cases hg

theorem initialRoundInput (s : SMExchangeInput)
    (initial : s.projection.R = (Augment.Owners s.projection.M)ᶜ) :
    RoundInput s (fun _ => none) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h
    cases h
  · intro _ _ h
    cases h
  · rw [emptyOwners]
    exact Finset.disjoint_empty_right _
  · rw [emptyOwners, Finset.union_empty, initial]
  · rw [emptyOwners]
    exact fun _ h => (Finset.notMem_empty _ h).elim


theorem roundsLog_le_agents {n : ℕ} (hn : 2 ≤ n) : roundsLog n ≤ n := by
  rw [roundsLog_eq, Nat.clog_le_iff_le_pow (by decide)]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases valid : 2 ≤ n
    · calc
        2 * (n + 1) ≤ 2 * (2 * n) := by omega
        _ ≤ 2 * (2 ^ n) := Nat.mul_le_mul_left 2 (ih valid)
        _ = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
    · have one : n = 1 := by omega
      subst n
      decide

/-- The additive projection only records normalized singleton values and is
used for the edge labels. Bundle values stay in the original oracle. -/
private def singletonProjection (I : SMInst) (T : ℚ) (positive : 0 < T) : Inst where
  n := I.n
  m := I.m
  hn := I.hn
  v i g := ((I.valuation i).capAt T positive) {g}
  nonneg i g := ((I.valuation i).capAt T positive).nonneg {g}

def beginSearch (I : SMInst) (h : ℕ) (T : ℚ) (agents : 2 ≤ I.n)
    (depth : 1 ≤ h ∧ h ≤ roundsLog I.n) (positive : 0 < T)
    (large : lossSC I.n h < I.m) : SearchInput :=
  ⟨{
    projection := {
      I := singletonProjection I T positive
      h := h
      hn := agents
      depth := depth
      M := fun _ => none
      R := Finset.univ
      single := by intro _ _ _ impossible; cases impossible
      big := by intro _ _ impossible; cases impossible
      unmatched := by intro _ _ _ impossible; cases impossible
    }
    raw := I.valuation
    target := T
    target_pos := positive
    bits := I.B
    bits_le := I.bits_le
    singleton := fun _ _ => rfl
  }, large⟩

theorem beginSearch_raw (I : SMInst) (h : ℕ) (T : ℚ) (agents : 2 ≤ I.n)
    (depth : 1 ≤ h ∧ h ≤ roundsLog I.n) (positive : 0 < T) (large : lossSC I.n h < I.m) :
    (beginSearch I h T agents depth positive large).val.rawInstance = I := by
  cases I
  rfl

theorem beginSearch_invariant (I : SMInst) (h : ℕ) (T : ℚ) (agents : 2 ≤ I.n)
    (depth : 1 ≤ h ∧ h ≤ roundsLog I.n) (positive : 0 < T) (large : lossSC I.n h < I.m) :
    RoundInput (beginSearch I h T agents depth positive large).val (fun _ => none) 0 := by
  apply initialRoundInput
  change Finset.univ = (Augment.Owners
    (I := singletonProjection I T positive) (fun _ => none))ᶜ
  rw [emptyOwners]
  simp

def iterationWord (s : SMExchangeInput) (old : Alloc s.projection.I) (t : ℕ) : Word :=
  pack [s.word, out s.projection.I old, natBits (t + 1)]

private theorem naturalWordBound (n : ℕ) : (natBits n).length ≤ n := by
  rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem roundAllocationSize (I : Inst) (a : Alloc I) :
    (out I a).length ≤ I.m * (2 * I.n + 1) := by
  apply SantaClaus.FFE.tab_length
  intro g
  cases eq : a g with
  | none => exact (naturalWordBound 0).trans (Nat.zero_le _)
  | some i => exact (naturalWordBound (i.val + 1)).trans i.isLt

private theorem packTwo_length (x y : Word) :
    (pack [x,y]).length = 2*x.length + 2*y.length + 2 := by
  simp [pack, frame]
  omega

private theorem packThree_length (x y z : Word) :
    (pack [x,y,z]).length = 2*x.length + 2*y.length + 2*z.length + 3 := by
  simp [pack, frame]
  omega

/-- The normalized singleton table is the only precision-dependent component
of the serialized round word. Clock, owner fields and uncovered bits stay
bounded throughout the loop. -/
theorem iterationWord_length (s : SMExchangeInput) (old : Alloc s.projection.I) (t : ℕ)
    (legal : t + 1 ≤ 4 * roundsLog s.projection.I.n) :
    (iterationWord s old t).length ≤
      4096 * (s.projection.I.n + s.projection.I.m + s.bits + (ratBits s.target).length + 1) ^ 3 := by
  let n := s.projection.I.n
  let m := s.projection.I.m
  let L := n + m + s.bits + (ratBits s.target).length + 1
  have pos : 1 ≤ L := by dsimp [L]; omega
  have nL : n ≤ L := by dsimp [L]; omega
  have mL : m ≤ L := by dsimp [L]; omega
  have hL : s.projection.h ≤ L :=
    (s.projection.depth.2.trans (roundsLog_le_agents s.projection.hn)).trans nL
  have tL : t + 1 ≤ 4 * L := legal.trans
    (Nat.mul_le_mul_left _ ((roundsLog_le_agents s.projection.hn).trans nL))
  have l2 : L ≤ L ^ 2 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < L) (show 1 ≤ 2 by decide))
  have l3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right (by omega : 0 < L) (by decide)
  let matrix := tab fun i : Fin n => tab fun g : Fin m => ratBits (s.projection.I.v i g)
  have each (i : Fin n) (g : Fin m) : (ratBits (s.projection.I.v i g)).length ≤ 12 * L := by
    rw [s.singleton]
    exact ((s.raw i).capAt_bits s.target s.target_pos (s.bits_le i) {g}).trans
      (Nat.mul_le_mul_left _ (by dsimp [L]; omega))
  have rows (i : Fin n) :
      (tab (fun g : Fin m => ratBits (s.projection.I.v i g))).length ≤ 25 * L ^ 2 := by
    have bound := SantaClaus.FFE.tab_length (each i)
    apply bound.trans
    calc
      _ ≤ L * (25 * L) := Nat.mul_le_mul mL (by omega)
      _ = _ := by ring
  have table : matrix.length ≤ 51 * L ^ 3 := by
    apply (SantaClaus.FFE.tab_length rows).trans
    calc
      _ ≤ L * (51 * L ^ 2) := Nat.mul_le_mul nL (by omega)
      _ = _ := by ring
  have inst : (encode s.projection.I).length ≤ 109 * L ^ 3 := by
    change (pack [natBits n, natBits m, matrix]).length ≤ _
    rw [packThree_length]
    have hn := (naturalWordBound n).trans nL
    have hm := (naturalWordBound m).trans mL
    omega
  have oldSize : (out s.projection.I old).length ≤ 3 * L ^ 2 := by
    apply (roundAllocationSize s.projection.I old).trans
    calc
      _ ≤ L * (3 * L) := Nat.mul_le_mul mL (by omega)
      _ = _ := by ring
  have bigSize : (out s.projection.I s.projection.M).length ≤ 3 * L ^ 2 := by
    apply (roundAllocationSize s.projection.I s.projection.M).trans
    calc
      _ ≤ L * (3 * L) := Nat.mul_le_mul mL (by omega)
      _ = _ := by ring
  have mask : (setBitsSC s.projection.R).length ≤ 3 * n := by
    rw [Nat.mul_comm 3]
    exact SantaClaus.FFE.tab_length (C := 1)
      (f := fun i : Fin n => [decide (i ∈ s.projection.R)]) (fun _ => le_rfl)
  have hsize := (naturalWordBound s.projection.h).trans hL
  have tsize := (naturalWordBound (t + 1)).trans tL
  have targetSize : (ratBits s.target).length ≤ L := by dsimp [L]; omega
  unfold iterationWord SMExchangeInput.word exchangeBits request
  rw [packThree_length, packTwo_length, packThree_length, packTwo_length]
  change _ ≤ 4096 * L ^ 3
  omega

theorem iterationWord_agents_le (s : SMExchangeInput) (old : Alloc s.projection.I) (t : ℕ) :
    s.projection.I.n ≤ (iterationWord s old t).length := by
  let table := tab fun i : Fin s.projection.I.n =>
    tab fun g : Fin s.projection.I.m => ratBits (s.projection.I.v i g)
  have rows : s.projection.I.n ≤ table.length := table_width _
  unfold iterationWord SMExchangeInput.word exchangeBits request encode
  rw [packThree_length, packTwo_length, packThree_length, packTwo_length, packThree_length]
  change _ ≤ 2 * (2 * (2 * (2 * (2 * (natBits s.projection.I.n).length +
    2 * (natBits s.projection.I.m).length + 2 * table.length + 3) +
    2 * (natBits s.projection.h).length + 2) +
    2 * (out s.projection.I s.projection.M).length + 2 * (setBitsSC s.projection.R).length + 3) +
    2 * (ratBits s.target).length + 2) + 2 * (out s.projection.I old).length +
    2 * (natBits (t + 1)).length + 3
  omega

namespace IterationController

open scoped Classical

open Complexity FairDivision.Optimization.UniformLaxProgramFP

private theorem packTwo_fp {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun w => pack [f w, g w]) ∈ FP := by
  simpa [pack] using Cobham.appendFn_mem_FP (frame_fp hf) (frame_fp hg)

private theorem packThree_fp {f g h : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) (hh : h ∈ FP) :
    (fun w => pack [f w, g w, h w]) ∈ FP := by
  simpa [pack] using Cobham.appendFn_mem_FP (frame_fp hf)
    (Cobham.appendFn_mem_FP (frame_fp hg) (frame_fp hh))

private def mergedField (big small : Word → Word) (w : Word) : Word :=
  let g := (pairSnd w).length
  let first := fieldAt (big (pairFst w)) g
  if first = [] then fieldAt (small (pairFst w)) g else first

private def merge (big small : Word → Word) (w : Word) : Word :=
  emit (fun v => packedCount (big v)) (fun v => frame (mergedField big small v)) w

set_option maxHeartbeats 800000 in
private theorem merge_fp {big small : Word → Word} (hb : big ∈ FP) (hs : small ∈ FP) :
    merge big small ∈ FP := by
  let left (w : Word) := fieldAt (big (pairFst w)) (pairSnd w).length
  let right (w : Word) := fieldAt (small (pairFst w)) (pairSnd w).length
  have left_fp : left ∈ FP := fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hb) UnaryFn.index
  have right_fp : right ∈ FP := fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hs) UnaryFn.index
  have empty : FPPred (fun w => left w = []) := by
    obtain ⟨pred, fp, exactPred⟩ := FPPred.eq (UnaryFn.length left_fp) (UnaryFn.const 0)
    exact ⟨pred, fp, fun w => List.length_eq_zero_iff.symm.trans (exactPred w)⟩
  have choose : mergedField big small ∈ FP := by
    change (fun w => if left w = [] then right w else left w) ∈ FP
    exact empty.ite_mem_FP right_fp left_fp
  exact emit_fp (packedCount_fp.comp hb) (frame_fp choose)

private theorem natBits_eq_nil (k : ℕ) : natBits k = [] ↔ k = 0 := by
  rw [← List.length_eq_zero_iff, natBits, Nat.size_eq_bits_len, Nat.size_eq_zero]

private theorem merge_exact {s : SMExchangeInput} {t : ℕ} (a : RoundOutput s t)
    (w : Word) (big small : Word → Word)
    (left : big w = out s.projection.I a.big) (right : small w = out s.projection.I a.small) :
    merge big small w = smOut s.rawInstance a.allocation := by
  apply emit_frames
  · rw [left, out, tab, packedCount_pack, List.length_ofFn]
    rfl
  · intro g
    simp only [mergedField, child, pairFst_pair, pairSnd_pair, List.length_replicate, left, right, out]
    let j : Fin s.projection.I.m := g
    rw [show g.val = j.val from rfl, fieldAt_tab _ j, fieldAt_tab _ j]
    cases h : a.big g with
    | none => simp [RoundOutput.allocation, j, h, natBits_eq_nil]; rfl
    | some i =>
      have nz : ¬natBits (i.val+1) = [] := fun he => (Nat.succ_ne_zero _) ((natBits_eq_nil _).mp he)
      simp [RoundOutput.allocation, h, nz]; rfl

private def readPrior (w : Word) : Word := fieldAt w 0
private def readReply (w : Word) : Word := fieldAt w 1
private def readOutcome (w : Word) : Word := fieldAt (readReply w) 1
private def readBig (w : Word) : Word := fieldAt (readOutcome w) 0
private def readSmall (w : Word) : Word := fieldAt (readOutcome w) 1
private def readUncovered (w : Word) : Word := fieldAt (readOutcome w) 2

private def accepted (w : Word) : Prop := (fieldAt (readReply w) 0)[0]?.getD false = true

private def openAgent (w : Word) : Prop :=
  ∃ j < packedCount (readUncovered w), (fieldAt (readUncovered w) j)[0]?.getD false = true

private def readState (w : Word) : Word := fieldAt (readPrior w) 0
private def readRequest (w : Word) : Word := fieldAt (fieldAt (readState w) 0) 0
private def readTarget (w : Word) : Word := fieldAt (readState w) 1

private def advanceClock (w : Word) : ℕ := cappedNat (fieldAt (readPrior w) 2) (4 * w.length) + 1

private def advanceState (w : Word) : Word :=
  pack [pack [pack [readRequest w, readBig w, readUncovered w], readTarget w],
    readSmall w, natBits (advanceClock w)]

private def finishSome (w : Word) : Word := pack [[true], merge readBig readSmall w]

def disposition (w : Word) : Word :=
  if accepted w then
    if openAgent w then oracleLoopNext (advanceState w)
    else oracleLoopDone (finishSome w)
  else oracleLoopDone (pack [[false]])

theorem disposition_fp : disposition ∈ FP := by
  have p := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have r := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have o := fieldAt_fp r (UnaryFn.const 1)
  have b : readBig ∈ FP := fieldAt_fp o (UnaryFn.const 0)
  have s : readSmall ∈ FP := fieldAt_fp o (UnaryFn.const 1)
  have u : readUncovered ∈ FP := fieldAt_fp o (UnaryFn.const 2)
  have yes : FPPred accepted := FPPred.getBit (fieldAt_fp r (UnaryFn.const 0)) (UnaryFn.const 0)
  have has : FPPred openAgent := by
    have field := fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP u) UnaryFn.index
    obtain ⟨test, fp, exactTest⟩ := FPPred.exists_lt (packedCount_fp.comp u)
      (FPPred.getBit field (UnaryFn.const 0))
    refine ⟨test, fp, fun w => ?_⟩
    simpa only [openAgent, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate] using exactTest w
  have state := fieldAt_fp p (UnaryFn.const 0)
  have req : readRequest ∈ FP := fieldAt_fp (fieldAt_fp state (UnaryFn.const 0)) (UnaryFn.const 0)
  have tar : readTarget ∈ FP := fieldAt_fp state (UnaryFn.const 1)
  have clock : UnaryFn advanceClock := (cappedNat_fp (fieldAt_fp p (UnaryFn.const 2))
    ((UnaryFn.const 4).mul (UnaryFn.length id_mem_FP))).add (UnaryFn.const 1)
  have moved : advanceState ∈ FP := packThree_fp (packTwo_fp (packThree_fp req b u) tar)
    s (bits_mem_FP clock)
  have result : finishSome ∈ FP := packTwo_fp (constFn_mem_FP [true]) (merge_fp b s)
  exact yes.ite_mem_FP (has.ite_mem_FP (packTwo_fp (constFn_mem_FP [true]) moved)
    (packTwo_fp (constFn_mem_FP [false]) result))
    (constFn_mem_FP (oracleLoopDone (pack [[false]])))

def retainedInput {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (a : Option (RoundOutput s (t+1))) : Word :=
  pack [iterationWord s old t, roundReply a]

theorem disposition_reject {s : SMExchangeInput} (old : Alloc s.projection.I) (t : ℕ) :
    disposition (retainedInput (old := old) (t := t) none) =
      oracleLoopDone (targetReply s.rawInstance none) := by
  simp [disposition, retainedInput, readReply, accepted, roundReply, targetReply, fieldAt_pack]

private theorem tableOpen (s : SMExchangeInput) (set : Finset (Agent s)) :
    (∃ j < packedCount (setBitsSC set), (fieldAt (setBitsSC set) j)[0]?.getD false = true) ↔ set.Nonempty := by
  have count : packedCount (setBitsSC set) = s.projection.I.n := by
    simp [setBitsSC, tab, packedCount_pack]
  rw [count]
  constructor
  · rintro ⟨j,hj,present⟩
    let i : Agent s := ⟨j,hj⟩
    refine ⟨i, ?_⟩
    change (fieldAt (tab (fun k : Agent s => [decide (k ∈ set)])) i.val)[0]?.getD false = true at present
    simpa [fieldAt_tab] using present
  · rintro ⟨i,member⟩
    refine ⟨i.val,i.isLt,?_⟩
    simp [setBitsSC,fieldAt_tab,member]

theorem disposition_success {s : SMExchangeInput} (old : Alloc s.projection.I) (t : ℕ)
    (a : RoundOutput s (t+1)) (legal : t+1 ≤ 4 * roundsLog s.projection.I.n)
    (length : s.projection.I.n ≤ (iterationWord s old t).length)
    (rounds : roundsLog s.projection.I.n ≤ s.projection.I.n) :
    disposition (retainedInput (old := old) (some a)) =
      if a.uncovered.Nonempty then oracleLoopNext (iterationWord a.next a.small (t+1))
      else oracleLoopDone (targetReply s.rawInstance (some a.allocation)) := by
  let w := retainedInput (old := old) (some a)
  have fields : readBig w = out s.projection.I a.big ∧
      readSmall w = out s.projection.I a.small ∧ readUncovered w = setBitsSC a.uncovered := by
    simp [w, retainedInput, readBig, readSmall, readUncovered, readOutcome, readReply,
      roundReply, RoundOutput.word, fieldAt_pack]
  have has : openAgent w ↔ a.uncovered.Nonempty := by
    simpa only [openAgent, fields.2.2] using (tableOpen s a.uncovered)
  have successFlag : accepted w := by
    simp [accepted, w, retainedInput, readReply, roundReply, fieldAt_pack]
  have inputBound : (iterationWord s old t).length ≤ w.length := by
    unfold w retainedInput
    simp [pack, frame]
  have clock : advanceClock w = t+1+1 := by
    have cap : t+1 ≤ 4*w.length :=
      legal.trans (Nat.mul_le_mul_left _ (rounds.trans (length.trans inputBound)))
    have field : fieldAt (readPrior w) 2 = natBits (t+1) := by
      simp [w, retainedInput, readPrior, iterationWord, fieldAt_pack]
    simp only [advanceClock, field, cappedNat_bits cap]
  have requestWord : readRequest w = request s.projection.I s.projection.h := by
    simp [readRequest, readState, readPrior, w, retainedInput, fieldAt_pack, iterationWord,
      SMExchangeInput.word, exchangeBits]
  have targetWord : readTarget w = ratBits s.target := by
    simp [readTarget, readState, readPrior, w, retainedInput, fieldAt_pack, iterationWord,
      SMExchangeInput.word]
  have next : advanceState w = iterationWord a.next a.small (t+1) := by
    unfold advanceState
    rw [fields.1, fields.2.1, fields.2.2, clock, requestWord, targetWord]
    rfl
  have result : finishSome w = targetReply s.rawInstance (some a.allocation) := by
    change pack [[true], merge readBig readSmall w] =
      pack [[true], smOut s.rawInstance a.allocation]
    rw [merge_exact a w readBig readSmall fields.1 fields.2.1]
  change disposition w = _
  simp only [disposition, ite_eq_left successFlag, has, next, result]


private theorem traceOutputLength {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {input output : Word} {calls : List OracleCall} {steps : ℕ}
    (trace : OracleTrace P oracle M input output calls steps) : output.length ≤ steps := by
  induction trace with
  | done => omega
  | ask _ _ _ ih => omega

private structure TimedRound (P : OracleProgram) where
  oracle : WordOracle
  input : Word
  output : Word
  queries : ℕ
  time : ℝ
  run : OracleRuns P oracle input output queries time

private theorem TimedRound.nonnegative {P : OracleProgram} (x : TimedRound P) : 0 ≤ x.time := by
  obtain ⟨calls, steps, _, _, bound⟩ := x.run
  exact (Nat.cast_nonneg steps).trans bound

private theorem TimedRound.outputLength {P : OracleProgram} (x : TimedRound P) :
    (x.output.length : ℝ) ≤ x.time := by
  obtain ⟨calls, steps, trace, _, bound⟩ := x.run
  exact (show (x.output.length : ℝ) ≤ steps by exact_mod_cast traceOutputLength trace).trans bound

theorem compileDisposition (P : OracleProgram) :
    ∃ (Body : OracleProgram) (C d : ℕ), ∀ oracle input output q t,
      OracleRuns P oracle input output q t →
      OracleRuns Body oracle input (disposition (pack [input,output])) q
        ((C : ℝ) * (t + input.length + 1) ^ d) := by
  let duplicate (w : Word) := pack [w,w]
  have dupe_fp : duplicate ∈ FP := packTwo_fp id_mem_FP id_mem_FP
  obtain ⟨Before, A, a, before⟩ := OracleProgram.implementPure dupe_fp
  obtain ⟨Retained, B, b, retain⟩ := OracleProgram.retain P
  obtain ⟨First, C, c, first⟩ := OracleProgram.seq Before Retained
  obtain ⟨After, D, d, after⟩ := OracleProgram.implementPure disposition_fp
  obtain ⟨Body, E, e, whole⟩ := OracleProgram.seq First After
  let scale : Scale (TimedRound P) := ⟨fun x => x.time + x.input.length + 1, fun x => by
    linarith [x.nonnegative, Nat.cast_nonneg (α := ℝ) x.input.length]⟩
  let preTime (x : TimedRound P) : ℝ := A * (x.input.length + 1 : ℝ) ^ a
  let retainTime (x : TimedRound P) : ℝ := B * (x.time + x.input.length + x.input.length + 1) ^ b
  let firstTime (x : TimedRound P) : ℝ := C * (preTime x + retainTime x + 1) ^ c
  let intermediate (x : TimedRound P) := pack [x.input,x.output]
  let postTime (x : TimedRound P) : ℝ := D * ((intermediate x).length + 1 : ℝ) ^ d
  let total (x : TimedRound P) : ℝ := E * (firstTime x + postTime x + 1) ^ e
  have inputBound : scale.Small (fun x => (x.input.length : ℝ)) :=
    scale.self.mono (fun x => by dsimp [scale]; linarith [x.nonnegative])
  have timeBound : scale.Small (fun x => x.time) :=
    scale.self.mono (fun x => by dsimp [scale]; linarith [Nat.cast_nonneg (α := ℝ) x.input.length])
  have outputBound : scale.Small (fun x => (x.output.length : ℝ)) := timeBound.mono (fun x => x.outputLength)
  have middleBound : scale.Small (fun x => ((intermediate x).length : ℝ)) := by
    apply ((inputBound.add inputBound).add (outputBound.add outputBound)).add (scale.const 2) |>.mono
    intro x
    have length : (intermediate x).length = 2 * x.input.length + 2*x.output.length + 2 := by
      simp [intermediate, pack, frame]
      omega
    change ((intermediate x).length : ℝ) ≤ _
    rw [length]
    push_cast
    linarith
  have A' : scale.Small preTime := inputBound.poly (fun _ => by positivity) A a
  have B' : scale.Small retainTime :=
    ((timeBound.add inputBound).add inputBound).poly
      (fun x => by linarith [x.nonnegative, Nat.cast_nonneg (α := ℝ) x.input.length]) B b
  have C' : scale.Small firstTime := (A'.add B').poly
    (fun x => by dsimp [preTime, retainTime]; have := x.nonnegative; positivity) C c
  have D' : scale.Small postTime := middleBound.poly (fun _ => by positivity) D d
  have E' : scale.Small total := (C'.add D').poly
    (fun x => by dsimp [firstTime, preTime, retainTime, postTime]; have := x.nonnegative; positivity) E e
  obtain ⟨K,k,elapsed⟩ := E'
  refine ⟨Body,K,k,fun oracle input output q t legal => ?_⟩
  let x : TimedRound P := ⟨oracle,input,output,q,t,legal⟩
  have step₁ := before oracle input
  have step₂ := retain oracle input input output q t legal
  have step₃ := first oracle input (duplicate input) (intermediate x) 0 q (preTime x) (retainTime x)
    step₁ step₂
  have step₄ := after oracle (intermediate x)
  have run := whole oracle input (intermediate x) (disposition (intermediate x)) q 0
    (firstTime x) (postTime x) (by simpa only [Nat.zero_add] using step₃) step₄
  simpa only [Nat.add_zero] using run.mono (elapsed x)


/-- The reviewed U20 call interface, supplied by the caller of the loop. -/
def RoundStage (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ (p : SearchInput) (old : Alloc p.val.projection.I) (t : ℕ),
    RoundInput p.val old t → t + 1 ≤ 4 * roundsLog p.val.projection.I.n →
    ∃ result : Option (RoundOutput p.val (t + 1)),
      (result = none → smOpt p.val.rawInstance < p.val.target) ∧
      (∀ o, result = some o → 4 * o.uncovered.card ≤ 3 * p.val.projection.R.card) ∧
      StageRuns P p.val.rawInstance (iterationWord p.val old t) (roundReply result)
        (C * (stageScale p.val + 1) ^ d)
        ((C : ℝ) * ((stageScale p.val + 1 : ℕ) : ℝ) ^ d *
          ((p.val.bits + (iterationWord p.val old t).length + 1 : ℕ) : ℝ) ^ d)

private def remaining (s : SMExchangeInput) := 4 * roundsLog s.projection.I.n

private def ProgressPrefix (s : SMExchangeInput) (t : ℕ) : Prop :=
  ∃ r : ℕ → ℕ, r 0 ≤ s.projection.I.n ∧
    (∀ j < t, 4 * r (j+1) ≤ 3 * r j) ∧ r t = s.projection.R.card

private theorem extendPrefix {s : SMExchangeInput} {t : ℕ}
    (old : ProgressPrefix s t) (a : RoundOutput s (t+1))
    (progress : 4 * a.uncovered.card ≤ 3 * s.projection.R.card) :
    ProgressPrefix a.next (t+1) := by
  obtain ⟨r, start, step, final⟩ := old
  let extended := Function.update r (t+1) a.uncovered.card
  have same (i : ℕ) (hi : i ≤ t) : extended i = r i :=
    Function.update_of_ne (by omega) _ _
  have last : extended (t+1) = a.uncovered.card := Function.update_self _ _ _
  refine ⟨extended, ?_, ?_, last⟩
  · change extended 0 ≤ s.projection.I.n
    rwa [same 0 (Nat.zero_le _)]
  intro j hj
  by_cases eq : j = t
  · subst j
    rw [last, same t le_rfl, final]
    exact progress
  · rw [same j (by omega), same (j+1) (by omega)]
    exact step j (by omega)

private theorem covered_at_limit {s : SMExchangeInput} {t : ℕ}
    (history : ProgressPrefix s t) (last : t = remaining s) :
    s.projection.R.card = 0 := by
  obtain ⟨r, start, step, final⟩ := history
  subst t
  exact final.symm.trans (rounds_complete r start step)

private def wordCap (s : SMExchangeInput) : ℕ :=
  4096 * (s.projection.I.n + s.projection.I.m + s.bits + (ratBits s.target).length + 1) ^ 3

private def queries (C d : ℕ) (s : SMExchangeInput) : ℕ :=
  C * (stageScale s + 1) ^ d

private def timeCap (C d : ℕ) (s : SMExchangeInput) : ℝ :=
  (C : ℝ) * ((stageScale s + 1 : ℕ) : ℝ) ^ d *
    ((s.bits + wordCap s + 1 : ℕ) : ℝ) ^ d

private def bodyTime (C d K k : ℕ) (s : SMExchangeInput) : ℝ :=
  (K : ℝ) * (timeCap C d s + wordCap s + 1) ^ k

private theorem body_time_nonneg (C d K k : ℕ) (s : SMExchangeInput) :
    0 ≤ bodyTime C d K k s := by unfold bodyTime timeCap; positivity

private def Implements (P Body : OracleProgram) (K k : ℕ) : Prop :=
  ∀ oracle input output q t, OracleRuns P oracle input output q t →
    OracleRuns Body oracle input (disposition (pack [input,output])) q
      ((K : ℝ) * (t + input.length + 1) ^ k)

private theorem body_bounded {P Body : OracleProgram} {C d K k : ℕ}
    (implementation : Implements P Body K k) (s : SMExchangeInput)
    (old : Alloc s.projection.I) (t : ℕ) (legal : t+1 ≤ remaining s)
    (result : Option (RoundOutput s (t+1))) (q : ℕ)
    (run : OracleRuns P (valueOracle s.rawInstance) (iterationWord s old t) (roundReply result) q
      ((C : ℝ) * ((stageScale s + 1 : ℕ) : ℝ) ^ d *
        ((s.bits + (iterationWord s old t).length + 1 : ℕ) : ℝ) ^ d)) :
    OracleRuns Body (valueOracle s.rawInstance) (iterationWord s old t)
      (disposition (retainedInput (old := old) result)) q (bodyTime C d K k s) := by
  have wordBound : (iterationWord s old t).length ≤ wordCap s :=
    iterationWord_length s old t legal
  have step : OracleRuns P (valueOracle s.rawInstance) (iterationWord s old t) (roundReply result)
      q (timeCap C d s) := by
    apply run.mono
    unfold timeCap
    have expand : ((s.bits + (iterationWord s old t).length + 1 : ℕ) : ℝ) ≤
        ((s.bits + wordCap s + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_left wordBound s.bits) 1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) expand _) (by positivity)
  apply (implementation _ _ _ q _ step).mono
  unfold bodyTime
  have h : ((iterationWord s old t).length : ℝ) ≤ wordCap s := by exact_mod_cast wordBound
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (by linarith) _) (by positivity)
  unfold timeCap
  positivity

private theorem loopTrace {P Body : OracleProgram} {C d K k : ℕ}
    (round : RoundStage P C d) (implementation : Implements P Body K k) :
    ∀ (fuel : ℕ) (p : SearchInput) (old : Alloc p.val.projection.I) (t : ℕ),
      t + fuel = remaining p.val → t + 1 ≤ remaining p.val →
      RoundInput p.val old t → ProgressPrefix p.val t →
      ∃ selected : Option (SMAlloc p.val.rawInstance), ∃ q time,
        targetGuarantee p.val.rawInstance p.val.projection.h p.val.target selected ∧
        q ≤ fuel * queries C d p.val ∧ time ≤ (fuel : ℝ) * bodyTime C d K k p.val ∧
        OracleLoopTrace Body (valueOracle p.val.rawInstance) fuel (iterationWord p.val old t)
          (targetReply p.val.rawInstance selected) q time := by
  intro fuel
  induction fuel with
  | zero =>
    intro p old t endIndex legal invariants history
    omega
  | succ fuel ih =>
    intro p old t endIndex legal invariants history
    obtain ⟨result, reject, improves, q, qBound, elapsed⟩ := round p old t invariants legal
    have body := body_bounded implementation p.val old t legal result q elapsed
    change q ≤ queries C d p.val at qBound
    have queryBound : q ≤ (fuel+1) * queries C d p.val :=
      qBound.trans (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_left _ _)
    have timeBound : bodyTime C d K k p.val ≤ ((fuel+1 : ℕ) : ℝ) * bodyTime C d K k p.val :=
      le_mul_of_one_le_left (body_time_nonneg C d K k p.val) (by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) fuel])
    cases result with
    | none =>
      rw [disposition_reject old t] at body
      exact ⟨none, q, bodyTime C d K k p.val, reject rfl, queryBound, timeBound,
        OracleLoopTrace.done body⟩
    | some a =>
      have size := iterationWord_agents_le p.val old t
      have logBound := roundsLog_le_agents p.val.projection.hn
      rw [disposition_success old t a legal size logBound] at body
      by_cases uncovered : a.uncovered.Nonempty
      · rw [ite_eq_left uncovered] at body
        have extended := extendPrefix history a (improves a rfl)
        have still : t + 1 + 1 ≤ remaining p.val := by
          by_contra! no
          have last : t + 1 = remaining a.next := by
            change t + 1 = remaining p.val
            omega
          have total := covered_at_limit extended last
          rw [a.next_uncovered] at total
          exact uncovered.ne_empty (Finset.card_eq_zero.mp total)
        let next : SearchInput := ⟨a.next, p.property⟩
        have position : t + 1 + fuel = remaining next.val := by
          change t+1+fuel = remaining p.val
          omega
        obtain ⟨answer, calls, wait, guarantee, queryCap, timeCap', later⟩ := ih next a.small (t+1)
          position still a.next_invariant extended
        refine ⟨answer, q+calls, bodyTime C d K k p.val+wait, guarantee, ?_, ?_, ?_⟩
        · change calls ≤ fuel * queries C d p.val at queryCap
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (fuel * queries C d p.val)]
          exact Nat.add_le_add qBound queryCap
        · change wait ≤ (fuel : ℝ) * bodyTime C d K k p.val at timeCap'
          push_cast
          rw [add_mul, one_mul, add_comm ((fuel : ℝ) * bodyTime C d K k p.val)]
          exact add_le_add le_rfl timeCap'
        · exact OracleLoopTrace.next body later
      · rw [ite_eq_right uncovered] at body
        have covered : a.uncovered.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp uncovered)
        have floor := (roundFloor_gt_bound p.val (t+1) (Nat.succ_pos t) legal).le
        exact ⟨some a.allocation, q, bodyTime C d K k p.val, a.finish covered floor,
          queryBound, timeBound, OracleLoopTrace.done body⟩

private theorem loopTime_nonneg {Body : OracleProgram} {oracle : WordOracle}
    {fuel q : ℕ} {input output : Word} {time : ℝ}
    (trace : OracleLoopTrace Body oracle fuel input output q time) : 0 ≤ time := by
  induction trace with
  | done step =>
    obtain ⟨cs, ts, _, _, hh⟩ := step
    exact (Nat.cast_nonneg ts).trans hh
  | next step _ ih =>
    obtain ⟨cs, ts, _, _, hh⟩ := step
    exact add_nonneg ((Nat.cast_nonneg ts).trans hh) ih

/-- Execute the bounded fixed-target search given its exact round program and
serialized round-zero state. The oracle only sees requests from that round program. -/
theorem runIterationFromZero (P : OracleProgram) (C d : ℕ) (round : RoundStage P C d) :
    ∃ R : OracleProgram, ∃ K k B b : ℕ, ∀ (p : SearchInput) (old : Alloc p.val.projection.I),
      RoundInput p.val old 0 →
      let s := p.val
      let input := oracleLoopInput (remaining s) (iterationWord s old 0)
      ∃ selected : Option (SMAlloc s.rawInstance),
        targetGuarantee s.rawInstance s.projection.h s.target selected ∧
        StageRuns R s.rawInstance input (targetReply s.rawInstance selected)
          (remaining s * queries C d s)
          ((B : ℝ) * ((remaining s : ℝ) * bodyTime C d K k s + input.length + 1) ^ b) := by
  obtain ⟨Body, K, k, impl⟩ := compileDisposition P
  obtain ⟨R, B, b, loops⟩ := OracleProgram.boundedLoop Body
  refine ⟨R, K, k, B, b, fun p old initial => ?_⟩
  let s := p.val
  have depth := s.projection.depth
  have legal : 0 + 1 ≤ remaining s := by unfold remaining; omega
  have history : ProgressPrefix s 0 := by
    refine ⟨fun _ => s.projection.R.card, ?_, by simp, rfl⟩
    simpa using Finset.card_le_univ (s := s.projection.R)
  obtain ⟨result, q, time, correct, queries_hi, time_hi, trace⟩ :=
    loopTrace round (show Implements P Body K k from impl) (remaining s) p old 0
      (Nat.zero_add _) legal initial history
  refine ⟨result, correct, q, queries_hi, ?_⟩
  have run := loops (valueOracle s.rawInstance) (remaining s) (iterationWord s old 0)
    (targetReply s.rawInstance result) q time trace
  apply run.mono
  have tn : 0 ≤ time := loopTime_nonneg trace
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)


section StartWriter

open ExchangeTree.Writer

private structure TargetData where
  I : SMInst
  h : ℕ
  target : ℚ
  agents : 2 ≤ I.n
  depth : 1 ≤ h ∧ h ≤ roundsLog I.n
  positive : 0 < target

private def targetDataWord (x : TargetData) : Word :=
  pack [targetInput x.I x.h x.target, singletonData x.I]

private theorem wordPair {α : Type} {e f g : α → Word} (hf : ExchangeTree.Writer.W e f) (hg : ExchangeTree.Writer.W e g) :
    ExchangeTree.Writer.W e (fun a => pack [f a,g a]) := by
  obtain ⟨f', hF, eF⟩ := hf
  obtain ⟨g', hG, eG⟩ := hg
  exact ⟨_, packTwo_fp hF hG, fun x => by simp only [eF, eG]⟩

private theorem wordTriple {α : Type} {e f g h : α → Word}
    (hf : ExchangeTree.Writer.W e f) (hg : ExchangeTree.Writer.W e g) (hh : ExchangeTree.Writer.W e h) :
    ExchangeTree.Writer.W e (fun a => pack [f a,g a,h a]) := by
  obtain ⟨f', hF, eF⟩ := hf
  obtain ⟨g', hG, eG⟩ := hg
  obtain ⟨h', hH, eH⟩ := hh
  exact ⟨_, packThree_fp hF hG hH, fun x => by simp only [eF, eG, eH]⟩

private theorem rawTargetReader :
    ExchangeTree.Writer.W targetDataWord (fun x => targetInput x.I x.h x.target) :=
  ((ExchangeTree.Writer.W.self targetDataWord).field (N.const 0)).congr fun x =>
    by simp [targetDataWord, fieldAt_pack]

private theorem singletonTableReader :
    ExchangeTree.Writer.W targetDataWord (fun x => singletonData x.I) :=
  ((ExchangeTree.Writer.W.self targetDataWord).field (N.const 1)).congr fun x =>
    by simp [targetDataWord, fieldAt_pack]

private theorem targetReaders :
    N targetDataWord (fun x => x.I.n) ∧ N targetDataWord (fun x => x.I.m) ∧
    N targetDataWord (fun x => x.h) ∧ Q targetDataWord (fun x => x.target) := by
  have agents : N targetDataWord (fun x => x.I.n) :=
    ((singletonTableReader.field (N.const 0)).length).congr fun x =>
      by simp [singletonData, fieldAt_pack]
  have goods : N targetDataWord (fun x => x.I.m) :=
    ((singletonTableReader.field (N.const 1)).length).congr fun x =>
      by simp [singletonData, fieldAt_pack]
  have h : N targetDataWord (fun x => x.h) :=
    ((rawTargetReader.field (N.const 2)).decode agents).congr fun x => by
      rw [targetInput, fieldAt_pack _ _ (by simp)]
      exact cappedNat_bits (x.depth.2.trans (roundsLog_le_agents x.agents))
  have T : Q targetDataWord (fun x => x.target) :=
    (rawTargetReader.field (N.const 3)).congr fun x =>
      by simp [targetInput, fieldAt_pack]
  exact ⟨agents, goods, h, T⟩

private theorem lossReader :
    N targetDataWord (fun x => lossSC x.I.n x.h) := by
  obtain ⟨n, _, h, _⟩ := targetReaders
  obtain ⟨agents, agents_fp, agents_exact⟩ := n
  obtain ⟨depth, depth_fp, depth_exact⟩ := h
  have positive (w : Word) : 0 < max 1 (depth w) := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  refine ⟨_, unary_loss agents_fp ((UnaryFn.const 1).max depth_fp) positive, fun x => ?_⟩
  simp only [agents_exact, depth_exact, max_eq_right x.depth.1]

private theorem singletonValueReader :
    let n (x : TargetData) := x.I.n
    let m (r : Index n) := r.1.I.m
    Q (ask (ask targetDataWord n) m) (fun p => p.1.1.I.v p.1.2 {p.2}) := by
  let n (x : TargetData) := x.I.n
  let m (r : Index n) := r.1.I.m
  let rows := ask targetDataWord n
  have table : ExchangeTree.Writer.W targetDataWord (fun x => singletonTable x.I) :=
    (singletonTableReader.field (N.const 2)).congr fun x => by simp [singletonData, fieldAt_pack]
  have row : ExchangeTree.Writer.W rows (fun r => tab fun g : Fin (m r) => ratBits (r.1.I.v r.2 {g})) :=
    ((table.pull Sigma.fst (ask_outer targetDataWord n)).field (ask_inner targetDataWord n)).congr
      fun r => by unfold singletonTable; rw [fieldAt_tab]
  exact ((row.pull Sigma.fst (ask_outer rows m)).field (ask_inner rows m)).congr
    fun p => fieldAt_tab _ _

private def normalizedSingletons (x : TargetData) : Word :=
  tab fun i : Fin x.I.n => tab fun g : Fin x.I.m =>
    ratBits (((x.I.valuation i).capAt x.target x.positive) {g})

private theorem normalizedReader : ExchangeTree.Writer.W targetDataWord normalizedSingletons := by
  obtain ⟨n, m, _, T⟩ := targetReaders
  let rows := ask targetDataWord (fun x => x.I.n)
  let goods (r : Index (fun x : TargetData => x.I.n)) := r.1.I.m
  have outer := ask_outer targetDataWord (fun x => x.I.n)
  have outerRow := ask_outer rows goods
  have colCount := m.pull Sigma.fst outer
  have inverse := ((T.inv).pull Sigma.fst outer).pull Sigma.fst outerRow
  have scaled := singletonValueReader.mul inverse
  obtain ⟨read, read_fp, exactRead⟩ := scaled
  have capped : Q (ask rows goods) (fun p =>
      ((p.1.1.I.valuation p.1.2).capAt p.1.1.target p.1.1.positive) {p.2}) := by
    refine ⟨fun w => ratMin (ratBits 1) (read w),
      ratMin_fp (constFn_mem_FP (ratBits 1)) read_fp, fun p => ?_⟩
    change ratMin (ratBits 1) (read ((ask rows goods) p)) = _
    rw [exactRead p, ratMin_exact]
    rfl
  exact ExchangeTree.Writer.W.table n _ (ExchangeTree.Writer.W.table colCount _ capped)

private def exchangeStart (x : {x : TargetData // lossSC x.I.n x.h < x.I.m}) : SearchInput :=
  beginSearch x.val.I x.val.h x.val.target x.val.agents x.val.depth x.val.positive x.property

private theorem startStateReader :
    ExchangeTree.Writer.W (fun x : {x : TargetData // lossSC x.I.n x.h < x.I.m} => targetDataWord x.val)
      (fun x => oracleLoopInput (remaining (exchangeStart x).val)
        (iterationWord (exchangeStart x).val (fun _ => none) 0)) := by
  obtain ⟨n, m, h, T⟩ := targetReaders
  let input := targetDataWord
  have wordN := (rawTargetReader.field (N.const 0)).congr
    (y := fun x => natBits x.I.n) fun x => by simp [targetInput, fieldAt_pack]
  have wordM := (rawTargetReader.field (N.const 1)).congr
    (y := fun x => natBits x.I.m) fun x => by simp [targetInput, fieldAt_pack]
  have wordH := (rawTargetReader.field (N.const 2)).congr
    (y := fun x => natBits x.h) fun x => by simp [targetInput, fieldAt_pack]
  have encode := wordTriple wordN wordM normalizedReader
  have req := wordPair encode wordH
  have free : ExchangeTree.Writer.W input (fun x => tab (fun _ : Fin x.I.m => natBits 0)) :=
    ExchangeTree.Writer.W.table m _ ⟨_, constFn_mem_FP _, fun _ => rfl⟩
  have initial : ExchangeTree.Writer.W input (fun x => setBitsSC (Finset.univ : Finset (Fin x.I.n))) := by
    refine (ExchangeTree.Writer.W.table n (fun x (_ : Fin x.I.n) => [true])
      ⟨_, constFn_mem_FP _, fun _ => rfl⟩).congr fun x => ?_
    simp [setBitsSC]
  have userState := wordPair (wordTriple req free initial) T
  have atZero := wordTriple userState free
    (show ExchangeTree.Writer.W input (fun _ => natBits 1) from ⟨_, constFn_mem_FP _, fun _ => rfl⟩)
  have ticks : N input (fun x => 4*roundsLog x.I.n) := by
    obtain ⟨f, f_fp, exactF⟩ := n
    refine ⟨_, (UnaryFn.const 4).mul ((UnaryFn.const 2).clog ((UnaryFn.const 2).mul f_fp)),
      fun x => ?_⟩
    change 4 * Nat.clog 2 (2 * f (targetDataWord x)) = _
    rw [exactF x]
    change 4 * Nat.clog 2 (2*x.I.n) = 4 * roundsLog x.I.n
    rw [roundsLog_eq]
  exact ((wordPair ticks.bits atZero).pull Subtype.val (ExchangeTree.Writer.W.self _)).congr fun x => by
    rfl

end StartWriter



section Covering

open ExchangeTree.Writer

private def cutoff (x : TargetData) : ℚ :=
  x.target / (lossSC x.I.n x.h : ℚ)

private def matrix (x : TargetData) : Fin x.I.m → Fin x.I.m → ℚ :=
  singletonMatrix x.I (cutoff x)

private def allocate (x : TargetData) (σ : Equiv.Perm (Fin x.I.m)) : SMAlloc x.I :=
  fun j => let i := σ.symm j; if h : i.val < x.I.n then some ⟨i.val,h⟩ else none

private theorem covering_score (x : TargetData) (enough : x.I.n ≤ x.I.m) (σ : Equiv.Perm (Fin x.I.m))
    (supports : ∀ i, 0 < matrix x i (σ i)) : cutoff x ≤ smScore x.I (allocate x σ) := by
  apply (le_smScore_iff _ _ _).mpr
  intro i
  let row := Fin.castLE enough i
  let g := σ row
  have reward : cutoff x ≤ x.I.v i {g} := by
    have positive := supports row
    have rowIn : row.val < x.I.n := i.isLt
    have agent : (⟨row.val, rowIn⟩ : Fin x.I.n) = i := rfl
    change 0 < (if within : row.val < x.I.n then
      if cutoff x ≤ x.I.v ⟨row.val, within⟩ {g} then (1 : ℚ) else 0 else 1) at positive
    rw [dite_eq_left rowIn, agent] at positive
    by_contra! zero
    simp only [ite_eq_right zero.not_ge, lt_irrefl] at positive
  have owned : allocate x σ g = some i := by
    simp [allocate, g, row, i.isLt]
  have contained : ({g} : Finset (Fin x.I.m)) ⊆ smBundle x.I (allocate x σ) i :=
    Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,owned⟩)
  exact reward.trans ((x.I.valuation i).monotone contained)

private theorem validCover_exists (x : TargetData) (large : x.I.m ≤ lossSC x.I.n x.h)
    (attained : x.target ≤ smOpt x.I) :
    x.I.n ≤ x.I.m ∧ (∃ σ : Equiv.Perm (Fin x.I.m), ∀ i, 0 < matrix x i (σ i)) := by
  obtain ⟨a, covered, _⟩ := matchingOnly x.I x.h x.target x.positive x.depth large attained
  choose g owns val using covered
  let assignment : Fin x.I.n ↪ Fin x.I.m := ⟨g, fun i j same => by
    have h := owns i
    rw [same] at h
    exact Option.some.inj (h.symm.trans (owns j))⟩
  have fits : x.I.n ≤ x.I.m := by simpa using Fintype.card_le_of_embedding assignment
  exact ⟨fits, (singletonMatrix_cover x.I (cutoff x) fits).mpr ⟨assignment, val⟩⟩

private theorem coverMatrixReader : ExchangeTree.Writer.W targetDataWord (fun x =>
    pack [natBits x.I.m, tab (fun i => tab (fun j => ratBits (matrix x i j)))]) := by
  obtain ⟨n, m, _, target⟩ := targetReaders
  have raw : ExchangeTree.Writer.W targetDataWord (fun x => singletonTable x.I) :=
    (singletonTableReader.field (N.const 2)).congr fun x => by simp [singletonData, fieldAt_pack]
  have number : Q targetDataWord cutoff :=
    (target.mul lossReader.rat.inv).congr fun x => by simp [cutoff, div_eq_mul_inv]
  exact singletonMatrixReader TargetData.I n m raw number

private theorem allocationReader {α : Type} {input : α → Word}
    (x : α → TargetData) (σ : ∀ a, Equiv.Perm (Fin (x a).I.m))
    (agents : N input (fun a => (x a).I.n)) (goods : N input (fun a => (x a).I.m))
    (permutation : ExchangeTree.Writer.W input (fun a => tab (fun row => natBits (σ a row).val))) :
    ExchangeTree.Writer.W input (fun a => smOut (x a).I (allocate (x a) (σ a))) := by
  let m (a : α) := (x a).I.m
  let columns := ask input m
  let rowsPerCol (c : Index m) := m c.1
  let rows := ask columns rowsPerCol
  have outerCol := ask_outer input m
  have outerRow := ask_outer columns rowsPerCol
  have rowSize : N columns rowsPerCol := goods.pull Sigma.fst outerCol
  have matrixWidth := rowSize.pull Sigma.fst outerRow
  have rowNumber := ask_inner columns rowsPerCol
  have columnNumber := (ask_inner input m).pull Sigma.fst outerRow
  have perm := (permutation.pull Sigma.fst outerCol).pull Sigma.fst outerRow
  have entry : N rows (fun r => (σ r.1.1 r.2).val) := by
    refine ((perm.field rowNumber).decode matrixWidth).congr fun r => ?_
    rw [fieldAt_tab]
    exact cappedNat_bits (σ r.1.1 r.2).isLt.le
  let chooseRow (c : Index m) : Fin (rowsPerCol c) := (σ c.1).symm c.2
  let selects (c : Index m) (r : Fin (rowsPerCol c)) : Prop := σ c.1 r = c.2
  have test : P rows (fun r => selects r.1 r.2) :=
    (entry.eq columnNumber).congr fun _ => ⟨Fin.ext, congrArg Fin.val⟩
  have matchValue : N columns (fun c => (chooseRow c).val) :=
    rowSize.first selects test chooseRow (fun _ => Equiv.apply_symm_apply _ _)
      (fun c j good => by
        have same := (Equiv.symm_apply_eq _).mpr good.symm
        have eq : chooseRow c = j := same
        rw [eq])
  have agentCount := agents.pull Sigma.fst outerCol
  have token : N columns (fun c =>
      if (chooseRow c).val < (x c.1).I.n then (chooseRow c).val + 1 else 0) :=
    (matchValue.lt agentCount).selectNat (matchValue.add (N.const 1)) (N.const 0)
  have assignments : ExchangeTree.Writer.W columns (fun c =>
      natBits ((allocate (x c.1) (σ c.1) c.2).elim 0 fun i => i.val + 1)) := by
    refine token.bits.congr fun c => ?_
    by_cases h : (chooseRow c).val < (x c.1).I.n
    · simp [allocate, chooseRow, h]
    · simp [allocate, chooseRow, h]
  exact ExchangeTree.Writer.W.table goods _ assignments

private theorem coveringReader :
    ∃ selection : ∀ x : TargetData, Option (SMAlloc x.I),
      ExchangeTree.Writer.W targetDataWord (fun x => targetReply x.I (selection x)) ∧
      ∀ x, x.I.m ≤ lossSC x.I.n x.h → targetGuarantee x.I x.h x.target (selection x) := by
  obtain ⟨solver, fp, spec⟩ := perfectMatchingReply_fp
  choose answer rejects accepts computes using fun x : TargetData => spec x.I.m (matrix x)
  let emitted (x : TargetData) := (answer x).elim (pack [[false]])
    (fun σ => pack [[true], tab (fun i => natBits (σ i).val)])
  have response : ExchangeTree.Writer.W targetDataWord emitted := by
    obtain ⟨build, buildFp, exactBuild⟩ := coverMatrixReader
    refine ⟨solver ∘ build, mem_FP_comp buildFp fp, fun x => ?_⟩
    simpa only [Function.comp_apply, exactBuild x, emitted] using computes x
  obtain ⟨n, m, _, _⟩ := targetReaders
  let good (x : TargetData) := x.I.n ≤ x.I.m ∧ ∃ σ, answer x = some σ
  have enough : P targetDataWord (fun x => x.I.n ≤ x.I.m) :=
    (m.lt n).not.congr fun _ => not_lt
  have real : P targetDataWord (fun x => ∃ σ, answer x = some σ) := by
    refine ((response.field (N.const 0)).bit).congr fun x => ?_
    cases h : answer x <;> simp [emitted, h, fieldAt_pack]
  let yes := {x : TargetData // good x}
  let witness (x : yes) : Equiv.Perm (Fin x.val.I.m) := Classical.choose x.property.2
  have perm : ExchangeTree.Writer.W (fun x : yes => targetDataWord x.val)
      (fun x => tab fun i => natBits (witness x i).val) :=
    ((response.pull Subtype.val (ExchangeTree.Writer.W.self _)).field (N.const 1)).congr
      fun x => by
        have selected : answer x.val = some (witness x) := Classical.choose_spec x.property.2
        change fieldAt (emitted x.val) 1 = _
        simp only [emitted, selected, Option.elim_some, fieldAt_pack, List.length_cons, List.length_nil,
          Nat.reduceAdd, Nat.lt_succ_self, List.getElem_cons_succ, List.getElem_cons_zero]
  let selection (x : TargetData) :=
    if h : good x then some (allocate x (witness ⟨x,h⟩)) else none
  have output : ExchangeTree.Writer.W targetDataWord (fun x => targetReply x.I (selection x)) := by
    apply SantaClaus.Estimate.word_cases (enough.and real)
    · have nY := n.pull Subtype.val (ExchangeTree.Writer.W.self (fun x : yes => targetDataWord x.val))
      have mY := m.pull Subtype.val (ExchangeTree.Writer.W.self (fun x : yes => targetDataWord x.val))
      have allocation := allocationReader (fun x : yes => x.val) witness nY mY perm
      have flag : ExchangeTree.Writer.W (fun x : yes => targetDataWord x.val) (fun _ => [true]) :=
        ⟨_, constFn_mem_FP _, fun _ => rfl⟩
      exact (wordPair flag allocation).congr fun x => by
        simp only [selection, dite_eq_left x.property, targetReply]
        rfl
    · refine ⟨_, constFn_mem_FP (pack [[false]]), fun x => ?_⟩
      have bad : ¬good x.val := x.property
      simp only [selection, dite_eq_right bad, targetReply]
  refine ⟨selection, output, fun x bound => ?_⟩
  unfold selection
  by_cases yes : good x
  · rw [dite_eq_left yes]
    exact covering_score x yes.1 (witness ⟨x,yes⟩)
      (accepts x _ (Classical.choose_spec yes.2))
  · rw [dite_eq_right yes]
    apply lt_of_not_ge
    intro attained
    obtain ⟨fits, perm⟩ := validCover_exists x bound attained
    apply yes
    refine ⟨fits, ?_⟩
    cases eq : answer x with
    | none => exact ((rejects x).mp eq perm).elim
    | some σ => exact ⟨σ, rfl⟩

end Covering



section QueryAndDispatch

open ExchangeTree.Writer

private def targetGatherScale : Scale TargetData where
  bound x := (x.I.n : ℝ) + x.I.m + x.I.B + (targetInput x.I x.h x.target).length + 1
  one x := by
    linarith [Nat.cast_nonneg (α := ℝ) x.I.n, Nat.cast_nonneg (α := ℝ) x.I.m,
      Nat.cast_nonneg (α := ℝ) x.I.B, Nat.cast_nonneg (α := ℝ) (targetInput x.I x.h x.target).length]

private theorem gatherSingletons :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ x : TargetData,
      StageRuns P x.I (targetInput x.I x.h x.target) (targetDataWord x)
        (x.I.n * x.I.m) ((C : ℝ) * targetGatherScale.bound x ^ d) := by
  let header (x : TargetData) := pack [natBits x.I.n, natBits x.I.m]
  let inWord (x : TargetData) := targetInput x.I x.h x.target
  let prep (w : Word) := pack [w,pack [fieldAt w 0,fieldAt w 1]]
  have prepFp : prep ∈ FP := packTwo_fp id_mem_FP (packTwo_fp
    (fieldAt_fp id_mem_FP (UnaryFn.const 0)) (fieldAt_fp id_mem_FP (UnaryFn.const 1)))
  obtain ⟨Prep, A, a, before⟩ := OracleProgram.implementPure prepFp
  obtain ⟨Query, B, b, requested⟩ := querySingletonTable
  obtain ⟨Carry, D, d, carry⟩ := OracleProgram.retain Query
  obtain ⟨P, E, e, sequence⟩ := OracleProgram.seq Prep Carry
  let rawTime (x : TargetData) := wordBudget B b x.I.n x.I.m x.I.B (header x).length
  let prepTime (x : TargetData) := (A : ℝ) * ((inWord x).length+1 : ℝ)^a
  let carryTime (x : TargetData) := (D : ℝ) *
    (rawTime x + (inWord x).length + (header x).length + 1)^d
  let totalTime (x : TargetData) := (E : ℝ) * (prepTime x + carryTime x + 1)^e
  have headerLe (x : TargetData) : (header x).length ≤ (inWord x).length := by
    simp [header, inWord, targetInput, pack, frame]
  have wordCost : targetGatherScale.Small (fun x => ((inWord x).length : ℝ)) :=
    targetGatherScale.self.mono fun x => by
      dsimp [targetGatherScale]
      linarith [Nat.cast_nonneg (α := ℝ) x.I.n, Nat.cast_nonneg (α := ℝ) x.I.m,
        Nat.cast_nonneg (α := ℝ) x.I.B]
  have headerCost : targetGatherScale.Small (fun x => ((header x).length : ℝ)) :=
    wordCost.mono fun x => by exact_mod_cast headerLe x
  have queryCost : targetGatherScale.Small rawTime := by
    refine ⟨B,b,fun x => ?_⟩
    unfold rawTime wordBudget
    have bound : ((header x).length : ℝ) ≤ (inWord x).length := by exact_mod_cast headerLe x
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    dsimp [targetGatherScale, inWord] at *
    linarith
  have prepCost : targetGatherScale.Small prepTime := wordCost.poly (fun _ => by positivity) A a
  have carryCost : targetGatherScale.Small carryTime :=
    ((queryCost.add wordCost).add headerCost).poly
      (fun _ => by unfold rawTime wordBudget; positivity) D d
  have totalCost : targetGatherScale.Small totalTime := (prepCost.add carryCost).poly
    (fun _ => by unfold prepTime carryTime rawTime wordBudget; positivity) E e
  obtain ⟨K,k,bound⟩ := totalCost
  refine ⟨P,K,k,fun x => ?_⟩
  obtain ⟨q, queriesBound, fetch⟩ := requested x.I
  have prepared := before (valueOracle x.I) (inWord x)
  have data : prep (inWord x) = pack [inWord x,header x] := by
    simp [prep, inWord, header, targetInput, fieldAt_pack]
  rw [data] at prepared
  have answer := carry (valueOracle x.I) (inWord x) (header x) (singletonData x.I) q (rawTime x) fetch
  have run := sequence (valueOracle x.I) (inWord x) (pack [inWord x,header x]) (targetDataWord x)
    0 q (prepTime x) (carryTime x) prepared answer
  exact ⟨q, queriesBound, by simpa only [totalTime, Nat.zero_add] using run.mono (bound x)⟩

private def selectorInput (x : TargetData) : Word :=
  if small : lossSC x.I.n x.h < x.I.m then
    let p := exchangeStart ⟨x,small⟩
    branchInput true (oracleLoopInput (remaining p.val)
      (iterationWord p.val (fun _ => none) 0))
  else branchInput false (targetDataWord x)

private theorem dispatchReader :
    ExchangeTree.Writer.W targetDataWord selectorInput := by
  obtain ⟨_, m, _, _⟩ := targetReaders
  have test := lossReader.lt m
  apply SantaClaus.Estimate.word_cases test
  · have tag : ExchangeTree.Writer.W
        (fun x : {x : TargetData // lossSC x.I.n x.h < x.I.m} => targetDataWord x.val)
        (fun _ => [true]) := ⟨_, constFn_mem_FP _, fun _ => rfl⟩
    exact (wordPair tag startStateReader).congr fun x => by
      simp [selectorInput, x.property, branchInput]
  · have tag : ExchangeTree.Writer.W
        (fun x : {x : TargetData // ¬lossSC x.I.n x.h < x.I.m} => targetDataWord x.val)
        (fun _ => [false]) := ⟨_, constFn_mem_FP _, fun _ => rfl⟩
    exact (wordPair tag (ExchangeTree.Writer.W.self _)).congr fun x => by
      simp [selectorInput, x.property, branchInput]

end QueryAndDispatch



section ManyTarget

private def queryBase (x : TargetData) : ℕ := x.I.n ^ x.h * (x.I.m + 1)
private def timeBase (x : TargetData) : ℕ :=
  x.I.n ^ x.h * (x.I.m + x.I.B + (targetInput x.I x.h x.target).length + 1)

private theorem pow_ge_n (x : TargetData) : x.I.n ≤ x.I.n ^ x.h :=
  Nat.le_self_pow (Nat.ne_of_gt x.depth.1) x.I.n

private theorem queryBase_pos (x : TargetData) : 1 ≤ queryBase x := by
  have hn := (Nat.one_le_iff_ne_zero.mpr x.I.hn.ne').trans (pow_ge_n x)
  unfold queryBase
  exact one_le_mul_of_one_le_of_one_le hn (by omega)

private theorem queryBase_le_time (x : TargetData) : queryBase x ≤ timeBase x :=
  Nat.mul_le_mul_left _ (by omega)

private def solveScale : Scale TargetData where
  bound x := timeBase x
  one x := by exact_mod_cast (queryBase_pos x).trans (queryBase_le_time x)

private theorem solveScale_n (x : TargetData) : (x.I.n : ℝ) ≤ solveScale.bound x := by
  have bound : x.I.n ≤ timeBase x := (pow_ge_n x).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  change (x.I.n : ℝ) ≤ (timeBase x : ℝ)
  exact_mod_cast bound

private theorem solveScale_tail (x : TargetData) :
    ((x.I.m + x.I.B + (targetInput x.I x.h x.target).length + 1 : ℕ) : ℝ) ≤ solveScale.bound x := by
  have hn : 0 < x.I.n ^ x.h := Nat.pow_pos x.I.hn
  change ((x.I.m + x.I.B + (targetInput x.I x.h x.target).length + 1 : ℕ) : ℝ) ≤
    (timeBase x : ℝ)
  exact_mod_cast (Nat.le_mul_of_pos_left
    (x.I.m + x.I.B + (targetInput x.I x.h x.target).length + 1) hn)

private theorem gatherScale_le (x : TargetData) :
    targetGatherScale.bound x ≤ 2 * solveScale.bound x := by
  have tail := solveScale_tail x
  push_cast at tail
  dsimp [targetGatherScale]
  linarith [solveScale_n x]

private theorem targetLen_le (x : TargetData) :
    (ratBits x.target).length ≤ (targetInput x.I x.h x.target).length := by
  simp [targetInput, pack, frame]
  omega

private theorem roundLengthCost : solveScale.Small (fun x =>
    (4096 * (x.I.n + x.I.m + x.I.B + (ratBits x.target).length + 1) ^ 3 : ℕ)) := by
  let L := solveScale
  have size : L.Small (fun x =>
      ((x.I.n + x.I.m + x.I.B + (ratBits x.target).length + 1 : ℕ) : ℝ)) := by
    refine (L.self.add L.self).mono fun x => ?_
    have ht := (show ((ratBits x.target).length : ℝ) ≤ (targetInput x.I x.h x.target).length
      by exact_mod_cast targetLen_le x)
    have tail := solveScale_tail x
    push_cast at tail ⊢
    linarith [solveScale_n x]
  simpa only [Nat.cast_mul, Nat.cast_pow] using (L.const 4096).mul
    (size.pow (fun _ => by positivity) 3) (fun _ => by positivity) (fun _ => by positivity)

private theorem query_growth (C d : ℕ) (x : TargetData) :
    x.I.n * x.I.m + (4*roundsLog x.I.n) * (C * (queryBase x+1)^d) ≤
      (1 + 4*C*2^d) * queryBase x^(d+1) := by
  let Q := queryBase x
  have pos := queryBase_pos x
  have nQ : x.I.n ≤ Q := (pow_ge_n x).trans (Nat.le_mul_of_pos_right _ (by omega))
  have since : x.I.n*x.I.m ≤ Q := Nat.mul_le_mul (pow_ge_n x) (Nat.le_succ _)
  have logQ := (roundsLog_le_agents x.agents).trans nQ
  have stage : (Q+1)^d ≤ (2*Q)^d := Nat.pow_le_pow_left (by omega) _
  have first : x.I.n*x.I.m ≤ Q^(d+1) :=
    since.trans (by simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < Q)
      (show 1 ≤ d+1 by omega)))
  have later : (4*roundsLog x.I.n) * (C * (Q+1)^d) ≤ 4*C*2^d*Q^(d+1) := by
    calc
      _ ≤ (4*Q) * (C * (2*Q)^d) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ logQ) (Nat.mul_le_mul_left _ stage)
      _ = _ := by rw [mul_pow, pow_succ]; ring
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add first later

/-- Both multi-agent branches of the public target solver from a supplied
reviewed round implementation. -/
theorem solveMany (Round : OracleProgram) (C d : ℕ) (stage : RoundStage Round C d) :
    ∃ (P : OracleProgram) (K k : ℕ), ∀ x : TargetData,
      ∃ answer : Option (SMAlloc x.I),
        targetGuarantee x.I x.h x.target answer ∧
        StageRuns P x.I (targetInput x.I x.h x.target) (targetReply x.I answer)
          (K * queryBase x ^ k) ((K : ℝ) * solveScale.bound x ^ k) := by
  obtain ⟨Gather, G, g, gather⟩ := gatherSingletons
  obtain ⟨Start, fmt, fmtExact⟩ := dispatchReader
  obtain ⟨Select, A, a, hSelect⟩ := runs_of_fp fmt
  obtain ⟨loop, K, k, B, b, performRounds⟩ := runIterationFromZero Round C d stage
  obtain ⟨decide, decision, safe⟩ := coveringReader
  obtain ⟨finish, finishFp, finishExact⟩ := decision
  obtain ⟨Cover, D, e, cover⟩ := OracleProgram.implementPure finishFp
  obtain ⟨Branch, E, e', runBranch⟩ := OracleProgram.branch Select loop Cover
  obtain ⟨Solve, F, f, sequence⟩ := OracleProgram.seq Gather Branch
  let gatherTime (x : TargetData) : ℝ := G * targetGatherScale.bound x ^ g
  let selectTime (x : TargetData) : ℝ := A * ((targetDataWord x).length + 1 : ℝ)^a
  let coverTime (x : TargetData) : ℝ := D * ((targetDataWord x).length + 1 : ℝ)^e
  let cap (x : TargetData) : ℝ := (4096 * (x.I.n + x.I.m + x.I.B + (ratBits x.target).length + 1)^3 : ℕ)
  let traceTime (x : TargetData) : ℝ := (C : ℝ) * ((queryBase x : ℝ) + 1)^d *
    ((x.I.B : ℝ) + cap x + 1)^d
  let stepTime (x : TargetData) : ℝ := K * (traceTime x + cap x + 1)^k
  let loopTime (x : TargetData) : ℝ := B * ((4*roundsLog x.I.n : ℕ) * stepTime x + selectTime x + 1)^b
  let chooseTime (x : TargetData) := if lossSC x.I.n x.h < x.I.m then loopTime x else coverTime x
  let branchTime (x : TargetData) : ℝ := E * (selectTime x + chooseTime x + 1)^e'
  let time (x : TargetData) : ℝ := F * (gatherTime x + branchTime x + 1)^f
  let AScale := solveScale
  have gatherSmall : AScale.Small gatherTime := by
    refine ⟨G * 2^g,g,fun x => ?_⟩
    push_cast
    have pos : 0 ≤ targetGatherScale.bound x := (by norm_num : (0 : ℝ) ≤ 1).trans (targetGatherScale.one x)
    calc
      _ ≤ (G : ℝ) * (2 * AScale.bound x)^g :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos (gatherScale_le x) _) (by positivity)
      _ = _ := by rw [mul_pow, mul_assoc]
  have dataSmall : AScale.Small (fun x => ((targetDataWord x).length : ℝ)) :=
    gatherSmall.mono fun x => by
      obtain ⟨q, _, calls, t, trace, _, ht⟩ := gather x
      exact (show ((targetDataWord x).length : ℝ) ≤ t by exact_mod_cast traceOutputLength trace).trans ht
  have selectSmall : AScale.Small selectTime := dataSmall.poly (fun _ => by positivity) A a
  have coverSmall : AScale.Small coverTime := dataSmall.poly (fun _ => by positivity) D e
  have capSmall : AScale.Small cap := roundLengthCost
  have querySmall : AScale.Small (fun x => (queryBase x : ℝ)) :=
    AScale.self.mono fun x => by
      change (queryBase x : ℝ) ≤ (timeBase x : ℝ)
      exact_mod_cast queryBase_le_time x
  have precSmall : AScale.Small (fun x => (x.I.B : ℝ)) :=
    AScale.self.mono fun x => by
      have tail := solveScale_tail x
      push_cast at tail
      linarith [Nat.cast_nonneg (α := ℝ) x.I.m,
        Nat.cast_nonneg (α := ℝ) (targetInput x.I x.h x.target).length]
  have ticksSmall : AScale.Small (fun x => ((4 * roundsLog x.I.n : ℕ) : ℝ)) :=
    ((AScale.const 4).mul AScale.self (fun _ => by positivity)
      (fun x => (by norm_num : (0 : ℝ) ≤ 1).trans (AScale.one x))).mono fun x => by
        push_cast
        exact mul_le_mul_of_nonneg_left ((show (roundsLog x.I.n : ℝ) ≤ x.I.n by
          exact_mod_cast roundsLog_le_agents x.agents).trans (solveScale_n x)) (by positivity)
  have traceSmall : AScale.Small traceTime := by
    simpa only [traceTime, Nat.cast_one, one_mul] using
      (querySmall.poly (fun _ => by positivity) C d).mul
        ((precSmall.add capSmall).poly (fun _ => by unfold cap; positivity) 1 d)
        (fun _ => by positivity) (fun _ => by unfold cap; positivity)
  have stepSmall : AScale.Small stepTime := (traceSmall.add capSmall).poly
    (fun _ => by unfold traceTime cap; positivity) K k
  have repetition := ticksSmall.mul stepSmall (fun _ => by positivity)
    (fun _ => by unfold stepTime traceTime cap; positivity)
  have loopSmall : AScale.Small loopTime := (repetition.add selectSmall).poly
    (fun _ => by unfold stepTime traceTime cap selectTime; positivity) B b
  have chooseSmall : AScale.Small chooseTime := (loopSmall.add coverSmall).mono fun x => by
    unfold chooseTime
    split
    · exact le_add_of_nonneg_right (by unfold coverTime; positivity)
    · exact le_add_of_nonneg_left (by unfold loopTime stepTime traceTime cap selectTime; positivity)
  have branchSmall : AScale.Small branchTime := (selectSmall.add chooseSmall).poly
    (fun x => by unfold chooseTime; split <;>
      (dsimp [selectTime, coverTime, loopTime, stepTime, traceTime, cap]; positivity)) E e'
  have totalSmall : AScale.Small time := (gatherSmall.add branchSmall).poly
    (fun x => by unfold branchTime chooseTime; split <;>
      (dsimp [gatherTime, selectTime, coverTime, loopTime, stepTime, traceTime, cap];
        have := targetGatherScale.one x; positivity)) F f
  obtain ⟨J,j,fullBound⟩ := totalSmall
  let answerC := J + (1+4*C*2^d)
  let answerD := j + d+1
  refine ⟨Solve,answerC,answerD,fun x => ?_⟩
  obtain ⟨q₀, qGather, gathered⟩ := gather x
  have selected : Runs Select (targetDataWord x) (selectorInput x) (selectTime x) := by
    rw [← fmtExact x]
    exact hSelect (targetDataWord x)
  have selectorLen : ((selectorInput x).length : ℝ) ≤ selectTime x := selected.length_le
  have branchResult : ∃ choice : Option (SMAlloc x.I), ∃ q₁,
      targetGuarantee x.I x.h x.target choice ∧
      q₁ ≤ (4*roundsLog x.I.n) * (C * (queryBase x+1)^d) ∧
      OracleRuns Branch (valueOracle x.I) (targetDataWord x) (targetReply x.I choice) q₁
        (branchTime x) := by
    by_cases strict : lossSC x.I.n x.h < x.I.m
    · let p := exchangeStart ⟨x,strict⟩
      let input := oracleLoopInput (remaining p.val) (iterationWord p.val (fun _ => none) 0)
      have begin := beginSearch_invariant x.I x.h x.target x.agents x.depth x.positive strict
      obtain ⟨choice, good, q, qbound, trace⟩ := performRounds p (fun _ => none) begin
      have head : selectorInput x = branchInput true input := by simp [selectorInput, strict, p, input]
      have size : (input.length : ℝ) ≤ selectTime x := by
        have le : input.length ≤ (selectorInput x).length := by
          rw [head, branchInput]
          simp [pack, frame]
          omega
        exact (show (input.length : ℝ) ≤ (selectorInput x).length by exact_mod_cast le).trans selectorLen
      have trace' : OracleRuns loop (valueOracle p.val.rawInstance) input
          (targetReply p.val.rawInstance choice) q (loopTime x) := by
        apply trace.mono
        have sameCap : ((remaining p.val : ℕ) : ℝ) * bodyTime C d K k p.val =
            ((4*roundsLog x.I.n : ℕ) : ℝ) * stepTime x := by
          simp only [p, exchangeStart, beginSearch, remaining, bodyTime, timeCap, wordCap,
            stageScale, stepTime, traceTime, cap, queryBase, Nat.cast_add, Nat.cast_one]
          rfl
        unfold loopTime
        rw [sameCap]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold stepTime traceTime cap; positivity)
          (by linarith only [size]) _) (by positivity)
      have startRun : Runs Select (targetDataWord x) (branchInput true input) (selectTime x) := head ▸ selected
      have step := runBranch (valueOracle p.val.rawInstance) (targetDataWord x) input
        (targetReply p.val.rawInstance choice) true q (selectTime x) (loopTime x) startRun trace'
      change q ≤ _ at qbound
      change targetGuarantee p.val.rawInstance x.h x.target choice at good
      have raw : p.val.rawInstance = x.I := beginSearch_raw x.I x.h x.target x.agents x.depth x.positive strict
      rw [show valueOracle p.val.rawInstance = valueOracle x.I from congrArg valueOracle raw] at step
      change OracleRuns Branch (valueOracle x.I) (targetDataWord x) (targetReply x.I choice) q
        ((E : ℝ) * (selectTime x + loopTime x + 1) ^ e') at step
      exact ⟨choice,q,good,qbound,by simpa only [branchTime, chooseTime, ite_eq_left strict] using step⟩
    · have head : selectorInput x = branchInput false (targetDataWord x) := by
        simp [selectorInput, strict]
      have startRun : Runs Select (targetDataWord x) (branchInput false (targetDataWord x)) (selectTime x) :=
        head ▸ selected
      have step : OracleRuns Cover (valueOracle x.I) (targetDataWord x)
          (targetReply x.I (decide x)) 0 (coverTime x) := by
        simpa only [coverTime, finishExact x] using cover (valueOracle x.I) (targetDataWord x)
      exact ⟨decide x,0,safe x (le_of_not_gt strict),Nat.zero_le _,by
        simpa only [branchTime, chooseTime, ite_eq_right strict] using
          runBranch (valueOracle x.I) (targetDataWord x) (targetDataWord x)
            (targetReply x.I (decide x)) false 0 (selectTime x) (coverTime x) startRun step⟩
  obtain ⟨choice,q₁,good,qstep,branched⟩ := branchResult
  have run := sequence (valueOracle x.I) (targetInput x.I x.h x.target) (targetDataWord x)
    (targetReply x.I choice) q₀ q₁ (gatherTime x) (branchTime x) gathered branched
  refine ⟨choice,good,q₀+q₁,?_,run.mono ?_⟩
  · have used := (Nat.add_le_add qGather qstep).trans (query_growth C d x)
    have hk : d+1 ≤ answerD := by dsimp [answerD]; omega
    have hC : 1+4*C*2^d ≤ answerC := by dsimp [answerC]; omega
    exact used.trans (Nat.mul_le_mul hC (Nat.pow_le_pow_right (by
      have h := queryBase_pos x; omega) hk))
  · apply (fullBound x).trans
    have hC : (J : ℝ) ≤ answerC := by exact_mod_cast (show J ≤ answerC by dsimp [answerC]; omega)
    have hD : j ≤ answerD := by dsimp [answerD]; omega
    exact mul_le_mul hC (pow_le_pow_right₀ (AScale.one x) hD) (by
      exact pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (AScale.one x)) _) (by positivity)

end ManyTarget


section Solo

private structure SoloTrial where
  I : SMInst
  h : ℕ
  target : ℚ
  one : I.n = 1
  positive : 0 < target

private def allGoods (I : SMInst) : SMAlloc I := fun _ => some ⟨0,I.hn⟩

private theorem solo_opt (x : SoloTrial) : smScore x.I (allGoods x.I) = smOpt x.I := by
  obtain ⟨a, equality⟩ := smOpt_attained x.I
  apply le_antisymm (smScore_le_smOpt x.I _)
  rw [← equality, le_smScore_iff]
  intro i
  have only : i = ⟨0,x.I.hn⟩ := Fin.ext (by have := x.one; omega)
  have bundle : smBundle x.I (allGoods x.I) i = Finset.univ := by
    unfold smBundle
    ext g
    simp [allGoods, only]
  rw [bundle]
  exact (smScore_le x.I a i).trans ((x.I.valuation i).monotone (Finset.subset_univ _))

private def soloInput (x : SoloTrial) := targetInput x.I x.h x.target

private def soloScale : Scale SoloTrial where
  bound x := (x.I.m : ℝ) + x.I.B + (soloInput x).length + 1
  one x := by
    linarith [Nat.cast_nonneg (α := ℝ) x.I.m, Nat.cast_nonneg (α := ℝ) x.I.B,
      Nat.cast_nonneg (α := ℝ) (soloInput x).length]

private theorem iterationPrefixFields (x y : Word) :
    frameBody (frame x ++ y) = x ∧ frameRest (frame x ++ y) = y := by
  have size : frameSize (frame x ++ y) = x.length := by
    unfold frameSize frame
    rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
    simp
  unfold frameBody frameRest
  rw [size, frame, List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
  simp

private def soloDraft (w : Word) : Word :=
  let put := emit (fun v => (frameRest v).length) (fun _ => frame (natBits 1)) w
  let source := frameBody w
  pack [pack [fieldAt source 3, put], pack [fieldAt source 0, fieldAt source 1, put]]

private theorem soloDraft_fp : soloDraft ∈ FP := by
  have alloc : (fun w => emit (fun v => (frameRest v).length) (fun _ => frame (natBits 1)) w) ∈ FP :=
    emit_fp (UnaryFn.length frameRest_fp) (constFn_mem_FP _)
  exact packTwo_fp (packTwo_fp (fieldAt_fp frameBody_fp (UnaryFn.const 3)) alloc)
    (packThree_fp (fieldAt_fp frameBody_fp (UnaryFn.const 0))
      (fieldAt_fp frameBody_fp (UnaryFn.const 1)) alloc)

private def soloCarry (x : SoloTrial) := pack [ratBits x.target,smOut x.I (allGoods x.I)]
private def soloVerify (x : SoloTrial) := pack [natBits x.I.n,natBits x.I.m,smOut x.I (allGoods x.I)]
private def soloRequest (x : SoloTrial) := pack [soloCarry x, soloVerify x]

private theorem soloDraft_exact (x : SoloTrial) :
    soloDraft (frame (soloInput x) ++ List.replicate x.I.m true) = soloRequest x := by
  let w := frame (soloInput x) ++ List.replicate x.I.m true
  have body : frameBody w = soloInput x := (iterationPrefixFields _ _).1
  have rest : frameRest w = List.replicate x.I.m true := (iterationPrefixFields _ _).2
  have format : emit (fun v => (frameRest v).length) (fun _ => frame (natBits 1)) w =
      smOut x.I (allGoods x.I) := by
    exact emit_frames _ _ w (fun _ : Fin x.I.m => natBits 1) (by rw [rest, List.length_replicate])
      (fun _ => rfl)
  change soloDraft w = soloRequest x
  simp [soloDraft, soloRequest, soloCarry, soloVerify, soloInput, body, targetInput,
    format, fieldAt_pack]

private theorem iterationNatBitsLength (m : ℕ) : (natBits m).length ≤ m := by
  rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem soloSelector :
    ∃ (M : Machine) (C d : ℕ), ∀ x : SoloTrial,
      Runs M (soloInput x) (branchInput false (soloRequest x))
        ((C : ℝ) * soloScale.bound x ^ d) := by
  have startSpace : soloScale.Small (fun x => ((soloInput x).length : ℝ)) :=
    soloScale.self.mono fun x => by
      dsimp [soloScale]
      linarith [Nat.cast_nonneg (α := ℝ) x.I.m, Nat.cast_nonneg (α := ℝ) x.I.B]
  have items : soloScale.Small (fun x => (x.I.m : ℝ)) :=
    soloScale.self.mono fun x => by
      dsimp [soloScale]
      linarith [Nat.cast_nonneg (α := ℝ) x.I.B, Nat.cast_nonneg (α := ℝ) (soloInput x).length]
  have decode : soloScale.Call soloInput (fun x => natBits x.I.m) :=
    Scale.fp startSpace (fieldAt_fp id_mem_FP (UnaryFn.const 1))
      (fun x => by simp [soloInput, targetInput, fieldAt_pack])
  have numeral : soloScale.Call (fun x => natBits x.I.m) (fun x => List.replicate x.I.m true) := by
    refine ⟨decodeUnary, (fun x => 9*(x.I.m : ℝ)+3), ?_, ?_⟩
    · exact ((soloScale.const 9).mul items (fun _ => by positivity) (fun _ => by positivity)).add
        (soloScale.const 3) |>.mono fun _ => by norm_num
    · intro x
      have le : ((natBits x.I.m).length : ℝ) ≤ x.I.m := by exact_mod_cast iterationNatBitsLength x.I.m
      exact (decodeUnary_bits x.I.m).mono (by linarith)
  have carried := (decode.trans numeral).retain startSpace
  have flagFp : (fun w => branchInput false (soloDraft w)) ∈ FP :=
    packTwo_fp (constFn_mem_FP [false]) soloDraft_fp
  exact (carried.map flagFp fun x => congrArg (branchInput false) (soloDraft_exact x)).time

private def soloSelected (x : SoloTrial) : Option (SMAlloc x.I) :=
  if x.target ≤ smScore x.I (allGoods x.I) then some (allGoods x.I) else none

private theorem soloCorrect (x : SoloTrial) : targetGuarantee x.I x.h x.target (soloSelected x) := by
  unfold soloSelected
  split
  · rename_i accepted
    change x.target / (lossSC x.I.n x.h : ℚ) ≤ _
    have loss : (1 : ℚ) ≤ lossSC x.I.n x.h := by
      have h : 1 ≤ lossSC x.I.n x.h := by
        change 1 ≤ max (4 * ⌈(x.I.n : ℝ) ^ (1 / (x.h : ℝ))⌉₊) _
        rw [x.one, Nat.cast_one, Real.one_rpow, Nat.ceil_one]
        exact (by decide : 1 ≤ 4 * 1).trans (le_max_left _ _)
      exact_mod_cast h
    exact (div_le_self x.positive.le loss).trans accepted
  · rename_i rejected
    change smOpt x.I < x.target
    rw [← solo_opt x]
    exact lt_of_not_ge rejected

private def soloOutput (w : Word) : Word :=
  let carry := fieldAt w 0
  if ratLE (fieldAt carry 0) (fieldAt w 1) then pack [[true], fieldAt carry 1]
    else pack [[false]]

private theorem soloOutput_fp : soloOutput ∈ FP := by
  have packed := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have price := fieldAt_fp packed (UnaryFn.const 0)
  have score := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have alloc := fieldAt_fp packed (UnaryFn.const 1)
  exact (ratLE_fp price score).ite_mem_FP (packTwo_fp (constFn_mem_FP [true]) alloc)
    (constFn_mem_FP _)

private theorem soloOutput_exact (x : SoloTrial) :
    soloOutput (pack [soloCarry x,ratBits (smScore x.I (allGoods x.I))]) =
      targetReply x.I (soloSelected x) := by
  unfold soloOutput
  simp only [soloCarry, fieldAt_pack, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.lt_succ_self, Nat.zero_lt_succ, List.getElem_cons_zero, List.getElem_cons_succ]
  simp only [soloSelected, ratLE_exact]
  split <;> rfl


private theorem solveSolo :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ x : SoloTrial,
      OracleRuns P (valueOracle x.I) (soloInput x) (targetReply x.I (soloSelected x))
        1 ((C : ℝ) * soloScale.bound x ^ d) := by
  obtain ⟨Select, A, a, select⟩ := soloSelector
  obtain ⟨Verify, B, b, verify⟩ := verifyAllocation
  obtain ⟨Carry, C, c, carry⟩ := OracleProgram.retain Verify
  obtain ⟨Finish, D, d, finish⟩ := OracleProgram.implementPure soloOutput_fp
  obtain ⟨After, E, e, after⟩ := OracleProgram.seq Carry Finish
  obtain ⟨P, F, f, branch⟩ := OracleProgram.branch Select After After
  let score (x : SoloTrial) := ratBits (smScore x.I (allGoods x.I))
  let selectionTime (x : SoloTrial) := (A : ℝ) * soloScale.bound x ^ a
  let evaluationTime (x : SoloTrial) := wordBudget B b x.I.n x.I.m x.I.B (soloVerify x).length
  let retainedTime (x : SoloTrial) := (C : ℝ) *
    (evaluationTime x + (soloCarry x).length + (soloVerify x).length + 1)^c
  let packed (x : SoloTrial) := pack [soloCarry x,score x]
  let finishTime (x : SoloTrial) := (D : ℝ) * ((packed x).length+1 : ℝ) ^ d
  let afterTime (x : SoloTrial) := (E : ℝ) * (retainedTime x + finishTime x + 1)^e
  let time (x : SoloTrial) := (F : ℝ) * (selectionTime x + afterTime x + 1)^f
  have selectedSmall : soloScale.Small selectionTime := ⟨A,a,fun _ => le_rfl⟩
  have capLen (x : SoloTrial) :
      (soloCarry x).length ≤ (branchInput false (soloRequest x)).length ∧
      (soloVerify x).length ≤ (branchInput false (soloRequest x)).length := by
    simp only [branchInput, soloRequest, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, frame, List.length_cons, List.length_replicate]
    omega
  have carrySmall : soloScale.Small (fun x => ((soloCarry x).length : ℝ)) :=
    selectedSmall.mono fun x => (show ((soloCarry x).length : ℝ) ≤ _ by
      exact_mod_cast (capLen x).1).trans (select x).length_le
  have verifySmall : soloScale.Small (fun x => ((soloVerify x).length : ℝ)) :=
    selectedSmall.mono fun x => (show ((soloVerify x).length : ℝ) ≤ _ by
      exact_mod_cast (capLen x).2).trans (select x).length_le
  have baseSmall : soloScale.Small (fun x => (x.I.n : ℝ) + x.I.m + x.I.B) :=
    ((soloScale.const 1).add soloScale.self).mono fun x => by
      rw [x.one]
      simp only [Nat.cast_one]
      dsimp [soloScale]
      linarith [Nat.cast_nonneg (α := ℝ) (soloInput x).length]
  have evalSmall : soloScale.Small evaluationTime := (baseSmall.add verifySmall).poly
    (fun _ => by positivity) B b
  have evaluates (x : SoloTrial) :
      OracleRuns Verify (valueOracle x.I) (soloVerify x) (score x) 1 (evaluationTime x) := by
    simpa only [soloVerify, score, evaluationTime, ← x.one] using verify x.I (allGoods x.I)
  have scoreSmall : soloScale.Small (fun x => ((score x).length : ℝ)) :=
    evalSmall.mono fun x => (show ((score x).length : ℝ) ≤ _ from
      TimedRound.outputLength ⟨valueOracle x.I,soloVerify x,score x,1,evaluationTime x,evaluates x⟩)
  have packedSmall : soloScale.Small (fun x => ((packed x).length : ℝ)) := by
    apply ((carrySmall.add carrySmall).add (scoreSmall.add scoreSmall)).add
      (soloScale.const 2) |>.mono
    intro x
    simp only [packed, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, frame, List.length_cons, List.length_replicate]
    push_cast
    linarith
  have retainedSmall : soloScale.Small retainedTime :=
    ((evalSmall.add carrySmall).add verifySmall).poly
      (fun _ => by unfold evaluationTime wordBudget; positivity) C c
  have finishSmall : soloScale.Small finishTime := packedSmall.poly (fun _ => by positivity) D d
  have afterSmall : soloScale.Small afterTime := (retainedSmall.add finishSmall).poly
    (fun _ => by unfold retainedTime evaluationTime wordBudget finishTime; positivity) E e
  have totalSmall : soloScale.Small time := (selectedSmall.add afterSmall).poly
    (fun x => by
      have := soloScale.one x
      unfold selectionTime afterTime retainedTime evaluationTime wordBudget finishTime
      positivity) F f
  obtain ⟨C',d',budget⟩ := totalSmall
  refine ⟨P,C',d',fun x => ?_⟩
  have prep := carry (valueOracle x.I) (soloCarry x) (soloVerify x) (score x) 1 (evaluationTime x)
    (evaluates x)
  have final := finish (valueOracle x.I) (packed x)
  have outcome : soloOutput (packed x) = targetReply x.I (soloSelected x) :=
    soloOutput_exact x
  rw [outcome] at final
  have ran := after (valueOracle x.I) (soloRequest x) (packed x)
    (targetReply x.I (soloSelected x)) 1 0 (retainedTime x) (finishTime x) prep final
  have exactRun := branch (valueOracle x.I) (soloInput x) (soloRequest x)
    (targetReply x.I (soloSelected x)) false 1 (selectionTime x) (afterTime x)
    (select x) (by simpa only [Nat.add_zero, Bool.false_eq_true, ↓reduceIte] using ran)
  exact exactRun.mono (budget x)


end Solo



/-- The full fixed-target solver with the frozen query and bit-time budgets,
conditioned only on the reviewed U20 stage contract. -/
theorem solveTarget_of_roundStage (Round : OracleProgram) (C d : ℕ)
    (stage : RoundStage Round C d) :
    ∃ (P : OracleProgram) (K k : ℕ), ∀ (I : SMInst) (h : ℕ) (T : ℚ),
      1 ≤ h → h ≤ roundsLog I.n → 0 < T →
      let w := targetInput I h T
      ∃ a : Option (SMAlloc I), targetGuarantee I h T a ∧
        StageRuns P I w (targetReply I a)
          (K * (I.n ^ h) ^ k * (I.m + 1) ^ k)
          ((K : ℝ) * (I.n : ℝ) ^ (k * h) *
            ((I.m + I.B + w.length + 1 : ℕ) : ℝ) ^ k) := by
  obtain ⟨Solo, A, a, solo⟩ := solveSolo
  obtain ⟨Many, B, b, many⟩ := solveMany Round C d stage
  let single (w : Word) : Prop := (fieldAt w 0).length = 1
  let pre (w : Word) := branchInput (decide (single w)) w
  have singleFP : FPPred single := FPPred.eq
    (UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const 0))) (UnaryFn.const 1)
  have preFP : pre ∈ FP := by
    apply mem_FP_of_eq (singleFP.ite_mem_FP (packTwo_fp (constFn_mem_FP [true]) id_mem_FP)
      (packTwo_fp (constFn_mem_FP [false]) id_mem_FP))
    intro w
    by_cases h : single w <;> simp [pre, branchInput, h]
  obtain ⟨Selector, S, s, select⟩ := runs_of_fp preFP
  obtain ⟨P, E, e, branch⟩ := OracleProgram.branch Selector Solo Many
  let coeff := S + A + B + 1
  let degree := s + a + b
  let answerC := E * coeff ^ e + B + 1
  let answerD := degree*e + b
  refine ⟨P,answerC,answerD,fun I h T posH depth posT => ?_⟩
  let w := targetInput I h T
  let qbase := I.n ^ h * (I.m+1)
  let tail := I.m + I.B + w.length + 1
  let L := (I.n : ℝ)^h * (tail : ℝ)
  have h1 : 1 ≤ I.n ^ h := Nat.one_le_pow _ _ I.hn
  have n1 : (1 : ℝ) ≤ (I.n : ℝ)^h := by exact_mod_cast h1
  have tc : (1 : ℝ) ≤ tail := by exact_mod_cast (show 1 ≤ tail by dsimp [tail]; omega)
  have L1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le n1 tc
  have Q1 : 1 ≤ qbase := one_le_mul_of_one_le_of_one_le h1 (by omega)
  have scanTime : (S : ℝ) * (w.length+1 : ℝ)^s ≤ (S : ℝ) * L^degree := by
    have size : (w.length+1 : ℝ) ≤ L := by
      have left : (w.length+1 : ℝ) ≤ tail := by
        exact_mod_cast (show w.length+1≤tail by dsimp [tail]; omega)
      exact left.trans (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ tail) n1)
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) size s).trans
      (pow_le_pow_right₀ L1 (by dsimp [degree]; omega))) (by positivity)
  have single_iff : single w ↔ I.n = 1 := by
    have atZero : fieldAt w 0 = natBits I.n := by simp [w, targetInput, fieldAt_pack]
    unfold single
    rw [atZero, natBits, Nat.size_eq_bits_len]
    constructor
    · intro hsize
      have less := Nat.size_le.mp hsize.le
      have positive := I.hn
      omega
    · intro one
      rw [one]
      decide
  have chosen : ∃ selected : Option (SMAlloc I), ∃ q,
      targetGuarantee I h T selected ∧ q ≤ (B+1) * qbase^b ∧
      OracleRuns (if decide (single w) then Solo else Many) (valueOracle I) w
        (targetReply I selected) q (((A+B : ℕ) : ℝ) * L^degree) := by
    by_cases one : I.n = 1
    · let x : SoloTrial := ⟨I,h,T,one,posT⟩
      have valid := (single_iff).mpr one
      have executed := solo x
      have scale : soloScale.bound x = L := by simp [x, soloScale, L, one, tail, w, soloInput]
      have room : 1 ≤ (B+1) * qbase^b := one_le_mul_of_one_le_of_one_le
        (by omega) (Nat.one_le_pow _ _ (by omega))
      refine ⟨soloSelected x,1,soloCorrect x,room,?_⟩
      rw [scale] at executed
      rw [decide_eq_true valid, ite_eq_left rfl]
      apply executed.mono
      refine mul_le_mul ?_ (pow_le_pow_right₀ L1 (by dsimp [degree]; omega))
        (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans L1) _) (by positivity)
      exact_mod_cast (Nat.le_add_right A B)
    · let x : TargetData := ⟨I,h,T,by have := I.hn; omega,⟨posH,depth⟩,posT⟩
      obtain ⟨out, good, q, qbound, executed⟩ := many x
      have valid : ¬single w := fun yes => one ((single_iff).mp yes)
      have scale : solveScale.bound x = L := by
        simp [x, solveScale, timeBase, L, tail, w]
      change q ≤ B * qbase^b at qbound
      rw [scale] at executed
      refine ⟨out,q,good,qbound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_⟩
      rw [decide_eq_false valid, ite_eq_right Bool.false_ne_true]
      apply executed.mono
      refine mul_le_mul ?_ (pow_le_pow_right₀ L1 (by dsimp [degree]; omega))
        (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans L1) _) (by positivity)
      exact_mod_cast (Nat.le_add_left B A)
  obtain ⟨answer,q,correct,bound,run⟩ := chosen
  have selector : Runs Selector w (branchInput (decide (single w)) w) ((S : ℝ) * L^degree) :=
    (select w).mono scanTime
  have combined := branch (valueOracle I) w w (targetReply I answer) (decide (single w)) q
    ((S : ℝ) * L^degree) (((A+B : ℕ) : ℝ) * L^degree) selector run
  refine ⟨answer,correct,q,?_ ,combined.mono ?_⟩
  · have qbound : q ≤ answerC * qbase^answerD := bound.trans (Nat.mul_le_mul
      (by dsimp [answerC]; omega) (Nat.pow_le_pow_right (by omega) (by dsimp [answerD]; omega)))
    simpa only [qbase, mul_pow, mul_assoc] using qbound
  · have Lpower : 1 ≤ L^degree := one_le_pow₀ L1
    have inside : (S : ℝ) * L^degree + ((A+B : ℕ) : ℝ) * L^degree + 1 ≤
        (coeff : ℝ) * L^degree := by
      dsimp [coeff]
      push_cast
      linarith
    have aux : (E : ℝ) * ((S : ℝ) * L^degree + ((A+B : ℕ) : ℝ) * L^degree + 1)^e ≤
        (answerC : ℝ) * L^answerD := by
      calc
        _ ≤ (E : ℝ) * ((coeff : ℝ) * L^degree)^e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) inside _) (by positivity)
        _ = ((E * coeff^e : ℕ) : ℝ) * L^(degree*e) := by
          rw [mul_pow, ← pow_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]
        _ ≤ _ := mul_le_mul (by exact_mod_cast (show E * coeff^e ≤ answerC by dsimp [answerC]; omega))
          (pow_le_pow_right₀ L1 (by dsimp [answerD]; omega))
          (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans L1) _) (by positivity)
    simpa only [L, tail, mul_pow, ← pow_mul, Nat.mul_comm h answerD, mul_assoc] using aux


end IterationController

-- uses: matchingOnly roundStep rounds_complete
theorem solveTarget :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (I : SMInst) (h : ℕ) (T : ℚ),
      1 ≤ h → h ≤ roundsLog I.n → 0 < T →
      let w := targetInput I h T
      ∃ a : Option (SMAlloc I), targetGuarantee I h T a ∧
        StageRuns P I w (targetReply I a)
          (C * (I.n ^ h) ^ d * (I.m + 1) ^ d)
          ((C : ℝ) * (I.n : ℝ) ^ (d * h) *
            ((I.m + I.B + w.length + 1 : ℕ) : ℝ) ^ d) := by
  obtain ⟨Round,C,d,step⟩ := roundStep
  exact IterationController.solveTarget_of_roundStage Round C d step

end SantaClaus.Submodular
