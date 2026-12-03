import EF1FPO.StronglyPolynomial.ParametricBracketRAM

/-! A bounded recorder for the strict cutoff gate, and the trace interface for
the exact parametric endpoint proof. The native recorder keeps one root. -/

set_option autoImplicit false

namespace EF1FPO.V5StrictRecorder

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5ParametricBracket (Ordinary)
open V5ParametricBracketRAM (Safe Slot)
open V5RamSize (Height)

abbrev Mem := Memory ℚ
abbrev Frame := V5ParametricProbe.Frame

structure Ports where
  bracket : V5ParametricBracketRAM.Layout
  score : ℕ
  count : ℕ

structure Placement (L : Ports) : Prop where
  score : L.score ≠ L.bracket.captured
  count : ¬ V5ParametricBracketRAM.localIndex L.bracket L.count

def dataWrites (L : Ports) (j : ℕ) : Prop := j = L.bracket.captured
def indexWrites (L : Ports) (j : ℕ) : Prop := j = L.count ∨ j = L.bracket.found

def rootAt (xs : List ℚ) (slot : Option ℕ) : Option ℚ := slot.bind fun k => xs[k]?

def Recorded (L : Ports) (slot : Option ℕ) (xs : List ℚ) (s : Mem) : Prop :=
  s.index L.count = (if slot.isSome then xs.length else 0) ∧
  match rootAt xs slot with
  | none => s.index L.bracket.found = 0
  | some r => s.index L.bracket.found = 1 ∧ s.data L.bracket.captured = r

def root (L : Ports) (s : Mem) : ℚ := s.data L.bracket.query / s.data L.score

def historyStep (L : Ports) (xs : List ℚ) (s : Mem) : List ℚ :=
  if 0 < s.data L.score then xs ++ [root L s] else xs

def init (L : Ports) : Block := .straight [.addrConst L.count 0, .addrConst L.bracket.found 0]

def storeRoot (L : Ports) : Block :=
  .straight [.div L.bracket.captured L.bracket.query L.score, .addrConst L.bracket.found 1]

def checkOrdinal (L : Ports) : Block := .branch (.addrLT L.count L.bracket.ordinal) .skip
  (.branch (.addrLT L.bracket.ordinal L.count) .skip (storeRoot L))

def tick (L : Ports) : Block := .branch (.addrLT L.bracket.zeroI L.bracket.capture)
  (.branch (.scalarLT L.bracket.probe.zeroReg L.score)
    (.seq (checkOrdinal L) (.op (.incr L.count L.count))) .skip) .skip

/-- Complete actual traces on ordinary positive probes. Prefix congruence concerns
the next root, independently of which branch the next probe selects. -/
structure Chronology (xs : ℚ → List (ℚ × Bool)) (verdict : ℚ → Bool) (D H : ℕ) : Prop where
  length : ∀ q : ℚ, 0 < q → (xs q).length ≤ D
  root : ∀ q : ℚ, 0 < q → ∀ r b, (r,b) ∈ xs q → 0 < r ∧ Height H r ∧ b = decide (r < q)
  next : ∀ q q' : ℚ, 0 < q → 0 < q' → ∀ k : ℕ, (xs q).take k = (xs q').take k →
    (((xs q)[k]?).map Prod.fst) = (((xs q')[k]?).map Prod.fst)
  answer : ∀ q q' : ℚ, 0 < q → 0 < q' → xs q = xs q' → verdict q = verdict q'

def ordinary (xs : ℚ → List (ℚ × Bool)) (verdict : ℚ → Bool) : Ordinary :=
  fun q slot => ⟨verdict q, slot.bind (fun k => ((xs q)[k]?).map Prod.fst)⟩

theorem strict_root (q ρ total : ℚ) (hq : 0 < q) (hρ : 0 < ρ) (ht : 0 < total) :
    q / (ρ*q*total) = V5Parametric.positiveSumRoot ρ total ∧
    (q / (ρ*q*total) < q ↔ 1 < ρ*q*total) := by
  have eq : q / (ρ*q*total) = V5Parametric.positiveSumRoot ρ total := by
    unfold V5Parametric.positiveSumRoot
    field_simp
  exact ⟨eq, eq ▸ (V5Parametric.strictPositiveSum ρ total q hρ ht).2⟩

open V5Parametric (Tree)
open V5ParametricBracket (Sound roots)

/-- Leaf answers are well defined when every realizing run ends at the trail. -/
private theorem finished_branch (xs : ℚ → List (ℚ × Bool)) (verdict : ℚ → Bool) (D H : ℕ)
    (h : Chronology xs verdict D H) (fuel k : ℕ) (trail : List (ℚ × Bool))
    (q₀ : ℚ) (positive : 0 < q₀) (same : (xs q₀).take k = trail) (finished : (xs q₀)[k]? = none) :
    ∃ tree : Tree, tree.height ≤ fuel ∧ (∀ r ∈ roots tree, Height H r) ∧
      ∀ q, 0 < q → (xs q).take k = trail →
        tree.eval q = verdict q ∧ (tree.run (fun r => decide (r<q))).probes = (xs q).drop k := by
  refine ⟨.leaf (verdict q₀), Nat.zero_le _, by simp [roots], ?_⟩
  intro q hq trace
  have qc := h.next q₀ q positive hq k (same.trans trace.symm)
  rw [finished] at qc
  have early : (xs q)[k]? = none := by
    cases he : (xs q)[k]? <;> simp [he] at qc ⊢
  have length₀ := List.getElem?_eq_none_iff.mp finished
  have length := List.getElem?_eq_none_iff.mp early
  rw [List.take_of_length_le length₀] at same
  rw [List.take_of_length_le length] at trace
  exact ⟨h.answer q₀ q positive hq (same.trans trace.symm),
    (List.drop_eq_nil_of_le length).symm⟩

theorem reachable_tree (xs : ℚ → List (ℚ × Bool)) (verdict : ℚ → Bool) (D H : ℕ)
    (h : Chronology xs verdict D H) :
    ∃ tree : Tree, tree.height ≤ D ∧ (∀ r ∈ roots tree, Height H r) ∧ Sound (ordinary xs verdict) tree := by
  classical
  have build (fuel k : ℕ) (trail : List (ℚ × Bool)) (cap : k + fuel = D) :
      ∃ tree : Tree, tree.height ≤ fuel ∧ (∀ r ∈ roots tree, Height H r) ∧
        ∀ q, 0 < q → (xs q).take k = trail →
          tree.eval q = verdict q ∧ (tree.run (fun r => decide (r<q))).probes = (xs q).drop k := by
    induction fuel generalizing k trail with
    | zero =>
      by_cases reachable : ∃ q : ℚ, 0 < q ∧ (xs q).take k = trail
      · obtain ⟨q, positive, same⟩ := reachable
        have len : (xs q).length ≤ k := (h.length q positive).trans_eq (by simpa using cap.symm)
        exact finished_branch xs verdict D H h 0 k trail q positive same (List.getElem?_eq_none_iff.mpr len)
      · exact ⟨.leaf false, le_rfl, by simp [roots], fun q hq ht => (reachable ⟨q,hq,ht⟩).elim⟩
    | succ f ih =>
      by_cases reachable : ∃ q : ℚ, 0 < q ∧ (xs q).take k = trail
      · obtain ⟨q₀, positive, same⟩ := reachable
        cases he : (xs q₀)[k]? with
        | none => exact finished_branch xs verdict D H h (f+1) k trail q₀ positive same he
        | some gate =>
          let r := gate.1
          have actual := h.root q₀ positive gate.1 gate.2 (List.mem_of_getElem? he)
          obtain ⟨yes, hy, hwYes, testYes⟩ := ih (k+1) (trail ++ [(r,true)]) (by omega)
          obtain ⟨no, hn, hwNo, testNo⟩ := ih (k+1) (trail ++ [(r,false)]) (by omega)
          refine ⟨.root r actual.1 yes no, Nat.succ_le_succ (max_le hy hn), ?_, ?_⟩
          · intro s hs
            rcases (show s = r ∨ s ∈ roots yes ∨ s ∈ roots no by simpa [roots] using hs) with e | hy | hn
            · exact e.symm ▸ actual.2.1
            · exact hwYes s hy
            · exact hwNo s hn
          · intro q hq trace
            have sameNext := h.next q₀ q positive hq k (same.trans trace.symm)
            rw [he] at sameNext
            cases e : (xs q)[k]? with
            | none => simp [e] at sameNext
            | some pair =>
              obtain ⟨rk, b⟩ := pair
              have er : r = rk := by simpa [e, r] using sameNext
              subst rk
              have checked := h.root q hq r b (List.mem_of_getElem? e)
              obtain ⟨kn, ge⟩ := List.getElem?_eq_some_iff.mp e
              have pref : (xs q).take (k+1) = trail ++ [(r,b)] := by
                rw [List.take_succ_eq_append_getElem kn, trace, ge]
              have tail : (xs q).drop k = (r,b) :: (xs q).drop (k+1) := by
                rw [List.drop_eq_getElem_cons kn, ge]
              cases b with
              | false =>
                have hit := testNo q hq pref
                have test := checked.2.2.symm
                exact ⟨by simpa [Tree.eval, Tree.evalWith, test] using hit.1,
                  by simp [Tree.run, V5Parametric.Run.record, test, tail, hit.2]⟩
              | true =>
                have hit := testYes q hq pref
                have test := checked.2.2.symm
                exact ⟨by simpa [Tree.eval, Tree.evalWith, test] using hit.1,
                  by simp [Tree.run, V5Parametric.Run.record, test, tail, hit.2]⟩
      · exact ⟨.leaf false, Nat.zero_le _, by simp [roots], fun q hq ht => (reachable ⟨q,hq,ht⟩).elim⟩
  obtain ⟨tree, clock, wide, out⟩ := build D 0 [] (by simp)
  refine ⟨tree, clock, wide, ?_⟩
  intro q hq slot
  have report := out q hq (by simp)
  have tape : (tree.run (fun r => decide (r<q))).probes = xs q := by simpa using report.2
  exact ⟨report.1.symm, by cases slot <;> simp [ordinary, V5ParametricBracket.rootAt, tape]⟩

open Block.Eval

private theorem index_layout {L : Ports} {j : ℕ} (hj : V5ParametricBracketRAM.localIndex L.bracket j)
    (hp : Placement L) : j ≠ L.count := fun e => hp.count (e ▸ hj)

local macro "ports" : tactic => `(tactic| (
  simp only [V5ParametricBracketRAM.localIndex,V5ParametricBracketRAM.Layout.capture,
    V5ParametricBracketRAM.Layout.ordinal,V5ParametricBracketRAM.Layout.found] at *
  omega))

private theorem kept_mode {L : Ports} (hp : Placement L) {s t : Mem} {slot : Option ℕ}
    (h : Frame (dataWrites L) (indexWrites L) s t) (mode : Slot L.bracket s slot) : Slot L.bracket t slot := by
  have cap : t.index L.bracket.capture = s.index L.bracket.capture :=
    h.index_eq _ (fun e => e.elim (index_layout (by ports) hp) (by ports))
  have ord : t.index L.bracket.ordinal = s.index L.bracket.ordinal :=
    h.index_eq _ (fun e => e.elim (index_layout (by ports) hp) (by ports))
  cases slot <;> simpa [Slot, cap, ord] using mode

theorem init_run (L : Ports) (s : Mem) (slot : Option ℕ) (W : ℕ)
    (hp : Placement L) (mode : Slot L.bracket s slot) (safe : Safe W s) :
    ∃ t, Block.Eval (Safe W) (init L) s 2 t ∧
      Slot L.bracket t slot ∧ Recorded L slot [] t ∧ Frame (dataWrites L) (indexWrites L) s t := by
  let a := s.putIndex L.count 0
  let t := a.putIndex L.bracket.found 0
  have ha : Safe W a := safe.putIndex _ _
  have ht : Safe W t := ha.putIndex _ _
  have hne := (index_layout (show V5ParametricBracketRAM.localIndex L.bracket L.bracket.found by ports) hp).symm
  have f : Frame (dataWrites L) (indexWrites L) s t := by
    refine ⟨fun _ _ => rfl, fun j hj => ?_⟩
    have nc : j ≠ L.count := fun e => hj (.inl e)
    have nf : j ≠ L.bracket.found := fun e => hj (.inr e)
    simp [t,a,nc,nf]
  refine ⟨t, (op_addrConst s _ _ safe ha).seq ((op_addrConst a _ _ ha ht).seq (.skip ht)),
    kept_mode hp f mode, ?_, f⟩
  cases slot <;> simp [Recorded, rootAt,t,a,hne]

private def Found (L : Ports) (target : Option ℚ) (s : Mem) : Prop :=
  match target with
  | none => s.index L.bracket.found = 0
  | some r => s.index L.bracket.found = 1 ∧ s.data L.bracket.captured = r

private theorem found_after_inc (L : Ports) (hp : Placement L) (r : Option ℚ) (s : Mem)
    (h : Found L r s) : Found L r (s.putIndex L.count (s.index L.count+1)) := by
  have ne := index_layout (show V5ParametricBracketRAM.localIndex L.bracket L.bracket.found by ports) hp
  cases r <;> simpa [Found, ne] using h

private theorem ordinal_run (L : Ports) (s : Mem) (xs : List ℚ) (k W : ℕ)
    (hp : Placement L) (safe : Safe W s) (mode : Slot L.bracket s (some k))
    (old : Recorded L (some k) xs s) (pos : 0 < s.data L.score)
    (rootSafe : s.index L.count = k → ratBits (root L s) ≤ W) :
    ∃ t e, e ≤ 4 ∧ Block.Eval (Safe W) (checkOrdinal L) s e t ∧
      t.index L.count = xs.length ∧ Found L ((xs ++ [root L s])[k]?) t ∧
      Frame (dataWrites L) (indexWrites L) s t := by
  have checked : s.index L.count = xs.length := by simpa using old.1
  by_cases left : xs.length < k
  · have test : (Cond.addrLT L.count L.bracket.ordinal).test s = true := by
      simp [Cond.test,mode.2,checked,left]
    have none₀ : xs[k]? = none := List.getElem?_eq_none_iff.mpr left.le
    have none₁ : (xs ++ [root L s])[k]? = none := List.getElem?_eq_none_iff.mpr (by simp; omega)
    refine ⟨s,2,by decide,.branchTrue test (.skip safe),checked,?_,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
    simpa [Found,rootAt,none₀,none₁] using old.2
  · have test : (Cond.addrLT L.count L.bracket.ordinal).test s = false := by
      simp [Cond.test,mode.2,checked,left]
    by_cases right : k < xs.length
    · have test₂ : (Cond.addrLT L.bracket.ordinal L.count).test s = true := by
        simp [Cond.test,mode.2,checked,right]
      refine ⟨s,3,by decide,.branchFalse test (.branchTrue test₂ (.skip safe)),checked,?_,
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
      simpa [Found,rootAt,List.getElem?_append_left right] using old.2
    · have test₂ : (Cond.addrLT L.bracket.ordinal L.count).test s = false := by
        simp [Cond.test,mode.2,checked,right]
      have hEq : xs.length = k := by omega
      have hit : (xs ++ [root L s])[k]? = some (root L s) := by
        rw [List.getElem?_append_right hEq.le, ← hEq, Nat.sub_self]
        rfl
      let u := s.putData L.bracket.captured (root L s)
      let t := u.putIndex L.bracket.found 1
      have hu : Safe W u := safe.putData _ (rootSafe (checked.trans hEq))
      have ht : Safe W t := hu.putIndex _ _
      have doStore : Block.Eval (Safe W) (storeRoot L) s 2 t :=
        (op_div s _ _ _ (ne_of_gt pos) safe hu).seq ((op_addrConst u _ _ hu ht).seq (.skip ht))
      have ne := (index_layout (show V5ParametricBracketRAM.localIndex L.bracket L.bracket.found by ports) hp).symm
      refine ⟨t,4,le_rfl,.branchFalse test (.branchFalse test₂ doStore),
        by simp [t,u,ne,checked], by simp [Found,hit,t,u], ?_⟩
      refine ⟨fun j hj => by simpa [t,u] using Memory.putData_ne s hj (root L s), fun j hj => ?_⟩
      have nf : j ≠ L.bracket.found := fun e => hj (.inr e)
      simp [u,t,nf]

theorem tick_run (L : Ports) (s : Mem) (slot : Option ℕ) (xs : List ℚ) (W : ℕ)
    (hp : Placement L) (safe : Safe W s) (mode : Slot L.bracket s slot) (old : Recorded L slot xs s)
    (zero : s.data L.bracket.probe.zeroReg = 0) (zeroI : s.index L.bracket.zeroI = 0)
    (rootSafe : ∀ k ∈ slot, 0 < s.data L.score → s.index L.count = k → ratBits (root L s) ≤ W) :
    ∃ t k, k ≤ 10 ∧ Block.Eval (Safe W) (tick L) s k t ∧
      Slot L.bracket t slot ∧ Recorded L slot (historyStep L xs s) t ∧
      Frame (dataWrites L) (indexWrites L) s t := by
  cases slot with
  | none =>
    have test : (Cond.addrLT L.bracket.zeroI L.bracket.capture).test s = false := by
      simp [Cond.test,zeroI, (show s.index L.bracket.capture = 0 from mode)]
    exact ⟨s,1,by decide,.branchFalse test (.skip safe),mode,
      by simpa [Recorded,rootAt] using old,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
  | some k =>
    have test : (Cond.addrLT L.bracket.zeroI L.bracket.capture).test s = true := by
      simp [Cond.test,zeroI,mode.1]
    by_cases pos : 0 < s.data L.score
    · have test₂ : (Cond.scalarLT L.bracket.probe.zeroReg L.score).test s = true := by
        simp [Cond.test,zero,pos]
      obtain ⟨u,e,bound,cmp,count,found,fr⟩ := ordinal_run L s xs k W hp safe mode old pos
        (rootSafe k (by simp) pos)
      let t := u.putIndex L.count (u.index L.count+1)
      have ht : Safe W t := cmp.safe_end.putIndex _ _
      have f : Frame (dataWrites L) (indexWrites L) s t := by
        refine ⟨fr.data_eq, fun j hj => ?_⟩
        have nc : j ≠ L.count := fun e => hj (.inl e)
        simpa [t,nc] using fr.index_eq j hj
      refine ⟨t,1+(1+(e+1)+1)+1,by omega,
        .branchTrue test (.branchTrue test₂ (cmp.seq (op_incr u _ _ cmp.safe_end ht))),
        kept_mode hp f mode, ?_, f⟩
      refine ⟨by simp [t,count,historyStep,pos], ?_⟩
      simpa [t,rootAt,historyStep,pos,Found] using found_after_inc L hp ((xs ++ [root L s])[k]?) u found
    · have test₂ : (Cond.scalarLT L.bracket.probe.zeroReg L.score).test s = false := by
        simp [Cond.test,zero,pos]
      exact ⟨s,3,by decide,.branchTrue test (.branchFalse test₂ (.skip safe)),mode,
        by simpa [historyStep,pos] using old,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩

end EF1FPO.V5StrictRecorder
