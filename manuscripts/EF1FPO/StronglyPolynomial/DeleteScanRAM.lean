import EF1FPO.StronglyPolynomial.Forest
import EF1FPO.StronglyPolynomial.MaskRAM

/-! First-hit scan over stationary powered bids and repeated column maxima.
Reuse the pinned `forRange_invariant` and `Run.ofBlock` for real RAM charges,
Mathlib `List.ofFn_mul` for native row-major counters, the audited
`V5Forest.poweredScan_some`, `poweredScan_correct`, and `powered_deletion_sound`
for the scan test, and `V5MaskRAM.cell` for the deletion pointer. The powered bid
and column-max producer is not part of this contract. -/

set_option autoImplicit false

namespace EF1FPO.V5DeleteScanRAM
open OAI.Optimization.LinearProgramming RAM
open V5Eliminate (Pair Mask)
abbrev Mem := Memory ℚ

def offset (I : Instance) (p : Pair I) : ℕ := p.1.val * I.m + p.2.val

def poweredBid (I : Instance) (W : I.Agent → ℚ) (p : Pair I) : ℚ :=
  W p.1 * I.v p.1 p.2 ^ (I.n + 1)

def bad (I : Instance) (Φ : ℚ) (W : I.Agent → ℚ) (p : Pair I) : Bool :=
  decide (0 < I.v p.1 p.2 ∧ Φ * poweredBid I W p < V5Forest.poweredPrice I W p.2)

structure Window (I : Instance) (Φ : ℚ) (W : I.Agent → ℚ) (m : Mem) : Prop where
  stop : m.index 24 = 0
  size : m.index 28 = I.n * I.m
  cursor : m.index 29 = m.index 11
  valHigh : 3 ≤ m.index 11
  bidHigh : 3 ≤ m.index 30
  maxHigh : 3 ≤ m.index 31
  zeroReg : m.data 7 = 0
  phiReg : m.data 6 = Φ
  valuation : ∀ p, m.data (V5MaskRAM.cell I m p) = I.v p.1 p.2
  bids : ∀ p, m.data (m.index 30 + offset I p) = poweredBid I W p
  maxima : ∀ p, m.data (m.index 31 + offset I p) = V5Forest.poweredPrice I W p.2

def protectedIndex (j : ℕ) : Prop := j ≠ 25 ∧ j ≠ 26 ∧ j ≠ 27 ∧ j ≠ 29 ∧ j ≠ 30 ∧ j ≠ 31

def Selected (I : Instance) (m : Mem) (r : Option (Pair I)) : Prop :=
  m.index 25 = (if r.isSome then 1 else 0) ∧
    ∀ p, r = some p → m.index 26 = V5MaskRAM.cell I m p

def loadBlock : Block := .straight [.load 0 29, .load 1 30, .load 2 31, .mul 1 6 1]
def hitBlock : Block := .seq (.op (.addrConst 25 1)) (.op (.addrCopy 26 29))
def chooseBlock : Block := .branch (.addrLT 24 25) .skip
  (.branch (.scalarLT 7 0) (.branch (.scalarLT 1 2) hitBlock .skip) .skip)
def advanceBlock : Block := .straight [.incr 29 29, .incr 30 30, .incr 31 31]
def body : Block := .seq loadBlock (.seq chooseBlock advanceBlock)
def block : Block := .seq (.op (.addrConst 25 0)) (.forRange 27 28 body)
def fragment : Callable.Fragment := .ofBlock block
def cost (I : Instance) : ℕ := I.n * I.m * 17 + 3

instance fragment_fixedAccess : fragment.FixedAccess := by
  unfold fragment
  infer_instance

private theorem roster (I : Instance) :
    V5Forest.scanEntries I = List.ofFn (finProdFinEquiv.symm : Fin (I.n * I.m) → Pair I) := by
  rw [List.ofFn_mul]
  simp only [V5Forest.scanEntries, List.flatMap_def, List.finRange, List.map_ofFn, Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext g
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change g.val + I.m * i.val = i.val * I.m + g.val
  ac_rfl

theorem scan_offset (I : Instance) (k : ℕ) (hk : k < (V5Forest.scanEntries I).length) :
    offset I ((V5Forest.scanEntries I)[k]'hk) = k := by
  let e : Pair I ≃ Fin (I.n * I.m) := finProdFinEquiv
  have hoff (p : Pair I) : offset I p = (e p).val := by
    change p.1.val * I.m + p.2.val = p.2.val + I.m * p.1.val
    ac_rfl
  have hkn : k < I.n * I.m := by simpa only [V5Forest.scanEntries_length] using hk
  have h : (V5Forest.scanEntries I)[k]? = some (e.symm ⟨k, hkn⟩) := by
    simp only [roster, List.getElem?_ofFn, dite_eq_left hkn, e]
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at h
  rw [hoff, h, Equiv.apply_symm_apply]

private def loadEffect (m : Mem) : Mem :=
  (((m.putData 0 (m.data (m.index 29))).putData 1 (m.data (m.index 30))).putData 2
    (m.data (m.index 31))).putData 1 (m.data 6 * m.data (m.index 30))

private theorem load_eval (P : ℚ → Prop) (m : Mem) (safe : m.AllData P)
    (bHigh : 3 ≤ m.index 30) (pHigh : 3 ≤ m.index 31)
    (product : P (m.data 6 * m.data (m.index 30))) :
    Block.Eval (Memory.AllData P) loadBlock m 4 (loadEffect m) := by
  let a := m.putData 0 (m.data (m.index 29))
  let b := a.putData 1 (m.data (m.index 30))
  let c := b.putData 2 (m.data (m.index 31))
  let d := loadEffect m
  have sa : a.AllData P := safe.putData _ (safe _)
  have sb : b.AllData P := sa.putData _ (safe _)
  have sc : c.AllData P := sb.putData _ (safe _)
  have sd : d.AllData P := sc.putData _ product
  have ea := Block.Eval.op_load m 0 29 safe sa
  have ba : a.data (a.index 30) = m.data (m.index 30) := by simp [a, show m.index 30 ≠ 0 by omega]
  have eb : Block.Eval (Memory.AllData P) (.op (.load 1 30)) a 1 b := by
    simpa only [ba] using Block.Eval.op_load a 1 30 sa (by simpa only [ba] using sb)
  have cb : b.data (b.index 31) = m.data (m.index 31) := by
    simp [b, a, show m.index 31 ≠ 0 by omega, show m.index 31 ≠ 1 by omega]
  have ec : Block.Eval (Memory.AllData P) (.op (.load 2 31)) b 1 c := by
    simpa only [cb] using Block.Eval.op_load b 2 31 sb (by simpa only [cb] using sc)
  have cd : c.putData 1 (c.data 6 * c.data 1) = d := by
    simp only [c, b, a, d, loadEffect, Memory.putData_ne _ (by decide : 6 ≠ 2),
      Memory.putData_ne _ (by decide : 6 ≠ 1), Memory.putData_ne _ (by decide : 6 ≠ 0),
      Memory.putData_ne _ (by decide : 1 ≠ 2), Memory.putData_same]
  have ed : Block.Eval (Memory.AllData P) (.op (.mul 1 6 1)) c 1 d := by
    simpa only [cd] using Block.Eval.op_mul c 1 6 1 sc (by simpa only [cd] using sd)
  simpa only [loadBlock, Block.straight] using ea.seq (eb.seq (ec.seq (ed.seq (.skip sd))))

private def hitEffect (m : Mem) : Mem := (m.putIndex 25 1).putIndex 26 (m.index 29)

private theorem choose_eval (P : ℚ → Prop) (m : Mem) (safe : m.AllData P) (stop : m.index 24 = 0) :
    ∃ k ≤ 7, Block.Eval (Memory.AllData P) chooseBlock m k
      (if m.index 25 = 0 ∧ m.data 7 < m.data 0 ∧ m.data 1 < m.data 2 then hitEffect m else m) := by
  by_cases hflag : m.index 25 = 0
  · have ef : (Cond.addrLT 24 25).test m = false := by simp [Cond.test, stop, hflag]
    by_cases hv : m.data 7 < m.data 0
    · have ev : (Cond.scalarLT 7 0).test m = true := by simp [Cond.test, hv]
      by_cases hb : m.data 1 < m.data 2
      · have et : (Cond.scalarLT 1 2).test m = true := by simp [Cond.test, hb]
        let t := m.putIndex 25 1
        have e1 := Block.Eval.op_addrConst m 25 1 safe (safe.putIndex 25 1)
        have e2 := Block.Eval.op_addrCopy t 26 29 (safe.putIndex 25 1)
          ((safe.putIndex 25 1).putIndex 26 (t.index 29))
        have eh : Block.Eval (Memory.AllData P) hitBlock m 2 (hitEffect m) := by
          simpa [hitBlock, hitEffect, t] using e1.seq e2
        refine ⟨7, le_rfl, ?_⟩
        simpa [chooseBlock, hflag, hv, hb] using
          Block.Eval.branchFalse ef (Block.Eval.branchTrue ev (Block.Eval.branchTrue et eh))
      · have et : (Cond.scalarLT 1 2).test m = false := by simp [Cond.test, hb]
        refine ⟨4, by decide, ?_⟩
        simpa [chooseBlock, hb] using
          Block.Eval.branchFalse ef (Block.Eval.branchTrue ev (Block.Eval.branchFalse et (.skip safe)))
    · have ev : (Cond.scalarLT 7 0).test m = false := by simp [Cond.test, hv]
      refine ⟨2, by decide, ?_⟩
      simpa [chooseBlock, hv] using Block.Eval.branchFalse ef (Block.Eval.branchFalse ev (.skip safe))
  · have ef : (Cond.addrLT 24 25).test m = true := by simp [Cond.test, stop]; omega
    refine ⟨2, by decide, ?_⟩
    simpa [chooseBlock, hflag] using Block.Eval.branchTrue ef (.skip safe)

private def advanceEffect (m : Mem) : Mem :=
  ((m.putIndex 29 (m.index 29 + 1)).putIndex 30 (m.index 30 + 1)).putIndex 31 (m.index 31 + 1)

private theorem advance_eval (P : ℚ → Prop) (m : Mem) (safe : m.AllData P) :
    Block.Eval (Memory.AllData P) advanceBlock m 3 (advanceEffect m) := by
  let a := m.putIndex 29 (m.index 29 + 1)
  let b := a.putIndex 30 (m.index 30 + 1)
  let c := advanceEffect m
  have sa : a.AllData P := safe.putIndex _ _
  have sb : b.AllData P := sa.putIndex _ _
  have sc : c.AllData P := sb.putIndex _ _
  have ea := Block.Eval.op_incr m 29 29 safe sa
  have eb : Block.Eval (Memory.AllData P) (.op (.incr 30 30)) a 1 b := by
    simpa [a, b] using Block.Eval.op_incr a 30 30 sa (sa.putIndex 30 (a.index 30 + 1))
  have ec : Block.Eval (Memory.AllData P) (.op (.incr 31 31)) b 1 c := by
    simpa [a, b, c, advanceEffect] using Block.Eval.op_incr b 31 31 sb (sb.putIndex 31 (b.index 31 + 1))
  simpa only [advanceBlock, Block.straight] using ea.seq (eb.seq (ec.seq (.skip sc)))

private def firstIn (I : Instance) (Φ : ℚ) (W : I.Agent → ℚ) (k : ℕ) : Option (Pair I) :=
  ((V5Forest.scanEntries I).take k).find? (bad I Φ W)

private structure Inv (I : Instance) (Φ : ℚ) (W : I.Agent → ℚ) (P : ℚ → Prop)
    (m : Mem) (j : ℕ) (t : Mem) : Prop where
  safe : t.AllData P
  ctr : t.index 27 = j
  valCursor : t.index 29 = m.index 11 + j
  bidCursor : t.index 30 = m.index 30 + j
  maxCursor : t.index 31 = m.index 31 + j
  dataFrame : ∀ r, 3 ≤ r → t.data r = m.data r
  indexFrame : ∀ r, protectedIndex r → t.index r = m.index r
  selection : Selected I t (firstIn I Φ W j)

private theorem cell_eq {I : Instance} {m t : Mem} (p : Pair I) (h : t.index 11 = m.index 11) :
    V5MaskRAM.cell I t p = V5MaskRAM.cell I m p := by
  unfold V5MaskRAM.cell
  rw [h]

private theorem body_eval {I : Instance} {Φ : ℚ} {W : I.Agent → ℚ} {P : ℚ → Prop}
    {m t : Mem} {j : ℕ} (win : Window I Φ W m) (products : ∀ p, P (Φ * poweredBid I W p))
    (hj : j < I.n * I.m) (ht : Inv I Φ W P m j t) :
    ∃ t' k, k ≤ 14 ∧ Block.Eval (Memory.AllData P) body t k t' ∧
      Inv I Φ W P m (j + 1) (t'.putIndex 27 (t'.index 27 + 1)) := by
  have hlen : j < (V5Forest.scanEntries I).length := by rw [V5Forest.scanEntries_length]; exact hj
  let e := (V5Forest.scanEntries I)[j]'hlen
  have hoff : offset I e = j := scan_offset I j hlen
  have hcell : V5MaskRAM.cell I m e = m.index 11 + j := by
    unfold V5MaskRAM.cell
    rw [Nat.add_assoc]
    exact congrArg (m.index 11 + ·) hoff
  have hvHigh : 3 ≤ t.index 29 := by rw [ht.valCursor]; exact win.valHigh.trans (Nat.le_add_right _ _)
  have hbHigh : 3 ≤ t.index 30 := by rw [ht.bidCursor]; exact win.bidHigh.trans (Nat.le_add_right _ _)
  have hmHigh : 3 ≤ t.index 31 := by rw [ht.maxCursor]; exact win.maxHigh.trans (Nat.le_add_right _ _)
  have rVal : t.data (t.index 29) = I.v e.1 e.2 :=
    (ht.dataFrame _ hvHigh).trans (by rw [ht.valCursor, ← hcell]; exact win.valuation e)
  have rBid : t.data (t.index 30) = poweredBid I W e :=
    (ht.dataFrame _ hbHigh).trans (by rw [ht.bidCursor, ← hoff]; exact win.bids e)
  have rMax : t.data (t.index 31) = V5Forest.poweredPrice I W e.2 :=
    (ht.dataFrame _ hmHigh).trans (by rw [ht.maxCursor, ← hoff]; exact win.maxima e)
  have rΦ : t.data 6 = Φ := (ht.dataFrame _ (by decide)).trans win.phiReg
  have rZero : t.data 7 = 0 := (ht.dataFrame _ (by decide)).trans win.zeroReg
  let u := loadEffect t
  have eLoad : Block.Eval (Memory.AllData P) loadBlock t 4 u :=
    load_eval P t ht.safe hbHigh hmHigh (by rw [rΦ, rBid]; exact products e)
  have hstop : u.index 24 = 0 := (ht.indexFrame _ (by simp [protectedIndex])).trans win.stop
  let v := if u.index 25 = 0 ∧ u.data 7 < u.data 0 ∧ u.data 1 < u.data 2 then hitEffect u else u
  obtain ⟨k, hk, ev⟩ := choose_eval P u eLoad.safe_end hstop
  let t' := advanceEffect v
  have eAdvance : Block.Eval (Memory.AllData P) advanceBlock v 3 t' := advance_eval P v ev.safe_end
  let z := t'.putIndex 27 (t'.index 27 + 1)
  have orig (r : ℕ) (h25 : r ≠ 25) (h26 : r ≠ 26) : v.index r = t.index r := by
    dsimp only [v]
    split <;> simp [hitEffect, h25, h26, u, loadEffect]
  have vc29 : v.index 29 = m.index 11 + j := (orig 29 (by decide) (by decide)).trans ht.valCursor
  have vc30 : v.index 30 = m.index 30 + j := (orig 30 (by decide) (by decide)).trans ht.bidCursor
  have vc31 : v.index 31 = m.index 31 + j := (orig 31 (by decide) (by decide)).trans ht.maxCursor
  have zFrame (r : ℕ) (hr : protectedIndex r) : z.index r = m.index r := by
    rcases hr with ⟨h25, h26, h27, h29, h30, h31⟩
    simp only [z, t', advanceEffect, Memory.putIndex_ne _ h27, Memory.putIndex_ne _ h29,
      Memory.putIndex_ne _ h30, Memory.putIndex_ne _ h31, orig r h25 h26]
    exact ht.indexFrame r ⟨h25, h26, h27, h29, h30, h31⟩
  have vData : v.data = u.data := by dsimp only [v]; split <;> rfl
  have zData (r : ℕ) (hr : 3 ≤ r) : z.data r = m.data r := by
    change v.data r = m.data r
    rw [vData]
    simpa [u, loadEffect, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
      using ht.dataFrame r hr
  have zFlag : z.index 25 = v.index 25 := by simp [z, t', advanceEffect]
  have zTarget : z.index 26 = v.index 26 := by simp [z, t', advanceEffect]
  have tBase : t.index 11 = m.index 11 := ht.indexFrame _ (by simp [protectedIndex])
  have zBase : z.index 11 = m.index 11 := zFrame _ (by simp [protectedIndex])
  have decision : (u.data 7 < u.data 0 ∧ u.data 1 < u.data 2) ↔ bad I Φ W e = true := by
    simp [u, loadEffect, rZero, rVal, rΦ, rBid, rMax, bad]
  have next : firstIn I Φ W (j + 1) =
      (firstIn I Φ W j).or (if bad I Φ W e then some e else none) := by
    simp only [firstIn, List.take_succ_eq_append_getElem hlen, List.find?_append, List.find?_singleton, e]
  have hs : Selected I z (firstIn I Φ W (j + 1)) := by
    cases hp : firstIn I Φ W j with
    | none =>
      have hu : u.index 25 = 0 := by
        change t.index 25 = 0
        simpa [hp] using ht.selection.1
      by_cases good : bad I Φ W e = true
      · have hv : v = hitEffect u := ite_eq_left ⟨hu, decision.mpr good⟩
        have hd : firstIn I Φ W (j + 1) = some e := by simp [next, hp, good]
        refine ⟨by simp [hd, zFlag, hv, hitEffect], fun p h => ?_⟩
        have heq : e = p := Option.some.inj (hd.symm.trans h)
        subst p
        rw [zTarget, hv]
        change t.index 29 = V5MaskRAM.cell I z e
        rw [ht.valCursor, cell_eq e zBase, hcell]
      · have hv : v = u := ite_eq_right (fun h => good (decision.mp h.2))
        have hd : firstIn I Φ W (j + 1) = none := by simp [next, hp, good]
        exact ⟨by simpa [hd, zFlag, hv] using hu, by simp [hd]⟩
    | some p =>
      have hflag : u.index 25 = 1 := by
        change t.index 25 = 1
        simpa [hp] using ht.selection.1
      have hv : v = u := ite_eq_right (fun h => (by decide : (1 : ℕ) ≠ 0) (hflag.symm.trans h.1))
      have hd : firstIn I Φ W (j + 1) = some p := by simp [next, hp, Option.or]
      refine ⟨by simpa [hd, zFlag, hv] using hflag, fun q h => ?_⟩
      have heq : p = q := Option.some.inj (hd.symm.trans h)
      subst q
      rw [zTarget, hv]
      exact (ht.selection.2 p hp).trans ((cell_eq p tBase).trans (cell_eq p zBase).symm)
  refine ⟨t', 4 + (k + 3), by omega, eLoad.seq (ev.seq eAdvance), ⟨?_, ?_, ?_, ?_, ?_, zData, zFrame, hs⟩⟩
  · exact eAdvance.safe_end.putIndex _ _
  · simp [t', advanceEffect, orig 27 (by decide) (by decide), ht.ctr]
  · simp [t', advanceEffect, vc29, Nat.add_assoc]
  · simp [t', advanceEffect, vc30, Nat.add_assoc]
  · simp [t', advanceEffect, vc31, Nat.add_assoc]

theorem scan_correct {I : Instance} {Φ : ℚ} {W : I.Agent → ℚ} {m : Mem}
    (P : ℚ → Prop) (safe : m.AllData P) (window : Window I Φ W m)
    (products : ∀ p, P (Φ * poweredBid I W p)) :
    ∃ k ≤ cost I, ∃ out, Block.Eval (Memory.AllData P) block m k out ∧
      fragment.Run P m (cost I) out ∧ Selected I out (V5Forest.poweredScan I Φ W) ∧
      (∀ j, 3 ≤ j → out.data j = m.data j) ∧
      ∀ j, protectedIndex j → out.index j = m.index j := by
  let t := m.putIndex 25 0
  have st : t.AllData P := safe.putIndex _ _
  have init : Inv I Φ W P m 0 (t.putIndex 27 0) := by
    refine ⟨st.putIndex _ _, by simp, by simp [t, window.cursor], by simp [t], by simp [t],
      fun _ _ => rfl, ?_, ?_⟩
    · intro r hr
      simp [t, hr.1, hr.2.2.1]
    · simp [firstIn, Selected, t]
  have invSpec (j : ℕ) (u : Mem) (h : Inv I Φ W P m j u) :
      u.AllData P ∧ u.index 27 = j ∧ u.index 28 = I.n * I.m :=
    ⟨h.safe, h.ctr, (h.indexFrame _ (by simp [protectedIndex])).trans window.size⟩
  obtain ⟨out, k, hk, loop, ho⟩ := Block.Eval.forRange_invariant 27 28 (I.n * I.m) 14
    (Inv I Φ W P m) t st init invSpec (fun _ hj _ ht => body_eval window products hj ht)
  have start := Block.Eval.op_addrConst m 25 0 safe st
  have run : Block.Eval (Memory.AllData P) block m (1 + k) out := start.seq loop
  have hcost : 1 + k ≤ cost I := by unfold cost; omega
  have done : firstIn I Φ W (I.n * I.m) = V5Forest.poweredScan I Φ W := by
    unfold firstIn V5Forest.poweredScan
    rw [List.take_of_length_le (V5Forest.scanEntries_length I).le]
    rfl
  exact ⟨1 + k, hcost, out, run, (Callable.Fragment.Run.ofBlock run).mono hcost,
    done ▸ ho.selection, ho.dataFrame, ho.indexFrame⟩

theorem selected_live {I : Instance} {s : Mask I} {Φ : ℚ}
    {W : I.Agent → ℚ} {m : Mem} {p : Pair I}
    (rep : V5MaskRAM.Rep I s m) (live : s ⊆ V5Eliminate.initial I)
    (hscan : V5Forest.poweredScan (V5Eliminate.working I s) Φ W = some p)
    (selected : Selected I m (some p)) :
    p ∈ s ∧ m.index 25 = 1 ∧ m.index 26 = V5MaskRAM.cell I m p := by
  have hp := (V5Forest.poweredScan_some hscan).1
  have hmem := (V5MaskRAM.rep_live_iff rep live p).mp (by rw [rep p]; exact hp)
  exact ⟨hmem, by simpa using selected.1, selected.2 p rfl⟩

theorem selected_miss {I : Instance} {F : SimpleGraph (V5Forest.Vertex I)}
    (f : V5Forest.Factors I) (hF : F ≤ V5Forest.retainedGraph I) (hnorm : f.Normalized F)
    (hpaths : V5Forest.BoundedPaths I F) {w estimate : I.Weights}
    (hw : I.Positive w) (he : I.Positive estimate) (hΦ : 1 < f.phi)
    {W : I.Agent → ℚ} (hW : ∀ i, (W i : ℝ) = estimate i ^ (I.n + 1))
    (lo : ∀ i, w i ≤ estimate i) (hi : ∀ i, estimate i ^ (I.n + 1) ≤ (f.phi : ℝ) * w i ^ (I.n + 1))
    {out : Mem} (selected : Selected I out (V5Forest.poweredScan I f.phi W)) :
    ∃ p : Pair I, 0 < I.v p.1 p.2 ∧ out.index 25 = 1 ∧ out.index 26 = V5MaskRAM.cell I out p ∧
      I.bid w p.1 p.2 < I.price w p.2 := by
  obtain ⟨p, hp, hb⟩ := V5Forest.poweredScan_correct f hF hnorm hpaths he hΦ hW
  refine ⟨p, (V5Forest.poweredScan_some hp).1, ?_, selected.2 p hp, ?_⟩
  · simpa [hp] using selected.1
  · exact V5Forest.powered_deletion_sound hw lo hi hb

end EF1FPO.V5DeleteScanRAM
