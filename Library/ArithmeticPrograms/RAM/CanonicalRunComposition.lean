/-
Portions copyright (c) 2026 Erik Demaine. Released under the Apache 2.0 license.
The phase boundary and virtual-input proofs specialize Complexitylib's canonical
composition compiler to individual successful runs with input-sensitive clocks.
-/
module
public import Complexitylib.Models.TuringMachine.Composition.Internal
import all Complexitylib.Models.TuringMachine.Composition.Internal.Tail
public import Complexitylib.Models.TuringMachine.OutputSemantics

@[expose] public section

set_option autoImplicit false
namespace FairDivision.Optimization.CanonicalRunComposition
open Complexity Complexity.TM
variable {nf ng k : ℕ}

private theorem reachesIn_startInvariant {n : ℕ} {tm : TM n}
    {t : ℕ} {c c' : Cfg n tm.Q} (hreach : tm.reachesIn t c c')
    (hin : c.input.StartInvariant)
    (hwork : ∀ i, (c.work i).StartInvariant)
    (hout : c.output.StartInvariant) :
    c'.input.StartInvariant ∧ (∀ i, (c'.work i).StartInvariant) ∧
      c'.output.StartInvariant := by
  induction hreach with
  | zero => exact ⟨hin, hwork, hout⟩
  | step hstep _ ih =>
      obtain ⟨hin1, hwork1, hout1⟩ := Tape.StartInvariant.step tm hstep hin hwork hout
      exact ih hin1 hwork1 hout1

/-- A phase-boundary work-tape action preserves the start invariant and moves
the head off the left-end marker. -/
private theorem transitionTape_boundary {t : Tape} (h : t.StartInvariant) :
    (transitionTape t).StartInvariant ∧ 1 ≤ (transitionTape t).head := by
  refine ⟨⟨?_, ?_⟩, one_le_head_transitionTape t h.1⟩
  · rw [transitionTape_cells t h.2]
    exact h.1
  · intro j hj
    rw [transitionTape_cells t h.2]
    exact h.2 j hj

/-- The input counterpart of `transitionTape_boundary`. -/
private theorem transitionInput_boundary {t : Tape} (h : t.StartInvariant) :
    (transitionInput t).StartInvariant ∧ 1 ≤ (transitionInput t).head := by
  refine ⟨⟨?_, ?_⟩, transitionInput_head_ge t h.1⟩
  · rw [transitionInput_cells]
    exact h.1
  · intro j hj
    rw [transitionInput_cells]
    exact h.2 j hj

/-- A blank output tape whose head is still at zero or one becomes the
canonical parked blank tape at a phase boundary. -/
private theorem transitionTape_blank_eq_parked {t : Tape}
    (hcells : t.cells = (Tape.init []).cells) (hhead : t.head ≤ 1) :
    transitionTape t = (Tape.init []).move Dir3.right := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhead with hzero | hone
  · have ht : t = Tape.init [] := Tape.ext hzero hcells
    subst ht
    rfl
  · have ht : t = (Tape.init []).move Dir3.right := by
      apply Tape.ext
      · exact hone
      · simpa only [Tape.move_cells] using hcells
    subst ht
    exact transitionTape_eq_self (by decide)


private theorem firstBoundary (tmF : TM nf) (ng : ℕ)
    (x y : List Bool) (S : ℕ) (run : tmF.ProducesInTime x y S) :
    ∃ (C : Cfg (compositionTapeCount nf ng) (compositionFirstTM tmF ng).Q)
      (t : ℕ),
      t ≤ S ∧
      (compositionFirstTM tmF ng).reachesIn t
        ((compositionFirstTM tmF ng).initCfg x) C ∧
      (compositionFirstTM tmF ng).halted C ∧
      (transitionTape (C.work (compositionRawOutputIdx nf ng))).HasOutput y ∧
      (transitionTape (C.work (compositionRawOutputIdx nf ng))).head ≤ t + 1 ∧
      transitionTape (C.work (compositionVirtualInputIdx nf ng)) =
        (Tape.init []).move Dir3.right ∧
      (∀ j : Fin ng,
        transitionTape (C.work (compositionSecondWorkIdx nf ng j)) =
          (Tape.init []).move Dir3.right) ∧
      (transitionInput C.input).StartInvariant ∧
      1 ≤ (transitionInput C.input).head ∧
      (∀ i, (transitionTape (C.work i)).StartInvariant ∧
        1 ≤ (transitionTape (C.work i)).head) ∧
      transitionTape C.output = (Tape.init []).move Dir3.right := by
  obtain ⟨c,t,ht,reach,halt,out⟩ := run
  obtain ⟨cR,hreachR,st,work,houtCells,houtHead⟩ := retargetOutput_reachesIn_init_boundary tmF x reach
  have hhaltR : tmF.retargetOutput.halted cR := st.trans halt
  have hrawR : (cR.work (Fin.last nf)).HasOutput y := by rw [work]; exact out
  obtain ⟨C, hreachC, hstateC, _hinputC, houtputC, hshapeC⟩ :=
    placeWorkTM_reachesIn_init_internal tmF.retargetOutput 0 (ng + 1) x hreachR
  have hreachFirst : (compositionFirstTM tmF ng).reachesIn t
      ((compositionFirstTM tmF ng).initCfg x) C := by
    simpa [compositionFirstTM] using hreachC
  have hhaltFirst : (compositionFirstTM tmF ng).halted C := by
    show C.state = (compositionFirstTM tmF ng).qhalt
    rw [hstateC]
    exact hhaltR
  have hrawC : (C.work (compositionRawOutputIdx nf ng)).HasOutput y := by
    rcases hshapeC with ht0 | hC
    · subst t
      cases hreachR
      cases hreachC
      simpa [compositionFirstTM, compositionRawOutputIdx, Cfg.init] using hrawR
    · erw [hC, compositionRawOutputIdx_eq_firstPlacedLast,
        placeWorkParkedCfg, placeWorkCfg_work_middle]
      exact hrawR
  have hvirtual : transitionTape (C.work (compositionVirtualInputIdx nf ng)) =
      (Tape.init []).move Dir3.right := by
    rcases hshapeC with ht0 | hC
    · subst t
      cases hreachC
      rfl
    · rw [hC]
      have hnot : ¬placeWorkInMiddle 0 (nf + 1)
          (compositionVirtualInputIdx nf ng) := by
        simp [placeWorkInMiddle, compositionVirtualInputIdx]
      change transitionTape
        ((placeWorkCfg tmF.retargetOutput 0 (ng + 1)
          (fun _ => (Tape.init []).move Dir3.right) cR).work
            (compositionVirtualInputIdx nf ng)) = _
      erw [placeWorkCfg_work_extra _ _ _ _ _ _ hnot]
      exact transitionTape_eq_self
        (t := (Tape.init []).move Dir3.right) (by decide)
  have hscratch : ∀ j : Fin ng,
      transitionTape (C.work (compositionSecondWorkIdx nf ng j)) =
        (Tape.init []).move Dir3.right := by
    intro j
    let idx := compositionSecondWorkIdx nf ng j
    change transitionTape (C.work idx) = _
    rcases hshapeC with ht0 | hC
    · subst t
      cases hreachC
      rfl
    · rw [hC]
      have hnot : ¬placeWorkInMiddle 0 (nf + 1) idx := by
        simp [placeWorkInMiddle, idx]
      change transitionTape
        ((placeWorkCfg tmF.retargetOutput 0 (ng + 1)
          (fun _ => (Tape.init []).move Dir3.right) cR).work idx) = _
      erw [placeWorkCfg_work_extra _ _ _ _ _ _ hnot]
      exact transitionTape_eq_self
        (t := (Tape.init []).move Dir3.right) (by decide)
  have hinvariants := reachesIn_startInvariant hreachFirst
    (Tape.StartInvariant.init_ofBool x)
    (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil
  have hinBoundary := transitionInput_boundary hinvariants.1
  have hworkBoundary : ∀ i, (transitionTape (C.work i)).StartInvariant ∧
      1 ≤ (transitionTape (C.work i)).head :=
    fun i => transitionTape_boundary (hinvariants.2.1 i)
  have hrawOutput :
      (transitionTape (C.work (compositionRawOutputIdx nf ng))).HasOutput y := by
    exact (Tape.hasOutput_congr
      (transitionTape_cells _ (hinvariants.2.1 _).2) y).mpr hrawC
  have hheads := head_le_of_reachesIn (compositionFirstTM tmF ng) hreachFirst
  have hrawHead :
      (transitionTape (C.work (compositionRawOutputIdx nf ng))).head ≤ t + 1 :=
    head_transitionTape_le (hinvariants.2.1 _).1 (hheads.2.2 _)
  have houtputParked : transitionTape C.output =
      (Tape.init []).move Dir3.right := by
    rw [houtputC]
    exact transitionTape_blank_eq_parked houtCells houtHead
  exact ⟨C, t, ht, hreachFirst, hhaltFirst, hrawOutput, hrawHead, hvirtual,
    hscratch, hinBoundary.1, hinBoundary.2, hworkBoundary, houtputParked⟩


private theorem outputNil (M : TM k)
    {y z : List Bool} {T : ℕ} (h : M.ProducesInTime y z T) (heq : M.qstart=M.qhalt) : z=[] := by
  obtain ⟨c', t, _ht, hreach, _hhalt, hout⟩ := h
  have hinit : M.halted (M.initCfg y) := by
    simpa [TM.halted, Cfg.isHalted] using heq
  have ht0 : t = 0 := by
    have hle := M.reachesIn_le_halt hreach
      (TM.reachesIn.zero : M.reachesIn 0 (M.initCfg y) (M.initCfg y)) hinit
    omega
  subst t
  cases hreach
  cases hy : z with
  | nil => rfl
  | cons bit bits =>
      have hcell := hout.1 0 (by simp [hy])
      simp [hy, Tape.init] at hcell
      exact (False.elim ((Γ.ofBool_ne_blank bit) hcell.symm))


private theorem virtualRun (M : TM k)
    {y z : List Bool} {T : ℕ} (run : M.ProducesInTime y z T) (realInput : Tape) :
    ∃ (c' : Cfg (k + 1) M.Q) (t : ℕ),
      t + (if M.qstart = M.qhalt then 0 else 1) ≤ T ∧
      (retargetInputStarted M).reachesIn t
        (retargetInputStartedCfg M y realInput) c' ∧
      (retargetInputStarted M).halted c' ∧
      c'.output.HasOutput z := by
  by_cases heq : M.qstart = M.qhalt
  · have hfy := outputNil M run heq
    refine ⟨retargetInputStartedCfg M y realInput, 0, ?_, .zero, ?_, ?_⟩
    · simp [heq]
    · show (retargetInputStarted M).qstart = (retargetInputStarted M).qhalt
      simp [retargetInputStarted, heq]
    · rw [hfy]
      simp [Tape.HasOutput, Tape.init, Tape.move]
  · obtain ⟨cM, t, ht, hreach, hhalt, hout⟩ := run
    have ht_ne : t ≠ 0 := by
      intro ht0
      subst t
      cases hreach
      exact heq hhalt
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_ne
    cases hreach with
    | step hstep hrest =>
        next cMid =>
          have hmid : cMid = startedCfg M y heq := by
            have hs : some cMid = some (startedCfg M y heq) := by
              rw [← hstep, step_initCfg_startedCfg M y heq]
            exact Option.some.inj hs
          subst cMid
          have hinitIn : Tape.StartInvariant (M.initCfg y).input :=
            Tape.StartInvariant.init_ofBool y
          have hinitWork : ∀ i, Tape.StartInvariant ((M.initCfg y).work i) :=
            fun _ => Tape.StartInvariant.init_nil
          have hinitOut : Tape.StartInvariant (M.initCfg y).output :=
            Tape.StartInvariant.init_nil
          obtain ⟨hinv, hworkInv, houtInv⟩ := Tape.StartInvariant.step M
            (step_initCfg_startedCfg M y heq) hinitIn hinitWork hinitOut
          obtain ⟨finalReal, hsim⟩ := retargetInput_reachesIn_of_reachesIn M hrest
            hinv hworkInv houtInv realInput
          let c' := retargetWrap M finalReal cM
          have hsim' : (retargetInputStarted M).reachesIn t'
              (retargetInputStartedCfg M y realInput) c' := by
            rw [retargetInputStartedCfg_eq_retargetWrap_internal M y realInput heq]
            exact retargetInputStarted_reachesIn_of_retargetInput_internal M hsim
          refine ⟨c', t', ?_, hsim', ?_, ?_⟩
          · simp [heq]
            omega
          · show cM.state = M.qhalt
            exact hhalt
          · show cM.output.HasOutput z
            exact hout


theorem compose {M : TM nf} {N : TM ng} {x y z : List Bool} {S T : ℕ}
    (hFirst : M.ProducesInTime x y S) (second : N.ProducesInTime y z T) :
    (compositionTM M N).ProducesInTime x z (4*S+11+T) := by
  obtain ⟨C, t, ht, hreachF, hhaltF, hrawOutput, hrawHead,
      hvirtual, hscratch, hinputInv, hinputHead, hworkBoundary,
      houtputParked⟩ :=
    firstBoundary M ng x y S hFirst
  let boundaryInput := transitionInput C.input
  let boundaryWork : Fin (compositionTapeCount nf ng) → Tape :=
    fun i => transitionTape (C.work i)
  let boundaryOutput := transitionTape C.output
  have htail := compositionTailTM_hoareTime_of_virtualRun_internal (nf:=nf) (G:=fun _=>T) N y (S+1)
    (fun out=>out.HasOutput z) (by
      intro inp
      obtain ⟨cfg,t,ht,run,halt,out⟩ := virtualRun N second inp
      exact ⟨cfg,t,by omega,run,halt,out⟩)
  obtain ⟨D, u, hu, hreachTail, hhaltTail, houtTail⟩ :=
    htail boundaryInput boundaryWork boundaryOutput (by
      refine ⟨hrawOutput, (hworkBoundary _).1, ?_, hvirtual, hscratch,
        houtputParked, hinputInv, hinputHead, ?_⟩
      · dsimp only [boundaryWork]
        omega
      · intro i
        exact hworkBoundary (compositionPrefixIdx nf ng i))
  let first := compositionFirstTM M ng
  let tail := compositionTailTM nf ng N
  let final := phase2Wrap first tail D
  refine ⟨final, t + 1 + u, ?_, ?_, ?_, ?_⟩
  · have hlength : y.length≤S := by
      obtain ⟨_,_,h,ac,_,o⟩ := hFirst
      exact (output_length_le_of_reachesIn ac o).trans h
    have hu' : u ≤ S + 1 + 2 * y.length + 9 + T := by
      omega
    change t + 1 + u ≤ 4 * S + 11 + T
    omega
  · have hreach := seqTM_reachesIn_of_reachesIn first tail
      hreachF hhaltF hreachTail
    simp [compositionTM, first, tail, final]
    exact hreach
  · show (compositionTM M N).halted final
    simpa [compositionTM, first, tail, final] using
      (phase2Wrap_halted_iff first tail D).2 hhaltTail
  · simpa [final, phase2Wrap, Function.comp_apply] using houtTail


end FairDivision.Optimization.CanonicalRunComposition
