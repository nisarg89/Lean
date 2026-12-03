import EF1FPO.StronglyPolynomial.StrictCall
import EF1FPO.StronglyPolynomial.StrictEndpointService
import EF1FPO.StronglyPolynomial.ForestPlacement

/-! Frame the raw strict call in the concrete forest workspace. The endpoint
search's low scratch cannot affect the retained ratios, input, or forest header. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.ForestStrictSite
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (Mem)
open V5ParametricBracketRAM (Scratch)
open EndpointPass (root)
open StrictCallFrame (backupPointer)
open RuntimeWorkspace (limitCap factorBase)

local instance (j : ℕ) : Decidable (StrictCallFrame.outerIndex j) := by
  unfold StrictCallFrame.outerIndex
  infer_instance

local instance (j : ℕ) : Decidable (StrictCallFrame.savedIndex j) := by
  unfold StrictCallFrame.savedIndex
  infer_instance

def scratch (J : Instance) (anchor : Mem) (cap : ℕ) : Scratch :=
  StrictCallFrame.scratch (StrictCall.scratch J anchor cap) (anchor.index backupPointer)

structure At (J : Instance) (d : V5DecisionAlgorithm.Input J) (N M cap : ℕ) (anchor : Mem) : Prop where
  inputN : anchor.index 41 = N
  inputM : anchor.index 42 = M
  rows : anchor.index 8 = J.n
  cols : anchor.index 6 = J.m
  dimensions : J.n=N ∧ J.m≤N+M
  low : 1024 ≤ cap
  span : limitCap (NativePrimitiveNames.strictCount J) J.n ≤ cap
  valsHigh : cap < anchor.index 11
  rhoHigh : cap < anchor.index 13
  gaps : anchor.index 11+J.n*J.m ≤ anchor.index 45 ∧ anchor.index 13+J.n ≤ anchor.index 45 ∧
    anchor.index 45+J.n=anchor.index 46
  mapped : anchor.index backupPointer=anchor.index 46+J.n
  vals : ∀ (i : J.Agent) (g : J.Good), anchor.data (anchor.index 11+i.val*J.m+g.val)=J.v i g
  rho : ∀ i : J.Agent, anchor.data (anchor.index 13+i.val)=d.rho i
  phi : anchor.data 6=d.phi
  zero : anchor.data 7=0

theorem site {J : Instance} {d : V5DecisionAlgorithm.Input J} {N M cap : ℕ} {anchor : Mem}
    (input : At J d N M cap anchor) (i : J.Agent) (s : Mem)
    (keep : V5EndpointRAM.Frame root (scratch J anchor cap) J.n anchor s)
    (agent : s.index root.agent=i.val) :
    s.index backupPointer=anchor.index backupPointer ∧ s.data 7=0 ∧
    StrictCallFrame.Placement (StrictCall.scratch J anchor cap) s ∧
      ∀ u, StrictCallFrame.Saved s u →
        StrictCall.Reachable J d i N M cap u ∧ u.index 46=anchor.index 46 := by
  let F := factorBase (anchor.index 46) J.n
  obtain ⟨valEnd,rhoEnd,rootBase⟩ := input.gaps
  have capHigh := input.low
  have capVal := input.valsHigh
  have capRho := input.rhoHigh
  have rootHigh : cap<anchor.index 46 := by omega
  have fdef : F=anchor.index 46+J.n+1 := rfl
  have atBackup := input.mapped
  have prepRaw (j : ℕ) (lo : 450 ≤ j) (hi : j ≤ 484) (even : j%2=0) :
      ¬ (StrictCall.scratch J anchor cap).index j := by
    intro h
    apply h
    exact .inr (.inr (.inl ⟨lo,hi,even⟩))
  have keepBackup : s.index backupPointer = anchor.index backupPointer := by
    apply keep.index_eq
    have noRaw := prepRaw 484 (by decide) (by decide) (by decide)
    have noSaved : ¬ StrictCallFrame.savedIndex 484 := by decide
    simp [V5EndpointRAM.IndexWrite,V5EndpointRAM.LocalIndex,EndpointPass.root,EndpointPass.bracket,
      V5ParametricBracketRAM.indexWrites,V5ParametricBracketRAM.localIndex,StrictCallFrame.bracket,
      scratch,StrictCallFrame.scratch,backupPointer,noSaved,noRaw]
  have savedPermit (j : ℕ) (hj : StrictCallFrame.savedIndex j) :
      ¬ (StrictCall.scratch J anchor cap).index j := by
    have cert : (StrictCallFrame.slots.map Prod.snd).all
        (fun j => decide (450 ≤ j ∧ j ≤ 484 ∧ j%2=0)) = true := by decide
    obtain ⟨lo,hi,ev⟩ := of_decide_eq_true (List.all_eq_true.mp cert j hj)
    exact prepRaw j lo hi ev
  have place : StrictCallFrame.Placement (StrictCall.scratch J anchor cap) s := by
    refine ⟨by rw [keepBackup,atBackup]; omega,?_,prepRaw 484 (by decide) (by decide) (by decide),savedPermit⟩
    rw [keepBackup,atBackup]
    change ¬ ((anchor.index 46+J.n ≤ cap ∧ _) ∨ F ≤ anchor.index 46+J.n)
    omega
  have dataKeep (j : ℕ) (low : j=6 ∨ j=7 ∨ (cap<j ∧ j<anchor.index 46)) :
      s.data j=anchor.data j := by
    apply keep.data_eq
    intro h
    change (V5ParametricBracketRAM.localData EndpointPass.root.bracket j ∨
      (j=anchor.index backupPointer ∨
         ((j≤cap ∧ ¬V5ParametricBracketRAM.localData StrictCall.bracket j) ∨ F≤j)) ∧ j≠6 ∧ j≠7) ∨
      ∃ k : Fin J.n, j=anchor.index 46+k.val at h
    rcases h with (h|h)|⟨k,h⟩
    · have h' : 480 ≤ j ∧ j < 489 := h
      omega
    · omega
    · have klt := k.isLt
      omega
  have indexKeep (j : ℕ) (lo : j<244) (outer : StrictCallFrame.outerIndex j) :
      s.index j=anchor.index j := by
    apply keep.index_eq
    intro h
    change (V5ParametricBracketRAM.localIndex EndpointPass.root.bracket j ∨
      (StrictCallFrame.savedIndex j ∨ (StrictCall.scratch J anchor cap).index j) ∧ ¬ StrictCallFrame.outerIndex j) ∨
      (j=246 ∨ j=244) at h
    rcases h with (h|h)|h
    · have h' : 500 ≤ j ∧ j < 508 := h
      omega
    · exact h.2 outer
    · omega
  refine ⟨keepBackup,(dataKeep 7 (.inr (.inl rfl))).trans input.zero,place,?_⟩
  intro u saved
  have header (j : ℕ) (hj : j<244) (outer : StrictCallFrame.outerIndex j)
      (no : ¬ StrictCallFrame.savedIndex j) : u.index j=anchor.index j :=
    (saved.frame.index_eq j no).trans (indexKeep j hj outer)
  have u41 := header 41 (by decide) (by decide) (by decide)
  have u42 := header 42 (by decide) (by decide) (by decide)
  have u8 := header 8 (by decide) (by decide) (by decide)
  have u6 := header 6 (by decide) (by decide) (by decide)
  have u11 := header 11 (by decide) (by decide) (by decide)
  have u13 := header 13 (by decide) (by decide) (by decide)
  have u45 := header 45 (by decide) (by decide) (by decide)
  have u46 := header 46 (by decide) (by decide) (by decide)
  have uAgent : u.index 246=i.val := (saved.frame.index_eq 246 (by decide)).trans agent
  have saveWord : s.index backupPointer=anchor.index 46+J.n := keepBackup.trans atBackup
  have uData (j : ℕ) (low : j=6 ∨ j=7 ∨ (cap<j ∧ j<anchor.index 46)) : u.data j=anchor.data j :=
    (saved.frame.data_eq j (by rw [saveWord]; omega)).trans (dataKeep j low)
  refine ⟨⟨u41.trans input.inputN,u42.trans input.inputM,u8.trans input.rows,u6.trans input.cols,uAgent,
    input.dimensions,input.span,by rw [u11]; exact capVal,by rw [u13]; exact capRho,
    by rw [u46]; omega,by rw [u11,u45]; exact valEnd,by rw [u13,u45]; exact rhoEnd,
    by rw [u45]; omega,by rw [u45,u46,rootBase],?_,?_,
    (uData 6 (.inl rfl)).trans input.phi,?_⟩,u46⟩
  · intro a g
    have h := V5GridGainsRAM.flatten_lt a.isLt g.isLt
    rw [u11,uData _ (.inr (.inr ⟨by omega,by omega⟩))]
    exact input.vals a g
  · intro a
    have h := a.isLt
    rw [u13,uData _ (.inr (.inr ⟨by omega,by omega⟩))]
    exact input.rho a
  · rw [u46,←saveWord,saved.phi,dataKeep 6 (.inl rfl),input.phi]

theorem callSite {J : Instance} {d : V5DecisionAlgorithm.Input J} {N M cap : ℕ} {anchor : Mem}
    (input : At J d N M cap anchor) : StrictEndpointService.Site J d N M cap anchor := by
  refine ⟨fun i s frame cursor => (site input i s frame cursor).1,
    fun i s frame cursor => (site input i s frame cursor).2.1,
    fun i s frame cursor => (site input i s frame cursor).2.2.1,
    fun i s u frame cursor saved => (site input i s frame cursor).2.2.2 u saved⟩

theorem protected_header {j : ℕ} (h : V5CeilingPassRAM.staysIndex ForestPlacement.held j) :
    j < 244 ∧ StrictCallFrame.outerIndex j := by
  simp only [V5CeilingPassRAM.staysIndex,ForestPlacement.held,Set.mem_insert_iff,Set.mem_singleton_iff,
    List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) |
    (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem placement {J : Instance} {d : V5DecisionAlgorithm.Input J} {N M cap : ℕ} {anchor : Mem}
    (input : At J d N M cap anchor) (D : Set ℕ)
    (retained : ∀ j ∈ D, cap < j ∧ j < anchor.index 45) :
    EndpointPass.Placement J (scratch J anchor cap) D ForestPlacement.held anchor := by
  let S := scratch J anchor cap
  let L := EndpointPass.root.bracket
  let F := factorBase (anchor.index 46) J.n
  have exactL : StrictCall.bracket = L := rfl
  obtain ⟨valEnd,rhoEnd,rootAt⟩ := input.gaps
  have capHigh := input.low
  have capRho := input.rhoHigh
  have capVal := input.valsHigh
  have capRoot : cap < anchor.index 46 := by omega
  have bAt := input.mapped
  have fAt : F=anchor.index 46+J.n+1 := rfl
  have sav (j : ℕ) (hj : StrictCallFrame.savedIndex j) : j ≤ 482 := by
    have all : (StrictCallFrame.slots.map Prod.snd).all (fun j => decide (j ≤ 482)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all j hj)
  have dataS (j : ℕ) (h : cap < j) (before : j < anchor.index 46+J.n) : ¬ S.data j := by
    intro k
    change (j=anchor.index backupPointer ∨ ((j ≤ cap ∧ _) ∨ F ≤ j)) ∧ _ at k
    omega
  have dataFree (j : ℕ) (lo : cap < j) (hi : j < anchor.index 46) :
      ¬ V5EndpointRAM.DataWrite root S J.n anchor j := by
    intro h
    rcases h with (same | raw) | ⟨i,tape⟩
    · change 480 ≤ j ∧ j < 489 at same
      omega
    · exact dataS j lo (by omega) raw
    · change j=anchor.index 46+i.val at tape
      omega
  have idxFree (j : ℕ) (lo : j < 244) (outer : StrictCallFrame.outerIndex j) :
      ¬ V5EndpointRAM.IndexWrite root S j := by
    intro bad
    rcases bad with (inside|hs) | related
    · change 500 ≤ j ∧ j < 508 at inside
      omega
    · exact hs.2 outer
    · change j=246 ∨ j=244 at related
      omega
  have layout : V5EndpointRAM.Placement root S J.n anchor := by
    constructor
    · constructor
      · intro j inside scratch
        change 480 ≤ j ∧ j < 489 at inside
        change (j=anchor.index backupPointer ∨
          ((j ≤ cap ∧ ¬V5ParametricBracketRAM.localData StrictCall.bracket j) ∨ F ≤ j)) ∧
          j ≠ 6 ∧ j ≠ 7 at scratch
        rcases scratch.1 with e | ⟨_,no⟩ | e
        · omega
        · exact no (by exact inside)
        · omega
      · intro j inside scratch
        have w : 500 ≤ j ∧ j < 508 := inside
        rcases scratch.1 with old|raw
        · have h := sav j old
          omega
        · exact raw (.inr (.inr (.inr (exactL.symm ▸ inside))))
    · decide
    · intro j related bad
      change j=246 ∨ j=244 at related
      rcases bad with localB | scratch
      · change 500 ≤ j ∧ j < 508 at localB
        omega
      · rcases scratch.1 with old|raw
        · rcases related with rfl | rfl
          · exact (show ¬ StrictCallFrame.savedIndex 246 by decide) old
          · exact (show ¬ StrictCallFrame.savedIndex 244 by decide) old
        · rcases related with rfl | rfl
          · exact raw (.inr (.inl rfl))
          · exact raw (.inl rfl)
    · exact idxFree 8 (by decide) (by decide)
    · exact idxFree 46 (by decide) (by decide)
    · intro i bad
      change V5ParametricBracketRAM.localData L (anchor.index 46+i.val) ∨
        S.data (anchor.index 46+i.val) at bad
      rcases bad with loc | poke
      · change 480 ≤ anchor.index 46+i.val ∧ anchor.index 46+i.val < 489 at loc
        omega
      · exact dataS _ (by omega) (by have h := i.isLt; omega) poke
  have lowFree (j : ℕ) (h : j=6 ∨ j=7) : ¬ V5EndpointRAM.DataWrite root S J.n anchor j := by
    intro bad
    rcases bad with (related|scratch) | ⟨i,tape⟩
    · change 480 ≤ j ∧ j < 489 at related
      omega
    · exact h.elim scratch.2.1 scratch.2.2
    · change j=anchor.index 46+i.val at tape
      omega
  refine ⟨layout,by omega,rhoEnd,rootAt.symm,valEnd,by omega,?_,?_,?_,?_,?_,?_,
    idxFree 45 (by decide) (by decide),lowFree 6 (.inl rfl),lowFree 7 (.inr rfl)⟩
  · intro j member
    have r := retained j member
    exact ⟨by omega,r.2⟩
  · intro j hj
    have r := (protected_header hj).1
    change j ≠ 248 ∧ j ≠ 249 ∧ j ≠ 250 ∧ j ≠ 251
    omega
  · intro i
    have ii := i.isLt
    exact dataFree _ (by omega) (by omega)
  · intro p
    have sizes := V5GridGainsRAM.flatten_lt p.1.isLt p.2.isLt
    unfold V5MaskRAM.cell
    exact dataFree _ (by omega) (by omega)
  · intro j member
    obtain ⟨lo,hi⟩ := retained j member
    exact dataFree j lo (by omega)
  · intro j hj
    exact idxFree j (protected_header hj).1 (protected_header hj).2

end EF1FPO.StronglyPolynomial.ForestStrictSite
