import EF1FPO.StronglyPolynomial.RuntimeWorkspace

/-! Assemble native search setup and the short callback header after the true
rational operand loader. Reuse the fixed address, arena and workspace proofs. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.SolverLaunch
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open RuntimeWorkspace
open V5NativeSearchSetup (Mem Inputs Safe cap base layout Descriptors)

def fragment : Fragment := SearchEntry.fragment.seq RuntimeWorkspace.route

def highPorts : List ℕ := [244,246,550,552,554,556,558,560,562,566,570,572,574,576,578,
  588,590,592,594,604,606,674,676,678,680,682,684,686,688,690,694,700,702,704,706,718,720,722,724,726,728]

structure Ready (F D n m X : ℕ) (anchor loaded t : Mem) : Prop where
  work : V5EllipsoidNativeSearch.Work D (2*n+2) (layout D)
    (base D (2*n+2) n (V5EllipsoidNativeSearch.limit D (2*n+2))) (limitCap D n)
    (stableScalars F D n m) stableIndices
  step : V5EllipsoidStepRAM.Addresses D (2*n+2) 0 (layout D) t
  quota : t.index 85=V5EllipsoidNativeSearch.horizon D (2*n+2)
  center : t.index 6=(layout D).c
  agents : t.index 76=n
  costs : t.index 82=RuntimeWorkspace.costs F D n
  sender : t.index 66=send F D n m
  receiver : t.index 68=receive F D n m X
  affine : t.index 96=24*X+1
  decode : t.index 104=anchor.index 678
  aliases : SearchEntry.Aliases D n F t
  trial : ∀ B ≤ X, TrialPreparation.Raw (callback F D n m X) n D B t (stableScalars F D n m)
  frames : ∀ i ∈ stableScalars F D n m, t.data i=loaded.data i
  ports : ∀ j ∈ highPorts, t.index j=anchor.index j
  baseAt : t.index 69=base D (2*n+2) n (V5EllipsoidNativeSearch.limit D (2*n+2))
  capAt : t.index 71=limitCap D n
  factorAt : t.index 236=F
  protectedIndex : ∀ j, 450 ≤ j → j < 485 → t.index j=loaded.index j

instance : fragment.FixedAccess := by unfold fragment; infer_instance

theorem fragment_correct (grid : Bool) (n m root val rho weight X W : ℕ) (s a loaded : Mem)
    (physical : Placement grid n m root val rho weight X s a)
    (h0 : ∀ j ∈ highPorts, loaded.index j=a.index j)
    (entry : Inputs (dimension grid n m) (2*n+2) n 0 (factorBase root n) 0 loaded)
    (wide : V5NativeSearchSetup.quotaWidth (dimension grid n m) (2*n+2) ≤ W) (safe : Safe W loaded)
    (apart : limitCap (dimension grid n m) n < factorBase root n) :
    let D := dimension grid n m
    ∃ t, fragment.Run (fun q : ℚ => ratBits q ≤ W) loaded
      (V5NativeSearchSetup.timePolynomial.eval (D+(2*n+2)+n)+9*V5EllipsoidNativeSearch.limit D (2*n+2)+18) t ∧
      Ready (factorBase root n) D n m X a loaded t := by
  let D := dimension grid n m
  let F := factorBase root n
  let S := stableScalars F D n m
  let I := stableIndices
  have ha : limitCap D n < F := apart
  have dim : 2 ≤ D := by unfold D dimension; omega
  obtain ⟨upper,slots⟩ := stability (m := m) ha
  obtain ⟨u,entryRun,ready⟩ := SearchEntry.fragment_correct D (2*n+2) n F 0 W S I loaded dim (by omega)
    entry wide safe ha upper slots
  obtain ⟨t,routeRun,h66,h68,h96,h104,td,tix⟩ := RuntimeWorkspace.route_correct u W entryRun.safe_end
  have writes (i : ℕ) (hi : i ∈ highPorts) : 232 ≤ i ∧ i < 1024 ∧ ¬ SearchEntry.aliasWritten i := by
    letI (j : ℕ) : Decidable (SearchEntry.aliasWritten j) := by unfold SearchEntry.aliasWritten; infer_instance
    have all : highPorts.all (fun j => decide (232 ≤ j ∧ j < 1024 ∧ ¬ SearchEntry.aliasWritten j))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all i hi)
  have floor : 1024 ≤ (layout D).a := by simp [layout,V5NativeSearchSetup.matrixOrigin]
  have far : 1024 ≤ F := by
    have h : (layout D).a ≤ limitCap D n := by
      unfold limitCap cap base layout
      dsimp
      omega
    exact floor.trans (h.trans ha.le)
  have beforeRoute (i : ℕ) (hi : i ∈ highPorts) : u.index i=a.index i := by
    obtain ⟨lo,h,notAlias⟩ := writes i hi
    have out : ¬ V5NativeSearchSetup.indexWritten D n F i := by
      unfold V5NativeSearchSetup.indexWritten
      omega
    exact (ready.index i out notAlias).trans (h0 i hi)
  have preservedPorts (i : ℕ) (hi : i ∈ highPorts) : t.index i=a.index i := by
    have lo := (writes i hi).1
    exact (tix i (by omega) (by omega) (by omega) (by omega)).trans (beforeRoute i hi)
  have sendAt : t.index 66=send F D n m := h66.trans ((beforeRoute 674 (by decide)).trans physical.send)
  have recAt : t.index 68=receive F D n m X := h68.trans ((beforeRoute 676 (by decide)).trans physical.recv)
  have expAt : t.index 96=24*X+1 := h96.trans ((beforeRoute 680 (by decide)).trans physical.floorExp)
  have decAt : t.index 104=a.index 678 := h104.trans (beforeRoute 678 (by decide))
  have atStep : V5EllipsoidStepRAM.Addresses D (2*n+2) 0 (layout D) t := by
    simpa only [V5EllipsoidStepRAM.Addresses,tix 0 (by decide) (by decide) (by decide) (by decide),
      tix 3 (by decide) (by decide) (by decide) (by decide),tix 4 (by decide) (by decide) (by decide) (by decide),
      tix 5 (by decide) (by decide) (by decide) (by decide),tix 6 (by decide) (by decide) (by decide) (by decide),
      tix 7 (by decide) (by decide) (by decide) (by decide),tix 8 (by decide) (by decide) (by decide) (by decide),
      tix 40 (by decide) (by decide) (by decide) (by decide),tix 41 (by decide) (by decide) (by decide) (by decide),
      tix 42 (by decide) (by decide) (by decide) (by decide),tix 43 (by decide) (by decide) (by decide) (by decide),
      tix 44 (by decide) (by decide) (by decide) (by decide)] using ready.step
  have quotaAt : t.index 85=V5EllipsoidNativeSearch.horizon D (2*n+2) :=
    (tix 85 (by decide) (by decide) (by decide) (by decide)).trans ready.quota
  have nAt : t.index 76=n := (tix 76 (by decide) (by decide) (by decide) (by decide)).trans ready.agents
  have cAt : t.index 82=RuntimeWorkspace.costs F D n :=
    (tix 82 (by decide) (by decide) (by decide) (by decide)).trans ready.ordinary.costs
  have centerAt : t.index 6=(layout D).c := atStep.2.2.2.2.1
  have factorsIncluded : SearchEntry.stableData F D S = S := by
    unfold SearchEntry.stableData
    apply Set.union_eq_left.mpr
    intro j hj
    exact .inr (.inl hj)
  have hs := ready.work
  rw [factorsIncluded] at hs
  have frames (i : ℕ) (hi : i ∈ S) : t.data i=loaded.data i :=
    (congrFun td i).trans (ready.data i (by simpa only [factorsIncluded] using hi))
  have copied : SearchEntry.Aliases D n F t :=
    ⟨(tix 610 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.factor,
      (tix 666 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.primitive,
      (tix 612 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.left,
      (tix 614 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.right,
      (tix 600 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.headerLeft,
      (tix 602 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.headerRight,
      (tix 616 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.rowLeft,
      (tix 618 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.rowRight,
      (tix 660 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.primEnd,
      (tix 662 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.leftEnd,
      (tix 664 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.rightEnd,
      (tix 668 (by decide) (by decide) (by decide) (by decide)).trans ready.aliases.output⟩
  have run : fragment.Run (fun q : ℚ => ratBits q ≤ W) loaded
      (V5NativeSearchSetup.timePolynomial.eval (D+(2*n+2)+n)+9*V5EllipsoidNativeSearch.limit D (2*n+2)+18) t := by
    simpa only [fragment,Nat.add_assoc,show (14+4 : ℕ)=18 from rfl] using entryRun.seq routeRun
  refine ⟨t,run,hs,atStep,quotaAt,centerAt,nAt,cAt,sendAt,recAt,expAt,decAt,copied,
    fun B hB => RuntimeWorkspace.raw t ha hB centerAt sendAt recAt nAt cAt,frames,preservedPorts,
    (tix 69 (by decide) (by decide) (by decide) (by decide)).trans ready.baseReg,
    (tix 71 (by decide) (by decide) (by decide) (by decide)).trans ready.capReg,
    (tix 236 (by decide) (by decide) (by decide) (by decide)).trans ready.raw,?_⟩
  intro j hj hk
  have outside : ¬ V5NativeSearchSetup.indexWritten D n F j := by
    unfold V5NativeSearchSetup.indexWritten
    omega
  have notAlias : ¬ SearchEntry.aliasWritten j := by
    simp [SearchEntry.aliasWritten]
    omega
  exact (tix j (by omega) (by omega) (by omega) (by omega)).trans
    (ready.index j outside notAlias)

end EF1FPO.StronglyPolynomial.SolverLaunch
