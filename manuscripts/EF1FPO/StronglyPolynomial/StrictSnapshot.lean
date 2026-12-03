import EF1FPO.StronglyPolynomial.StrictPrepare
import EF1FPO.StronglyPolynomial.StrictReference

/-! The new recorder contents induce a virtual snapshot of the same prepared
geometry. The native path reader can use this snapshot without executing the
bit controller a second time. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace EF1FPO.StronglyPolynomial.StrictSnapshot

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (Mem layout)
open V5NativeShortQuery (saved Snap)
open V5NativeCallback (Layout)
open StrictTrialRows (reference index_reference data_reference)
open RuntimeWorkspace

theorem prepared {n D k B W : ℕ} {q : Fin D → ℚ} {L : Layout} {S : Set ℕ} {old a : Mem}
    (prep : TrialPreparation.Result (n:=n) q L k B W S (saved old) a)
    (pointer : a.index 690=old.index 690) (high : 65≤old.index 690) (low : a.index 82 ≤ a.index 690)
    (away : old.index 690∉S) (slot : Option ℕ) (roots : List ℚ) :
    TrialPreparation.Result (n:=n) q L k B W S (saved (reference old slot roots)) (reference a slot roots) := by
  let v := reference a slot roots
  let u := reference old slot roots
  have atV (j : ℕ) (h₁ : j ≠ 686) (h₂ : j ≠ 688) : v.index j=a.index j :=
    index_reference _ _ _ _ h₁ h₂
  have p690 : a.index 690=old.index 690 := pointer
  have atVlow (j : ℕ) (h : j < 686) : v.index j=a.index j :=
    atV j (by omega) (by omega)
  have hd (j : ℕ) (free : j ≠ old.index 690) : v.data j=a.data j :=
    data_reference _ _ _ _ (by rwa [pointer])
  have hu (j : ℕ) (free : j ≠ old.index 690) : (saved u).data j=(saved old).data j :=
    data_reference _ _ _ _ free
  have hdSame : (saved u).data (old.index 690)=v.data (old.index 690) := by
    simp [saved,u,v,reference,pointer]
  have savedLow (j : ℕ) (a : j≠686) (b : j≠688) : (saved u).index j=(saved old).index j := by
    simp [saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,u,reference,a,b,
      V5EllipsoidNativeSearch.ports,Memory.putIndex,Memory.putData,Function.update_apply]
  have savedSame (j : ℕ) (hj : j=686 ∨ j=688) : (saved u).index j=v.index j := by
    rcases hj with rfl|rfl <;> simp [saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,u,v,reference]
  have sc : V5ShortScaleRAM.Entry q v k (V5ShortScaleRAM.gridAt D k) n := by
    obtain ⟨a0,a86,a80,a76,l6,cost,coeff⟩ := prep.point.scale
    simp only [V5ShortScaleRAM.Entry,atVlow 0 (by decide),atVlow 86 (by decide),atVlow 80 (by decide),
      atVlow 76 (by decide),atVlow 6 (by decide),atVlow 82 (by decide)]
    refine ⟨a0,a86,a80,a76,l6,cost,?_⟩
    intro j
    have jl := j.isLt
    have free : a.index 6+j.val ≠ old.index 690 := by rw [←pointer]; omega
    exact (hd _ free).trans (coeff j)
  refine ⟨⟨StrictReference.workspace prep.point.workspace slot roots,prep.point.saveCosts,
    prep.point.saveIter,prep.point.saveStop,?_,sc,prep.point.wide,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · change v.index 82+D ≤ L.send
    rw [atVlow 82 (by decide)]
    exact prep.point.costRoom
  · intro j hj
    change L.dataLo ≤ j ∧ j < L.send ∧ j ≠ 64 ∧ V5ShortScaleRAM.Outside (v.index 82) D j
    rw [atVlow 82 (by decide)]
    exact prep.point.hold j hj
  · intro j hj
    have free := ne_of_mem_of_not_mem hj away
    exact (hd _ free).trans ((prep.point.scalarFrame j hj).trans (hu _ free).symm)
  · change v.index 110=k ∧ v.index 112=V5EllipsoidNativeSearch.horizon D (V5NativeShortQuery.capM n)
    rw [atVlow 110 (by decide),atVlow 112 (by decide)]
    exact prep.point.controls
  · rw [atVlow 82 (by decide),savedLow 82 (by decide) (by decide)]
    exact prep.costBase
  · exact (atVlow 74 (by decide)).trans prep.replyBase
  · exact (atVlow 102 (by decide)).trans prep.bias
  · intro j hj free
    rw [atVlow j (by omega),prep.stable j hj free]
    have a : j≠686 := by omega
    have b : j≠688 := by omega
    change (ShortPacking.preparedHeaders (saved old)).index j =
      (ShortPacking.preparedHeaders (saved u)).index j
    simp [ShortPacking.preparedHeaders,ShortPacking.saveOps,ShortPacking.geometrySave,
      Boot.applyOps,Boot.AddressOp.apply,Memory.putIndex,Function.update_apply,savedLow j a b,savedLow]
  · intro j hj
    by_cases a : j=686
    · exact (savedSame j (.inl a)).symm
    by_cases b : j=688
    · exact (savedSame j (.inr b)).symm
    rw [atV j a b,savedLow j a b]
    exact prep.high j hj
  · intro j j3 j4
    by_cases h : j=old.index 690
    · subst j
      exact hdSame.symm
    exact (hd _ h).trans ((prep.data j j3 j4).trans (hu _ h).symm)


theorem ready {n D k : ℕ} {r : Fin D → ℚ} {G : V5NativeShortQuery.System n D}
    {R : V5NativeShortQuery.Roster n D} {old : Mem}
    (geo : V5EllipsoidNativeSearch.Ready r (V5NativeShortQuery.source G R) (layout D) k old)
    (apart : limitCap D n < old.index 690) (slot : Option ℕ) (roots : List ℚ) :
    V5EllipsoidNativeSearch.Ready r (V5NativeShortQuery.source G R) (layout D) k (reference old slot roots) := by
  have cap : (layout D).C ≤ limitCap D n := by
    unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base layout V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  have ia (j : ℕ) (lt : j < 686) : (reference old slot roots).index j=old.index j :=
    index_reference _ _ _ _ (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · simpa only [V5EllipsoidStepRAM.Addresses,ia 0 (by decide),ia 3 (by decide),ia 4 (by decide),ia 5 (by decide),
      ia 6 (by decide),ia 7 (by decide),ia 8 (by decide),ia 40 (by decide),ia 41 (by decide),ia 42 (by decide),
      ia 43 (by decide),ia 44 (by decide)] using geo.1
  · rw [←geo.2.1]
    funext i j
    unfold V5EllipsoidStepRAM.matrix
    apply data_reference
    have u := Nat.mul_le_mul_right D i.isLt
    rw [Nat.succ_mul] at u
    have a := j.isLt
    have lay : (layout D).A+D*D≤(layout D).C := by unfold layout; dsimp; omega
    omega
  · rw [←geo.2.2]
    funext i
    unfold V5EllipsoidStepRAM.center
    apply data_reference
    have lt := i.isLt
    have lay : (layout D).c+D=(layout D).C := rfl
    omega


theorem resident {n D F m : ℕ} {anchor old : Mem}
    (held : SolverResidence.Resident F D n m anchor old) (apart : old.index 690∉stableScalars F D n m)
    (slot : Option ℕ) (roots : List ℚ) :
    SolverResidence.Resident F D n m anchor (reference old slot roots) := by
  refine ⟨?_,?_⟩
  · intro j hj
    exact (data_reference _ _ _ _ (ne_of_mem_of_not_mem hj apart)).trans (held.scalar j hj)
  · intro j hj
    have disj : j≠686 ∧ j≠688 := by
      have s : j∈stableIndexList := hj
      have a : 686 ∉ stableIndexList := by decide
      have b : 688 ∉ stableIndexList := by decide
      exact ⟨ne_of_mem_of_not_mem s a,ne_of_mem_of_not_mem s b⟩
    exact (index_reference _ _ _ _ disj.1 disj.2).trans (held.index j hj)


end EF1FPO.StronglyPolynomial.StrictSnapshot
