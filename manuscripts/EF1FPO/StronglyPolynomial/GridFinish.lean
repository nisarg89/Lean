import EF1FPO.StronglyPolynomial.GridNativeReadout
import EF1FPO.StronglyPolynomial.GridReadout

/-! Carry the exact accepted grid result to its public output, framing all
retained forest data and saved indexes. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridFinish
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (Mem Safe)
open NativePrimitiveNames (gridCount gridFactors)
open V5NativeShortQuery (Hit)
open V5ReplayPairRAM.TrialReplay.Layout (tape outputPorts)
open RuntimeWorkspace
open StrictCallFrame (savedIndex backupPointer)

theorem run (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (root W : ℕ)
    (anchor u t : Mem) (out : V5Exact.Output J.n (gridCount J))
    (centers : ∀ i, 0 < b i) (phiPos : 1≤phi)
    (floor : 64≤root) (cap : 1024≤limitCap (gridCount J) J.n) (safe : Safe W t)
    (count : anchor.index 552=J.n) (target : anchor.index 566=root)
    (source : anchor.index 668=factorBase root J.n+gridCount J)
    (report : V5NativeExactReadout.Readout (GridTrialPacket.gridSystem J b phi) (gridFactors J b phi)
      outputPorts (stableScalars (factorBase root J.n) (gridCount J) J.n J.m) stableIndices
      (Hit (tape J.n (gridCount J) (factorBase root J.n)) 260) anchor u t out) :
    ∃ v, GridReadout.fragment.Run (fun q => ratBits q≤W) t (7*J.n+5) v ∧
      IsGreatest {x | V5Grid.PoweredPostfixed J b phi x} (fun i => (v.data (root+i.val) : ℝ)) ∧
      (∀ i : J.Agent, v.data (root+i.val)=out.products i) ∧
      (∀ j, limitCap (gridCount J) J.n<j → (j<root ∨ j=root+J.n) → v.data j=anchor.data j) ∧
      (∀ j, savedIndex j ∨ j=backupPointer → v.index j=anchor.index j) := by
  let n := J.n
  let D := gridCount J
  let F := factorBase root n
  let S := stableScalars F D n J.m
  have rf : F=root+n+1 := rfl
  have idx (j : ℕ) (small : 289≤j) (stable : j ∈ stableIndexList) :
      t.index j=anchor.index j :=
    (report.products.indexFrame j (.inr (by change 280+8<j; omega))).trans
      (report.searchFrame.index j stable)
  have a552 := idx 552 (by decide) (by decide)
  have a566 := idx 566 (by decide) (by decide)
  have a668 := idx 668 (by decide) (by decide)
  have outAt : u.index 668=F+D :=
    (report.searchFrame.index 668 (by simp [stableIndices,stableIndexList])).trans source
  have rootAt : t.index 566=root := a566.trans target
  have values (i : J.Agent) : t.data (t.index 668+i.val)=out.products i := by
    have ti : t.index 668=u.index 668 := report.products.indexFrame 668 (by right; change 280+8<668; decide)
    rw [ti]
    exact report.values i
  obtain ⟨v,copy,optimal,words,ports⟩ := GridReadout.run J b phi centers phiPos out report.correct
    (fun q => ratBits q ≤ W) t safe (a552.trans count) values (rootAt.symm ▸ floor)
    (by rw [rootAt,a668,source]; change root+n ≤ F+D; omega)
  have greatest : IsGreatest {x | V5Grid.PoweredPostfixed J b phi x} (fun i => (v.data (root+i.val) : ℝ)) := by
    simpa only [rootAt] using optimal
  have eq (i : J.Agent) : v.data (root+i.val)=out.products i := by
    have ideal := NativePrimitiveNames.grid_solution J b phi centers phiPos out report.correct
    have equal : (fun i => (v.data (root+i.val) : ℝ)) = fun i => (out.products i : ℝ) :=
      le_antisymm (ideal.2 greatest.1) (greatest.2 ideal.1)
    exact Rat.cast_injective (congrFun equal i)
  refine ⟨v,copy,greatest,eq,?_,?_⟩
  · intro j hi bounded
    have hF : j<F := by omega
    have keep : j ∈ S := .inl ⟨hi,hF⟩
    have quiet : j<t.index 566 ∨ t.index 566+n≤j := by rw [rootAt]; omega
    have prior : j<u.index 668 := by rw [outAt]; omega
    have carry := report.products.dataFrame j (by change j≠312; omega) (by change j≠314; omega)
      (.inl prior)
    exact (words j (by omega) quiet).trans (carry.trans (report.searchFrame.scalar j keep))
  · intro j h
    have proof : (StrictCallFrame.slots.map Prod.snd).all
        (fun j => decide (450≤j ∧ j<484 ∧ j ∈ stableIndexList))=true := by decide
    have range : 450≤j ∧ j≤484 ∧ j ∈ stableIndexList := by
      cases h with
      | inl h =>
        obtain ⟨lo,hi,keep⟩ := of_decide_eq_true (List.all_eq_true.mp proof j h)
        exact ⟨lo,hi.le,keep⟩
      | inr h => subst j; decide
    have outside : j ∉ ([710,712,714,716]:List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    exact (ports j outside).trans (idx j (by omega) range.2.2)
end EF1FPO.StronglyPolynomial.GridFinish
