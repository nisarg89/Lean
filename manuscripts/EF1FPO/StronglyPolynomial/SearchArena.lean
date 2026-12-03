import EF1FPO.StronglyPolynomial.NativeSearchSetup
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Use the already computed limit stored at index 52. Conservative sizing
increases each capacity register by three for each possible ellipsoid step,
while leaving the actual iteration-zero geometry unchanged. -/

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open EF1FPO.V5NativeSearchSetup

namespace EF1FPO.StronglyPolynomial.SearchArena

def step : List Boot.AddressOp :=
  [.incr 69 69,.incr 69 69,.incr 69 69,.incr 71 71,.incr 71 71,.incr 71 71]

def fragment : Fragment := .ofBlock (.forRange 190 52 (Boot.program step))

instance : Fragment.FixedAccess fragment := by unfold fragment; infer_instance

theorem widen_correct (D M n W : ℕ) (m : Mem) (safe : Safe W m)
    (lim : m.index 52=V5EllipsoidNativeSearch.limit D M) (baseAt : m.index 69=base D M n 0)
    (capAt : m.index 71=cap D M n 0) :
    ∃ t, fragment.Run (fun q : ℚ => ratBits q ≤ W) m (9*V5EllipsoidNativeSearch.limit D M+2) t ∧
      t.index 69=base D M n (V5EllipsoidNativeSearch.limit D M) ∧
      t.index 71=cap D M n (V5EllipsoidNativeSearch.limit D M) ∧ t.data=m.data ∧
      (∀ i, i ≠ 69 → i ≠ 71 → i ≠ 190 → t.index i=m.index i) := by
  let L := V5EllipsoidNativeSearch.limit D M
  let P := fun q : ℚ => ratBits q ≤ W
  let I := fun j (u : Mem) => u.data=m.data ∧ u.index 190=j ∧
    u.index 69=base D M n 0+3*j ∧ u.index 71=cap D M n 0+3*j ∧
    ∀ i, i ≠ 69 → i ≠ 71 → i ≠ 190 → u.index i=m.index i
  have init : I 0 (m.putIndex 190 0) := by
    refine ⟨rfl,by simp,by simp [baseAt],by simp [capAt],?_⟩
    intro i _ _ h
    exact Memory.putIndex_ne m h 0
  obtain ⟨t,run,df,_,b,c,frame⟩ := Block.Eval.forRange_invariant_exact
    (safe := Memory.AllData P) (body := Boot.program step) 190 52 L 6 I m safe init
    (by
      intro j u h
      refine ⟨fun i => ?_,h.2.1,(h.2.2.2.2 52 (by decide) (by decide) (by decide)).trans lim⟩
      rw [congrFun h.1 i]
      exact safe i)
    (by
      intro j _ u ⟨ud,uj,ub,uc,uf⟩
      let v := Boot.applyOps step u
      have su : u.AllData P := fun i => by rw [congrFun ud i]; exact safe i
      have ev := Boot.ops_spec P step u su
      refine ⟨v,ev,by simpa [v] using ud,?_,?_,?_,?_⟩
      · simp [v,step,Boot.applyOps,Boot.AddressOp.apply,uj]
      · simp [v,step,Boot.applyOps,Boot.AddressOp.apply,ub]; omega
      · simp [v,step,Boot.applyOps,Boot.AddressOp.apply,uc]; omega
      · intro i h69 h71 h190
        simp [v,step,Boot.applyOps,Boot.AddressOp.apply,h69,h71,h190,uf i h69 h71 h190])
  have widened : base D M n L = base D M n 0+3*L := by
    unfold base V5EllipsoidSqrtBounds.gridExponent
    omega
  have total : cap D M n L = cap D M n 0+3*L := by
    unfold cap
    rw [widened]
    omega
  refine ⟨t,?_,b.trans widened.symm,c.trans total.symm,df,frame⟩
  have real : L*(6+3)+2=9*V5EllipsoidNativeSearch.limit D M+2 := by dsimp [L]; ring
  rw [← real]
  exact Fragment.Run.ofBlock run

end EF1FPO.StronglyPolynomial.SearchArena
