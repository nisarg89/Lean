import EF1FPO.StronglyPolynomial.GridCell

/-! Assemble the checked physical grid evaluator into the exact bounded query
callback consumed by the native bit driver. -/
set_option autoImplicit false
namespace EF1FPO.GridTrialRows

open OAI.Optimization.LinearProgramming RAM RAM.Callable

def fragment : Fragment := ShortRows.row GridCell.fragment

instance : fragment.FixedAccess := by unfold fragment; infer_instance

theorem run (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (c : V5Grid.Solver.Primitive J → ℚ) (L : V5NativeCallback.Layout) (m : Memory ℚ)
    (B C Lcap N U H V W factor : ℕ)
    (cfg : ShortRows.Setup L m J.n B C Lcap N U H W)
    (grid : GridCell.Setup J b phi c L m C U H V W)
    (time : ShortRows.clock J.n N (GridCell.clock J) ≤ factor) :
    V5BoundedNativeTrial.BoundedRows (V5TrialDriver.replyGrid
      ((V5Grid.Solver.system J b phi).eval c) C (V5TrialDriver.biasBits J.n C))
      fragment B W L m factor := by
  exact ShortRows.run _ _ L m cfg (GridCell.run J b phi c L m C U H V W grid) time

end EF1FPO.GridTrialRows
