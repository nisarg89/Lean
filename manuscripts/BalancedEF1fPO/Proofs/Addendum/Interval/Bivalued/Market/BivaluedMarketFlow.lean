import OAI.Optimization.LinearProgramming.PriceGame.MarketInitializeBridge
import OAI.Optimization.LinearProgramming.PriceGame.MarketAugmentMachineSolution

/-! The unit-supply assignment solver as a charged, oracle-free bit program. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedMarketFlow
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming
open PriceGame.Market

def run (x : InitializeMachine.Input) : List ℕ :=
  (Augment.Machine.execute (InitializeMachine.initialWord x)).1

noncomputable def program : Procedure InitializeMachine.inputCode (listCode Nat.bits) run := by
  exact (first (listCode Nat.bits) (prodCode FlowMachine.Rows.ilist FlowMachine.Rows.ilist)).comp
    (Augment.Machine.solveP.comp InitializeMachine.initializeP)

theorem unit_exact {m g : ℕ} (I : Augment.Input m g) :
    run (InitializeMachine.typed I 1 (fun _ => 1)) =
      FlowMachine.packedFlow (I.solve (fun _ => 1)).flow := by
  let D := InitializeMachine.grid (FlowMachine.packedCells (bid I.intercept))
  have init : InitializeMachine.initialWord (InitializeMachine.typed I 1 (fun _ => 1)) =
      (List.ofFn (fun _ : Fin m => (1:ℕ)),Augment.Machine.packEnv I D I.initial) := by
    let lookup (e : Fin m) := Denominator.qty 1 (1:ℚ)
    have h : InitializeMachine.initialWord (InitializeMachine.typed I 1 (fun _ => 1)) =
        (List.ofFn lookup,Augment.Machine.packEnv I D I.initial) :=
      InitializeMachine.initial_agrees I 1 (fun _ => 1)
    exact h
  have solved := Augment.Machine.execute_exact I (fun _ => 1) D (InitializeMachine.grid_pos _)
    (InitializeMachine.intercept_grid I)
  unfold run
  rw [init,List.ofFn_eq_map,solved]
  rfl

theorem cell {m g : ℕ} (I : Augment.Input m g) (e : Fin m) (o : Option (Fin g)) :
    FlowMachine.Rows.read 0 (run (InitializeMachine.typed I 1 (fun _ => 1)))
      (e.val*(g+1)+((finSuccEquiv g).symm o).val) = (I.solve (fun _ => 1)).flow e o := by
  rw [unit_exact]
  exact FlowMachine.Rows.read_packedCells 0 _ e o

theorem deployed (o : OracleSpec.WordOracle) (x : InitializeMachine.Input) :
    (OracleSpec.BitCode.deploy program).ComputesWithin o (InitializeMachine.inputCode x)
      (3*program.bound.eval (InitializeMachine.inputCode x).length+2*(InitializeMachine.inputCode x).length+2)
      (fun h out => h=[] ∧ out=listCode Nat.bits (run x)) := by
  exact OracleSpec.BitCode.deploy_correct program o x

end FairDivision.FE.MixedManna.Interval.BivaluedMarketFlow
