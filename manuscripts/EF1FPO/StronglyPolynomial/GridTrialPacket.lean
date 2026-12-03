import EF1FPO.StronglyPolynomial.GridTrialRows
import EF1FPO.StronglyPolynomial.GridWorkspace
import EF1FPO.StronglyPolynomial.GridFactors
import EF1FPO.StronglyPolynomial.PrimitiveNames

/-! Exact reuse of NativePrimitiveNames.reindex_eval_at, the physical GridFactors
packet receipt and the checked GridTrialRows.run. The assembly matches each
raw and scaled register to its common primitive index. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridTrialPacket
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeExactReadout (reindex)
open NativePrimitiveNames (gridCount gridFactors gridNames gridIndex)
open V5NativeSearchSetup (Mem factor)

theorem dimension (J : Instance) :
    RuntimeWorkspace.dimension true J.n J.m = gridCount J := by
  unfold RuntimeWorkspace.dimension RuntimeWorkspace.levelCount gridCount NativePrimitiveNames.levelCount
    NativePrimitiveNames.gainCount V5GridLevelsRAM.span V5Grid.radius V5Grid.exponent
  simp only [Bool.true_eq, if_true]
  ring

theorem factors (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (F : ℕ) (a t : Mem)
    (base : a.index 610 = F) (packet : GridFactors.Packet J b phi a t) :
    ∀ e : Fin (gridCount J), t.data (factor F e.val) = gridFactors J b phi e := by
  intro e
  rcases NativePrimitiveNames.gridCases J e with ⟨d,rfl⟩|⟨p,rfl⟩
  · rw [NativePrimitiveNames.gridFactors_dummy, factor, NativePrimitiveNames.gridDummy_val]
    fin_cases d
    · simpa [base] using packet.pad₀
    · simpa [base] using packet.pad₁
  · rw [NativePrimitiveNames.gridFactors_index]
    rcases p with ⟨i,j⟩|⟨i,j,g⟩
    · rw [NativePrimitiveNames.grid_level]
      simpa only [factor,base,V5Grid.Solver.primitiveValue,Nat.add_assoc] using packet.levels i j
    · rw [NativePrimitiveNames.grid_gain]
      simpa only [factor,base,NativePrimitiveNames.levelCount,V5GridGainsRAM.offset,Nat.add_assoc] using packet.gains i j g

theorem positive (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (hb : ∀ i, 0 < b i) (hphi : 0 < phi) :
    ∀ e : Fin (gridCount J), 0 < gridFactors J b phi e := by
  intro e
  change 0 < ((NativePrimitiveNames.gridName J e).map (V5Grid.Solver.primitiveValue J b phi)).getD 1
  cases h : NativePrimitiveNames.gridName J e with
  | none => norm_num
  | some p => exact V5Grid.Solver.primitiveValue_pos J b phi hb hphi p

noncomputable def gridSystem (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) :=
  reindex (gridNames J) (V5Grid.Solver.system J b phi)

def coefficients (J : Instance) (z : Fin (gridCount J) → ℤ) :
    V5Grid.Solver.Primitive J → ℚ := fun p => (z (gridIndex p) : ℚ)

theorem run (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (z : Fin (gridCount J) → ℤ) (L : V5NativeCallback.Layout) (m : Mem)
    (B C Lcap N U H V W T : ℕ)
    (cfg : ShortRows.Setup L m J.n B C Lcap N U H W)
    (physical : GridCell.Setup J b phi (coefficients J z) L m C U H V W)
    (time : ShortRows.clock J.n N (GridCell.clock J) ≤ T) :
    V5BoundedNativeTrial.BoundedRows
      (V5TrialDriver.replyGrid (V5NativeShortPoint.rationalMap (gridSystem J b phi) z)
        C (V5TrialDriver.biasBits J.n C)) GridTrialRows.fragment B W L m T := by
  have eq : V5NativeShortPoint.rationalMap (gridSystem J b phi) z =
      (V5Grid.Solver.system J b phi).eval (coefficients J z) := by
    funext x i
    exact NativePrimitiveNames.reindex_eval_at (gridNames J) _ (fun e => (z e : ℚ)) _ (fun _ => rfl) x i
  rw [eq]
  exact GridTrialRows.run J b phi _ L m B C Lcap N U H V W T cfg physical time
end EF1FPO.StronglyPolynomial.GridTrialPacket
