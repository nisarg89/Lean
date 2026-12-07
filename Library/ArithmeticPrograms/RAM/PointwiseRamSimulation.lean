import ArithmeticPrograms.Machines.FinitePointwiseRuntime
import ArithmeticPrograms.RAM.FiniteRamToTM

/-!
# Input-dependent clocks for the existing actual RAM simulator

`ramSimulationTM p W` does not use the RAM running-time polynomial in its
code. The latter occurs only in its upper-bound theorem. Consequently an
actual run of t steps can be analysed with the constant polynomial C t,
while the finite machine is chosen once, before its input. This avoids
replacing a precise dimension-sensitive source clock by L to a dimension-
dependent power when only the source clock, rather than the word width,
requires that power.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.PointwiseRamSimulation

open Turing Polynomial
open Lax759944.BinaryWordEncoding Lax759944Proofs.RamToTM
open FairDivision.Optimization.FinitePointwiseRuntime

/-- The actual simulator's theorem is evaluated at the exact per-input RAM
clock. The finite machine below is independent of `clock`. -/
noncomputable def time (p : Lax759944Proofs.Microcode.Program) (W : Polynomial ℕ)
    (input : List ℕ) (clock : ℕ) : ℕ :=
  (ramToTMTimePolynomial p W (C clock)).eval (bitSize input)

noncomputable def of_microcode_runs
    {α β : Type} (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β)
    (p : Lax759944Proofs.Microcode.Program) (W : Polynomial ℕ) (clock : α → ℕ)
    (hspec : ∀ a,
      Lax759944.RamPolytime.FitsInWords (W.eval (bitSize (ea a)))
        (((ea a).length :: ea a) ++ eb (f a)) ∧
      ∃ t ≤ clock a, Lax759944Proofs.Microcode.RunsTo
        (simulationWordWidth W (ea a)) p ((ea a).length :: ea a) (eb (f a)) t) :
    Computer (fun a => encode (ea a)) (fun b => encode (eb b)) f
      (fun a => time p W (ea a) (clock a)) := by
  classical
  refine {
    tm := ramSimulationTM p W
    inputAlphabet := Equiv.refl Symbol
    outputAlphabet := Equiv.refl Symbol
    workingAlphabetFinite := fun k => by
      change Fintype (WrapperAlphabet k)
      cases k <;> dsimp [WrapperAlphabet] <;> infer_instance
    outputsFun := ?_ }
  intro a
  apply Classical.choice
  let x := ea a
  let y := eb (f a)
  obtain ⟨hFit, t, ht, hRun⟩ := hspec a
  obtain ⟨steps, hSteps, hTM⟩ := combined_runsTo_bounded p W (C (clock a))
    x y t hFit (by simpa using ht) hRun
  refine ⟨⟨⟨steps, ?_⟩, hSteps⟩⟩
  rw [ramSimulation_initList]
  simp only [Option.map_some]
  rw [ramSimulation_haltList]
  have hMap (xs : List Symbol) :
      xs.map (Equiv.refl Symbol).invFun = xs := by simp
  have hStart : mapLabelCfg
      (embedInputCombined (p := p) (N := programArgumentBound p) (wordBound := W))
      (fullInputCfg (.inl (.inl .scan))
        (default : WrapperState (programArgumentBound p))
        (inputWidthInitialStacks ((encode x).map (Equiv.refl Symbol).invFun))) =
      mapLabelCfg
        (embedInputCombined (p := p) (N := programArgumentBound p) (wordBound := W))
        (fullInputCfg (.inl (.inl .scan)) default (inputWidthInitialStacks (encode x))) := by
    rw [hMap]
  have hEnd :
      (⟨none, default, wrapperCoreStacks (fun _ => []) []
        ((encode y).map (Equiv.refl Symbol).invFun)⟩ :
        TM2.Cfg WrapperAlphabet (CombinedLabel p (programArgumentBound p) W)
          (WrapperState (programArgumentBound p))) =
      ⟨none, default, wrapperCoreStacks (fun _ => []) [] (encode y)⟩ := by rw [hMap]
  change ((fun o => o.bind (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl W)))^[steps])
      (some (mapLabelCfg
        (embedInputCombined (p := p) (N := programArgumentBound p) (wordBound := W))
        (fullInputCfg (.inl (.inl .scan)) default
          (inputWidthInitialStacks ((encode x).map (Equiv.refl Symbol).invFun))))) =
    some ⟨none, default, wrapperCoreStacks (fun _ => []) []
      ((encode y).map (Equiv.refl Symbol).invFun)⟩
  rw [hStart, hEnd]
  exact hTM

/-- Actual native current-RAM lowering, with the original trace clock kept
as a separate numerical parameter throughout. -/
noncomputable def currentTime (p : Lax808846.Ram.Program) (W : Polynomial ℕ)
    (input : List ℕ) (clock : ℕ) : ℕ :=
  time (Lax759944Proofs.CellToMicrocode.compile
      (Lax759944Proofs.TapeRamNativeLowering.lower p))
    (W + C 7) input (54 * clock + 18 * bitSize input + 96)

noncomputable def of_current_runs
    {α β : Type} (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β)
    (p : Lax808846.Ram.Program) (W : Polynomial ℕ) (clock : α → ℕ)
    (hspec : ∀ a,
      Lax759944.RamPolytime.FitsInWords (W.eval (bitSize (ea a)))
        (((ea a).length :: ea a) ++ eb (f a)) ∧
      ∀ w, W.eval (bitSize (ea a)) ≤ w →
        ∃ t ≤ clock a,
          Lax808846.Ram.RunsTo w p ((ea a).length :: ea a) (eb (f a)) t) :
    Computer (fun a => encode (ea a)) (fun b => encode (eb b)) f
      (fun a => currentTime p W (ea a) (clock a)) := by
  let W' := W + C 7
  let p' := Lax759944Proofs.CellToMicrocode.compile
    (Lax759944Proofs.TapeRamNativeLowering.lower p)
  apply of_microcode_runs ea eb f p' W'
    (fun a => 54 * clock a + 18 * bitSize (ea a) + 96)
  intro a
  let x := ea a
  let y := eb (f a)
  obtain ⟨hFit, hAll⟩ := hspec a
  change Lax759944.RamPolytime.FitsInWords (W.eval (bitSize x))
    ((x.length :: x) ++ y) at hFit
  change ∀ w, W.eval (bitSize x) ≤ w → ∃ t ≤ clock a,
    Lax808846.Ram.RunsTo w p (x.length :: x) y t at hAll
  constructor
  · intro z hz
    exact (hFit z hz).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [W', x]))
  · let target := simulationWordWidth W' x
    let v := target - 1
    have hTarget : W'.eval (bitSize x) + 1 ≤ target := by
      exact Nat.add_le_add_right
        (polynomial_eval_le_simpleMajorant W' (bitSize x)) 1
    have hv : v + 1 = target := by dsimp [v]; omega
    have hSmall : W.eval (bitSize x) + 6 ≤ v := by
      simp only [W', eval_add, eval_C] at hTarget
      dsimp [v]
      omega
    have hInput : ∀ z ∈ x.length :: x, z < 2 ^ v := by
      intro z hz
      exact (hFit z (List.mem_append_left _ hz)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hLength : x.length < 2 ^ W.eval (bitSize x) := hFit x.length (by simp)
    have hCapacity : x.length + 33 < 2 ^ v := by
      have hPow : 2 ^ W.eval (bitSize x) * 64 ≤ 2 ^ v := by
        simpa [Nat.pow_add] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hSmall
      have hPos := Nat.two_pow_pos (W.eval (bitSize x))
      omega
    obtain ⟨t, ht, hRun⟩ := hAll v (by omega)
    obtain ⟨u, hu, hLegacy⟩ := Lax759944Proofs.TapeRamNativeLowering.runsTo p v x y t
      hInput hCapacity hRun
    refine ⟨3 * u, ?_, ?_⟩
    · have hWords := Lax759944Proofs.Encoding.length_le_bitSize x
      dsimp [x, y] at hu hWords ⊢
      omega
    · simpa only [p', hv] using Lax759944Proofs.CellToMicrocode.runsTo hLegacy

end FairDivision.Optimization.PointwiseRamSimulation
