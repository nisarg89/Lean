import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Lax759944Proofs.ForwardRamToTM

/-!
# Finite alphabet TM2 witnesses through the existing native RAM lowering

The public current RAM, legacy cell RAM, and simulator microcode are distinct
instruction types. Reuse the already proved native-input lowering followed by
`CellToMicrocode.runsTo` before applying the stack simulator. The extra seven
word bits pay for the input buffer and the legacy compiler's scratch region.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.FiniteRamToTM

open Turing TM2 Polynomial
open Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM
open FairDivision.Optimization.FiniteTM2

set_option backward.isDefEq.respectTransparency false in
/-- Typed simulation of the actual microcode accepted by `ramSimulationTM`. -/
theorem of_microcode_runs
    {α β : Type} (ea : α → List Nat) (eb : β → List Nat)
    (f : α → β) (p : Lax759944Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat)
    (hspec : ∀ a : α,
      let x := ea a
      let y := eb (f a)
      Lax759944.RamPolytime.FitsInWords
        (wordBound.eval (bitSize x)) ((x.length :: x) ++ y) ∧
      ∃ t ≤ timeBound.eval (bitSize x),
        Lax759944Proofs.Microcode.RunsTo
          (simulationWordWidth wordBound x)
          p (x.length :: x) y t) :
    FinitePolytime
      (fun a => encode (ea a))
      (fun b => encode (eb b)) f := by
  classical
  refine ⟨{
    tm := ramSimulationTM p wordBound
    inputAlphabet := Equiv.refl Symbol
    outputAlphabet := Equiv.refl Symbol
    time := ramToTMTimePolynomial p wordBound timeBound
    outputsFun := ?_
    workingAlphabetFinite := fun k => by
      change Fintype (WrapperAlphabet k)
      cases k <;> dsimp [WrapperAlphabet] <;> infer_instance }⟩
  intro a
  apply Classical.choice
  let x := ea a
  let y := eb (f a)
  obtain ⟨hfits, t, ht, hram⟩ := hspec a
  obtain ⟨steps, hsteps, htm⟩ :=
    combined_runsTo_bounded p wordBound timeBound
      x y t hfits ht hram
  refine ⟨⟨⟨steps, ?_⟩, hsteps⟩⟩
  -- Expose literal identity maps only after the dependent public-port
  -- alphabet has been identified with Symbol. The local transparency option
  -- permits this definitional identification without changing the machine.
  change ((fun o => o.bind (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[steps])
    (some (initList (ramSimulationTM p wordBound) ((encode x).map id))) =
    Option.map (haltList (ramSimulationTM p wordBound))
      (some ((encode y).map id))
  rw [List.map_id, List.map_id]
  rw [ramSimulation_initList]
  simp only [Option.map_some]
  rw [ramSimulation_haltList]
  change ((fun o => o.bind (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[steps])
    (some (mapLabelCfg
      (embedInputCombined (p := p)
        (N := programArgumentBound p)
        (wordBound := wordBound))
      (fullInputCfg (.inl (.inl .scan)) default
        (inputWidthInitialStacks (encode x))))) =
    some ⟨none, default,
      wrapperCoreStacks (fun _ => []) [] (encode y)⟩
  exact htm


/-- Typed native-current-RAM simulation. As in the published total RAM
predicate, the source computation is required at every sufficiently large
word width, which permits reserving the native input snapshot safely. -/
theorem of_uniform_current_runs
    {α β : Type} (ea : α → List ℕ) (eb : β → List ℕ)
    (f : α → β) (p : Lax808846.Ram.Program)
    (wordBound timeBound : Polynomial ℕ)
    (hspec : ∀ a : α,
      let x := ea a
      let y := eb (f a)
      Lax759944.RamPolytime.FitsInWords
        (wordBound.eval (bitSize x)) ((x.length :: x) ++ y) ∧
      ∀ w, wordBound.eval (bitSize x) ≤ w →
        ∃ t ≤ timeBound.eval (bitSize x),
          Lax808846.Ram.RunsTo w p (x.length :: x) y t) :
    FinitePolytime (fun a => encode (ea a)) (fun b => encode (eb b)) f := by
  classical
  let W := wordBound + C 7
  let T := C 54 * timeBound + C 18 * X + C 96
  let legacy := Lax759944Proofs.TapeRamNativeLowering.lower p
  let micro := Lax759944Proofs.CellToMicrocode.compile legacy
  apply of_microcode_runs ea eb f micro W T
  intro a
  let x := ea a
  let y := eb (f a)
  obtain ⟨hfits, hall⟩ := hspec a
  constructor
  · intro z hz
    exact (hfits z hz).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [W]))
  · let target := simulationWordWidth W x
    let v := target - 1
    have htarget : W.eval (bitSize x) + 1 ≤ target := by
      dsimp [target, simulationWordWidth]
      exact Nat.add_le_add_right
        (polynomial_eval_le_simpleMajorant W (bitSize x)) 1
    have hv : v + 1 = target := by
      dsimp [v]
      omega
    have hqv : wordBound.eval (bitSize x) + 6 ≤ v := by
      simp only [W, eval_add, eval_C] at htarget
      dsimp [v]
      omega
    have hq : wordBound.eval (bitSize x) ≤ v := by omega
    have hinput : ∀ z ∈ x.length :: x, z < 2 ^ v := by
      intro z hz
      exact (hfits z (List.mem_append_left _ hz)).trans_le
        (Nat.pow_le_pow_right (by decide) hq)
    have hlen : x.length < 2 ^ wordBound.eval (bitSize x) :=
      hfits x.length (by simp [x])
    have hpow : 2 ^ wordBound.eval (bitSize x) * 64 ≤ 2 ^ v := by
      simpa [Nat.pow_add] using
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqv)
    have hcapacity : x.length + 33 < 2 ^ v := by
      have hpos := Nat.two_pow_pos (wordBound.eval (bitSize x))
      omega
    obtain ⟨t, ht, hrun⟩ := hall v hq
    obtain ⟨u, hu, hlegacy⟩ :=
      Lax759944Proofs.TapeRamNativeLowering.runsTo p v x y t
        hinput hcapacity hrun
    refine ⟨3 * u, ?_, ?_⟩
    · have hbits := Lax759944Proofs.Encoding.length_le_bitSize x
      simp only [T, eval_add, eval_mul, eval_C, eval_X]
      dsimp [x, y] at hu hbits ⊢
      omega
    · simpa only [micro, legacy, hv] using
        Lax759944Proofs.CellToMicrocode.runsTo hlegacy

/-- The same finite construction applies to the published total current-RAM
predicate, and therefore to the existing exact rational LP solver. -/
theorem of_ramPolytime {f : List ℕ → List ℕ}
    (hf : Lax759944.RamPolytime.RamPolytime f) :
    FinitePolytime encode encode f := by
  obtain ⟨p, W, T, hp⟩ := hf
  exact of_uniform_current_runs id id f p W T hp

end FairDivision.Optimization.FiniteRamToTM
