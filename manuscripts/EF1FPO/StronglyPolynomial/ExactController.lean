import EF1FPO.StronglyPolynomial.NativeShortPoint

/-! Choose a single controller for all short trials and expose its actual
halted bit run to the ordinary comparison history. -/
set_option autoImplicit false
namespace EF1FPO.ExactController

open OAI.Optimization.LinearProgramming OracleSpec
open V5BoundedNativeTrial (oracle replyGrid Recovered)
open V5NativeCallback (ValidHistory)

def Verified (M : BitProgram) (A d : ℕ) : Prop :=
  ∀ {n : ℕ} (G : Vector n → Vector n) (C : ℕ) (y : GridNumerator n),
        0 < n → 0 < C → (∀ x i, -(C : ℝ) ≤ G x i ∧ G x i ≤ C) → Monotone G →
        (∀ x y, dist (G x) (G y) ≤ dist x y) → V5TrialDriver.Greatest G y → V5TrialDriver.Repair G →
        ∀ reply : WordOracle, ApproximationOracle (V5TrialDriver.biased G C (V5TrialDriver.biasBits n C)) reply →
        M.ComputesWithin reply (contractionInput n (V5TrialDriver.biasBits n C) (V5TrialDriver.outputBits C))
          (A * (n + V5TrialDriver.biasBits n C + V5TrialDriver.outputBits C + 1) ^ d)
          (fun history output =>
            (∀ exchange ∈ history, ∃ (p s : ℕ) (a : GridNumerator n),
              unitCube (dyadicPoint p a) ∧ exchange.1 = dyadicQuery p s a) ∧
            ∃ (s : ℕ) (a : GridNumerator n), unitCube (dyadicPoint s a) ∧
              (fun i => ⌊(C : ℝ) * dyadicPoint s a i + 1 / 2⌋) = y ∧
              output = encodeUnary s ++ encodeGrid a)

theorem exists_verified : ∃ (p : BitProgram) (A d : ℕ), Verified p A d := V5TrialDriver.driver

noncomputable def program : BitProgram := exists_verified.choose
noncomputable def coefficient : ℕ := exists_verified.choose_spec.choose
noncomputable def degree : ℕ := exists_verified.choose_spec.choose_spec.choose

theorem verified : Verified program coefficient degree :=
  exists_verified.choose_spec.choose_spec.choose_spec

def input (n C : ℕ) : Word :=
  contractionInput n (V5TrialDriver.biasBits n C) (V5TrialDriver.outputBits C)
def budget (A d n C : ℕ) : ℕ :=
  A*(n+V5TrialDriver.biasBits n C+V5TrialDriver.outputBits C+1)^d

noncomputable def replies {n : ℕ} (G : Vector n → Vector n) (C : ℕ) : WordOracle :=
  oracle (replyGrid (V5TrialDriver.biased G C (V5TrialDriver.biasBits n C)))

def Visited {p : BitProgram} (O : WordOracle) (word : Word) (B : ℕ)
    (h : Transcript) (bits : Word) : Prop :=
  ∃ (elapsed : ℕ) (last : p.Config), p.Run O (p.initial word) elapsed last ∧ elapsed ≤ B ∧
    last.pc=none ∧ last.transcript=h ∧ last.bufferRev.reverse=bits

theorem run {n : ℕ} {κ : Type} (p : BitProgram) (A d : ℕ) (hp : Verified p A d)
    (G : V5Trial.System (Fin n) κ) (c : κ → ℤ) (C : ℕ) (hn : 0<n) (hc : 0<C)
    (cb : ∀ e, |(c e : ℝ)| ≤ (C : ℝ)) :
    ∃ y : GridNumerator n, V5TrialDriver.Greatest (V5NativeShortPoint.realMap G c) y ∧
      p.ComputesWithin (replies (V5NativeShortPoint.realMap G c) C) (input n C) (budget A d n C)
      (fun h bits => ValidHistory n h ∧ Recovered C y bits ∧
        Recovered C y bits ∧ Visited (p:=p) (replies (V5NativeShortPoint.realMap G c) C)
          (input n C) (budget A d n C) h bits) := by
  let real := V5NativeShortPoint.realMap G c
  obtain ⟨box,mono,lips,repair,_,y,greatest⟩ := V5NativeShortPoint.trial_math G c C cb
  let b := V5TrialDriver.biasBits n C
  have contraction := V5TrialDriver.biased_contracts real C b (by exact_mod_cast hc) box mono lips
  obtain ⟨elapsed,last,exec,clock,halt,packets,rec⟩ := hp real C y hn hc box mono lips greatest repair
    (replies real C) (V5BoundedNativeTrial.oracle_correct _ contraction)
  exact ⟨y,greatest,elapsed,last,exec,clock,halt,packets,rec,rec,elapsed,last,exec,clock,halt,rfl,rfl⟩

end EF1FPO.ExactController
