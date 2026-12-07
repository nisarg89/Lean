import ArithmeticPrograms.RAM.PointwiseRamSimulation
import ArithmeticPrograms.RAM.UniformRamSimulationTime
import ArithmeticPrograms.RAM.UniformCurrentRamMetadata
import FairDivision.Computation.Optimization.Convexity.ImpInputReservoir
import ArithmeticPrograms.RAM.RamWordBoundMonotone
import Lax109476Proofs.RamAutomaticLayout

/-!
# Actual counted IMP proofs with explicit input-dependent TM2 clocks

A counted source proof is compiled once to the existing current RAM and
then to the existing finite stack simulator. The source instruction clock
is retained as a number for each input: it is never replaced by a coarse
univariate polynomial before simulating it. All private working alphabets
remain finite and attached to the actual machine.

The reservoir endpoint supplies a fixed linear word polynomial for a
consumer whose original bounded proof needs a dimension-sensitive width.
The original proof is widened monotonically, without replaying its logic;
its unread reservoir contributes only its binary width to the input size.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.ImpPointwiseRuntime

open Turing TM2 Polynomial
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile Lax808846Proofs.Simulation
open Lax759944.BinaryWordEncoding Lax759944Proofs.RamToTM
open FinitePointwiseRuntime

abbrev autoLayout := Lax109476Proofs.RamAutomaticLayout.layout

/-- Actual numerical clock of the existing buffered-current-RAM simulator.
The polynomial W controls word width; K is the actual counted source bound. -/
noncomputable def time (c : Com) (L : Layout) (W : Polynomial ℕ)
    (raw : List ℕ) (K : ℕ) : ℕ :=
  UniformRamSimulationTime.timeRuler
    (UniformCurrentRamMetadata.microcode (compileProgram L c)) (W+C 7)
    (bitSize raw) (54*(L.const*K+1)+18*bitSize raw+96)

/-- General layout version. The only execution premise is the original
actual counted IMP run. Its physical input and output bounds are explicit. -/
noncomputable def of_bounded_runs {α : Type}
    (raw output : α → List ℕ) (c : Com) (L : Layout)
    (B K : α → ℕ) (ext : α → String → ℕ) (W : Polynomial ℕ)
    (hOk : Com.Ok L c)
    (hInput : ∀ a v,v∈(raw a).length::raw a → v<B a)
    (hRun : ∀ a,∃ τ,Run (B a) c (initEnv (ext a) ((raw a).length::raw a)) τ (K a) ∧
      τ.out=output a)
    (hLayout : ∀ a w,W.eval (bitSize (raw a))≤w → L.FitsWords (B a) w)
    (hWords : ∀ a,Lax759944.RamPolytime.FitsInWords (W.eval (bitSize (raw a)))
      (((raw a).length::raw a)++output a)) :
    Computer (fun a=>encode (raw a)) encode output
      (fun a=>time c L W (raw a) (K a)) := by
  let p:=compileProgram L c
  let sourceClock:=fun a=>L.const*K a+1
  let ordinary := PointwiseRamSimulation.of_current_runs raw id output p W sourceClock (by
    intro a
    refine ⟨hWords a,?_⟩
    intro w hw
    obtain ⟨τ,hCount,hOut⟩:=hRun a
    obtain ⟨k,hk,hBig⟩:=hCount
    obtain ⟨t,ht,hMachine⟩:=compileProgram_runsTo (hLayout a w hw) hOk (hInput a) hBig
    exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left L.const hk) 1),
      by simpa only [p,hOut,id_eq] using hMachine⟩)
  apply ordinary.weaken
  intro a
  simpa only [PointwiseRamSimulation.currentTime,PointwiseRamSimulation.time,
    time,p,sourceClock,UniformCurrentRamMetadata.microcode,
    Lax759944Proofs.TapeRamNativeLowering.lower,eval_C] using
    UniformRamSimulationTime.timePolynomial_le
      (UniformCurrentRamMetadata.microcode p) (W+C 7)
      (C (54*sourceClock a+18*bitSize (raw a)+96)) (bitSize (raw a))

/-- Ordinary actual output-only Spec, automatic layout, and exact per-input
source clock. This is the small-width padding producer's generic endpoint. -/
noncomputable def of_spec {α : Type}
    (raw output : α → List ℕ) (c : Com) (B K : α → ℕ)
    (ext : α → String → ℕ) (W : Polynomial ℕ)
    (hInput : ∀ a v,v∈(raw a).length::raw a → v<B a)
    (hSpec : ∀ a,Spec (B a)
      (fun σ=>σ=initEnv (ext a) ((raw a).length::raw a)) c
      (fun _ τ=>τ.out=output a) (K a))
    (hLayout : ∀ a w,W.eval (bitSize (raw a))≤w → (autoLayout c).FitsWords (B a) w)
    (hWords : ∀ a,Lax759944.RamPolytime.FitsInWords (W.eval (bitSize (raw a)))
      (((raw a).length::raw a)++output a)) :
    Computer (fun a=>encode (raw a)) encode output
      (fun a=>time c (autoLayout c) W (raw a) (K a)) :=
  of_bounded_runs raw output c (autoLayout c) B K ext W
    (Lax109476Proofs.RamAutomaticLayout.layout_ok c) hInput
    (fun a=>hSpec a (initEnv (ext a) ((raw a).length::raw a)) rfl) hLayout hWords

/-- Closed command-metadata envelope for the exact same actual clock.
The only code parameter is its literal-magnitude plus syntax-weight ruler. -/
theorem time_le_command_envelope (c : Com) (W : Polynomial ℕ) (raw : List ℕ) (K : ℕ) :
    time c (autoLayout c) W raw K ≤
      10000000*(UniformRamInterpreterPushBound.pushConstant+1)*
        (3000*(ImpProgramResources.Com.literalBound c+
          ImpProgramResources.Com.weight c+1))^4*
        ((W+C 7).natDegree+1)*(54*(10*K+1)+18*bitSize raw+97)^2*
        (UniformRamSimulationTime.widthRuler (W+C 7) (bitSize raw))^2 := by
  obtain ⟨hLength,hArguments,hPush⟩:=UniformCurrentRamMetadata.command_resources c
  have hSum : (UniformCurrentRamMetadata.microcode (compileProgram (autoLayout c) c)).length+
      programArgumentBound (UniformCurrentRamMetadata.microcode (compileProgram (autoLayout c) c))+2 ≤
      3000*(ImpProgramResources.Com.literalBound c+ImpProgramResources.Com.weight c+1) := by
    dsimp only [autoLayout]
    omega
  unfold time UniformRamSimulationTime.timeRuler
  simp only [Layout.const]
  gcongr

/-- Output words of a bounded derivation remain below its same value bound.
This is derived from the actual writes, rather than another algorithm premise. -/
theorem BigStepB.output_bounded {B : ℕ} {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k) (hOut : ∀v∈σ.out,v<B) : ∀v∈τ.out,v<B := by
  revert hOut
  induction h with
  | skip => exact fun hOut=>hOut
  | assign he => intro hOut; simpa only [Env.setVar] using hOut
  | store hi he hk => intro hOut; simpa only [Env.setArr] using hOut
  | seq hFirst hSecond ihFirst ihSecond => exact fun hOut=>ihSecond (ihFirst hOut)
  | ite_true hb hc ih => exact ih
  | ite_false hb hc ih => exact ih
  | while_true hb hc hw ihBody ihTail => exact fun hOut=>ihTail (ihBody hOut)
  | while_false hb => exact fun hOut=>hOut
  | read hRead => intro hOut; simpa only [Env.setVar] using hOut
  | write hWrite =>
      intro hOut v hv
      rcases List.mem_append.mp hv with hOld | hNew
      · exact hOut v hOld
      · have hEq:=List.mem_singleton.mp hNew
        subst v
        exact Expr.lt_of_evalB hWrite

theorem Run.output_bounded {B K : ℕ} {c : Com} {σ τ : Env}
    (h : Run B c σ τ K) (hOut : ∀v∈σ.out,v<B) : ∀v∈τ.out,v<B := by
  obtain ⟨k,hk,hBig⟩:=h
  exact BigStepB.output_bounded hBig hOut

/-- Fixed degree-one word budget for a reservoir-padded consumer. -/
noncomputable def reservoirWordPolynomial (c : Com) : Polynomial ℕ :=
  X+C (Lax109476Proofs.RamTransfer.layoutAllowance (autoLayout (ImpInputReservoir.program c))+3)

/-- The actual consumer input retains the original logical length header,
then the original body, then the single unread reservoir number. -/
def reservoirWords {α : Type} (raw : α → List ℕ) (R : α → ℕ) (a : α) : List ℕ :=
  ImpInputReservoir.paddedWords (raw a) (R a)

noncomputable def reservoirTime (c : Com) {α : Type}
    (raw : α → List ℕ) (R K : α → ℕ) (a : α) : ℕ :=
  time (ImpInputReservoir.program c) (autoLayout (ImpInputReservoir.program c))
    (reservoirWordPolynomial c) (reservoirWords raw R a) (K a+3)

/-- Full actual consumer machine from its original counted Spec. B is any
convenient original value bound; the reservoir needs only R with B≤2^R.
No new functional, runtime, layout or interpreter premise is introduced.
The encoded input has length at most 4*(original bit size+R+3). -/
noncomputable def of_reservoir_spec {α : Type}
    (raw output : α → List ℕ) (c : Com) (B K : α → ℕ)
    (ext : α → String → ℕ) (R : α → ℕ)
    (hBound : ∀ a,B a≤2^(R a))
    (hInput : ∀ a v,v∈(raw a).length::raw a → v<B a)
    (hSpec : ∀ a,Spec (B a)
      (fun σ=>σ=initEnv (ext a) ((raw a).length::raw a)) c
      (fun _ τ=>τ.out=output a) (K a)) :
    Computer (fun a=>encode (reservoirWords raw R a)) encode output
      (reservoirTime c raw R K) := by
  let padded:=reservoirWords raw R
  let enlarged:=fun a=>2^(R a+2)
  let wrapped:=ImpInputReservoir.program c
  let W:=reservoirWordPolynomial c
  have hRun (a : α) : ∃τ,Run (enlarged a) c
      (initEnv (ext a) ((raw a).length::raw a)) τ (K a) ∧ τ.out=output a := by
    obtain ⟨τ,hCount,hOut⟩:=hSpec a _ rfl
    refine ⟨τ,RamWordBoundMonotone.run_mono_bound ?_ hCount,hOut⟩
    exact (hBound a).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hPaddedInput (a : α) : ∀v∈(padded a).length::padded a,v<enlarged a := by
    have hLength:(raw a).length<2^(R a):=(hInput a _ (by simp)).trans_le (hBound a)
    have hPow:2^(R a+2)=4*2^(R a):=by rw [pow_add]; ring
    have hPos:=Nat.two_pow_pos (R a)
    intro v hv
    simp only [padded,reservoirWords,ImpInputReservoir.paddedWords,
      List.length_cons,List.length_append,List.length_singleton,List.mem_cons,
      List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|hv|rfl
    · dsimp [enlarged]; omega
    · exact (hInput a _ (by simp)).trans_le
        ((hBound a).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact (hInput a _ (by simp [hv])).trans_le
        ((hBound a).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · dsimp [enlarged]; omega
  have hPaddedSpec (a : α) : Spec (enlarged a)
      (fun σ=>σ=initEnv (ext a) ((padded a).length::padded a)) wrapped
      (fun _ τ=>τ.out=output a) (K a+3) := by
    apply ImpInputReservoir.spec_padded c (ext a) (raw a) (output a)
      (Nat.two_pow_pos (R a+2))
    intro σ hσ
    obtain ⟨τ,hCount,hOut⟩:=hRun a
    exact ⟨τ,by simpa only [hσ] using hCount,hOut⟩
  have hLayout (a : α) (w : ℕ) (hw:W.eval (bitSize (padded a))≤w) :
      (autoLayout wrapped).FitsWords (enlarged a) w := by
    apply Lax109476Proofs.RamTransfer.layout_fits (by omega : 0<R a+2)
    have hR:=ImpInputReservoir.width_le_bitSize (raw a) (R a)
    simp only [W,reservoirWordPolynomial,eval_add,eval_X,eval_C] at hw
    change bitSize (padded a) +
      (Lax109476Proofs.RamTransfer.layoutAllowance (autoLayout wrapped) + 3) ≤ w at hw
    change R a+2+Lax109476Proofs.RamTransfer.layoutAllowance (autoLayout wrapped)≤w
    change R a+1≤bitSize (padded a) at hR
    omega
  have hWords (a : α) : Lax759944.RamPolytime.FitsInWords
      (W.eval (bitSize (padded a))) (((padded a).length::padded a)++output a) := by
    have hR:=ImpInputReservoir.width_le_bitSize (raw a) (R a)
    have hBudget:bitSize (padded a)+1≤W.eval (bitSize (padded a)):=by
      simp [W,reservoirWordPolynomial]
    obtain ⟨τ,hCount,hOut⟩:=hSpec a _ rfl
    have hOutput:∀v∈output a,v<B a:=by
      rw [←hOut]
      exact Run.output_bounded hCount (by simp [initEnv])
    intro v hv
    rcases List.mem_append.mp hv with hIn|hOut
    · rcases List.mem_cons.mp hIn with rfl|hIn
      · exact (Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one (padded a)).trans_le
          (Nat.pow_le_pow_right (by decide) hBudget)
      · exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hIn).trans_le
          (Nat.pow_le_pow_right (by decide) hBudget)
    · exact (hOutput v hOut).trans_le ((hBound a).trans
        (Nat.pow_le_pow_right (by decide) (by
          change R a+1≤bitSize (padded a) at hR
          omega)))
  exact of_spec padded output wrapped enlarged (fun a=>K a+3) ext W
    hPaddedInput hPaddedSpec hLayout hWords

/-- The unread reservoir has the claimed width contribution and an explicit
linear encoded-size charge. These are properties of the literal input. -/
theorem reservoir_input_size {α : Type} (raw : α → List ℕ) (R : α → ℕ) (a : α) :
    R a+1≤bitSize (reservoirWords raw R a) ∧
      bitSize (reservoirWords raw R a)≤4*(bitSize (raw a)+R a+3) :=
  ⟨ImpInputReservoir.width_le_bitSize _ _,ImpInputReservoir.bitSize_padded_le _ _⟩

end FairDivision.Optimization.ImpPointwiseRuntime
