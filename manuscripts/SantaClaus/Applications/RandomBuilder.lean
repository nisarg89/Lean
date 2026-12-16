import SantaClaus.Applications.RandomGap
import SantaClaus.Appendix.GridSearch
import SantaClaus.Hardness.TrialDriver
import Algorithms.SC.TrialRace

/-! Make a trial packet from a grouped instance or an immediate rejection. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped ENNReal

def ScoreReady (u : SizeMode) (α : ℕ → ℝ) (P : Prop) (w : Word) : Prop :=
  (w = [] ∧ ¬P) ∨ ∃ (I : Inst) (A : ℕ), w = request I A ∧ Restricted I ∧ I.n ≤ I.m ∧
    1 ≤ A ∧ A ≤ I.n ∧ 2 * α (sizeOfSC u I) ≤ A ∧
    (P → opt I = 1) ∧ (¬P → opt I < 1 / (A : ℚ))

def packetOf (a : ℕ) (x w : Word) :=
  let A := cappedNat (fieldAt w 1) (w.length + 1)
  if w.length = 0 then [false] else pack [x,w,List.replicate (a*A) true]

def clockedScore (a C d : ℕ) (w : Word) :=
  let x := fieldAt w 0
  pack [packetOf a x w,List.replicate (C*(x.length+1)^d) true]

theorem checkScore (hc : Trial.Check) : ∃ check : Word → Bool,
    (fun w => [check w]) ∈ FP ∧ ScoreCheck check := by
  obtain ⟨f,hf,he⟩ := hc
  refine ⟨fun w => (f w)[0]?.getD false,getBit_mem_FP hf (UnaryFn.const 0),?_⟩
  intro I A hA hAn hi hm a
  dsimp only [request]
  rw [he I A a hA hAn hi hm]
  rfl

-- uses: cappedNat_fp fieldAt_fp frame_fp
theorem packetOf_fp (a : ℕ) {x w : Word → Word} (hx : x ∈ FP) (hw : w ∈ FP) :
    (fun z => packetOf a (x z) (w z)) ∈ FP := by
  have hk := cappedNat_fp (fieldAt_fp hw (UnaryFn.const 1))
    ((UnaryFn.length hw).add (UnaryFn.const 1))
  have ha := (UnaryFn.const a).mul hk
  have ht := Cobham.appendFn_mem_FP (frame_fp hx) (Cobham.appendFn_mem_FP (frame_fp hw)
    (Cobham.appendFn_mem_FP (frame_fp ha.mem_FP) (constFn_mem_FP [])))
  exact (FPPred.eq (UnaryFn.length hw) (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP [false]) ht

-- uses: Capped.dimensions EqualityMachine.nat_length
theorem requestBounds (I : Inst) {A : ℕ} (ha : A ≤ I.n) :
    A ≤ (request I A).length + 1 ∧ (request I A).length + 1 ≤ 5*(bits I+1) := by
  have hn := ha.trans (Capped.dimensions I).2
  have hk := EqualityMachine.nat_length A
  unfold bits at *
  simp only [request,pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_append,
    List.length_cons,List.length_replicate,List.length_nil]
  omega

-- uses: requestBounds fieldAt_pack cappedNat_bits
theorem packetOf_request (a : ℕ) (x : Word) (I : Inst) {A : ℕ} (ha : A ≤ I.n) :
    packetOf a x (request I A) = scorePacket x I A a := by
  have hl : (request I A).length ≠ 0 := by simp [request,pack,frame]
  have he : fieldAt (request I A) 1 = natBits A := fieldAt_pack _ _ (by simp)
  simp only [packetOf,hl,ite_false,he,cappedNat_bits (requestBounds I ha).1,scorePacket]

-- uses: packetOf_fp fieldAt_fp frame_fp
theorem clockedScore_fp (a C d : ℕ) : clockedScore a C d ∈ FP := by
  have hx := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have hk := (UnaryFn.const C).mul (((UnaryFn.length hx).add (UnaryFn.const 1)).pow_const d)
  exact Cobham.appendFn_mem_FP (frame_fp (packetOf_fp a hx id_mem_FP))
    (Cobham.appendFn_mem_FP (frame_fp hk.mem_FP) (constFn_mem_FP []))

-- uses: checkScore MinGroup.chance runs_of_fp clockedScore_fp packetOf_request fieldAt_pack scoreTrialClaim sizeOfSC_pos
theorem scoreTest {u : SizeMode} {α : ℕ → ℝ} (hc : Trial.Check) (h : RandomApprox u α) :
    ∃ (B : Machine) (M : RandomMachine) (check : Word → Bool) (C d : ℕ),
    (fun w => [check w]) ∈ FP ∧ ∀ (P : Prop) (w : Word), ScoreReady u α P w →
      ∃ v T, Runs B w (pack [v,List.replicate T true]) ((C:ℝ) * (w.length + 1 : ℝ)^d) ∧
        TrialClaim M check P v T := by
  obtain ⟨check,hfp,hcheck⟩ := checkScore hc
  obtain ⟨hα,M,δ,C,d,halg⟩ := h
  obtain ⟨a,ha⟩ := MinGroup.chance δ (by norm_num : (0:ℝ) < 1)
  obtain ⟨B,D,e,hB⟩ := runs_of_fp (clockedScore_fp a C d)
  refine ⟨B,M,check,D,e,hfp,?_⟩
  intro P w hw
  let x := fieldAt w 0
  refine ⟨packetOf a x w,C*(x.length+1)^d,hB w,?_⟩
  rcases hw with ⟨rfl,hn⟩|⟨I,A,rfl,hi,hm,hA,hAn,hg,hy,hn⟩
  · exact .inr (.inl ⟨rfl,hn⟩)
  · have hx : fieldAt (request I A) 0 = encode I :=
      fieldAt_pack [encode I,natBits A] 0 (by simp)
    unfold x
    rw [hx,packetOf_request a _ _ hAn]
    obtain ⟨ht,hs⟩ := halg I hi
    apply scoreTrialClaim hcheck hs ha _ hi hm hA hAn (hα _ (sizeOfSC_pos u I)) hg hy hn
    rw [ENNReal.ofReal_natCast]
    simpa only [bits,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using ht

end SantaClaus
