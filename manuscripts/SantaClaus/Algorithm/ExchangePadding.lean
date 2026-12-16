import SantaClaus.Algorithm.ExchangeFields
import SantaClaus.Algorithm.ExchangeMagnitude
import SantaClaus.Hardness.ScanControl
import Algorithms.SC.Padding

/-! Recode the padded request as the exact word expected by the exchange LP. -/
noncomputable section
namespace SantaClaus
open Complexity ExchangeTree

def exchangeExpanded (s : ExchangeInput) : Word :=
  pack [exchangeBits s, List.replicate (Layout.count s.I.n s.h) true,
    List.replicate (lossSC s.I.n s.h) true]

def exchangeStage (s : ExchangeInput) : Word :=
  frame (exchangeBits s) ++ List.replicate (2 ^ exchangeExponent s.I.n s.h) true

def exchangeTrim (w : Word) : Word :=
  let x := frameBody w
  let n := exchangeN x
  let h := exchangeH x
  pack [x, List.replicate (min (Layout.count n h) (frameRest w).length) true,
    List.replicate (lossSC n h) true]

theorem exchangeTrim_fp : exchangeTrim ∈ FP := by
  have hn := exchangeN_fp.comp frameBody_fp
  have hh := exchangeH_fp.comp frameBody_fp
  have hc := unary_node_count hn hh (UnaryFn.length frameRest_fp)
  have hl := unary_loss hn hh (fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  change (fun w => exchangeTrim w) ∈ FP
  simp only [exchangeTrim,pack,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact Cobham.appendFn_mem_FP (frame_fp frameBody_fp)
    (Cobham.appendFn_mem_FP (frame_fp hc.mem_FP) (frame_fp hl.mem_FP))

theorem exchangeTrim_exact (s : ExchangeInput) :
    exchangeTrim (exchangeStage s) = exchangeExpanded s := by
  simp only [exchangeTrim,exchangeStage,(frame_split _ _).1,(frame_split _ _).2,
    exchangeN_exact,exchangeH_exact,List.length_replicate,min_eq_left (exchange_pad_range s).1]
  rfl

theorem exchangeStage_runs :
    ∃ (M : Machine) (C d : ℕ), ∀ s : ExchangeInput,
      Runs M (exchangeBits s) (exchangeStage s)
        (6*((C : ℝ) * ((exchangeBits s).length + 1 : ℝ)^d) +
          3*(exchangeBits s).length + 32*(2 : ℝ)^(exchangeExponent s.I.n s.h) + 20) := by
  have hL : UnaryFn (fun z => roundsLog (exchangeN z)) := by
    simp only [roundsLog_eq]
    exact (UnaryFn.const 2).clog ((UnaryFn.const 2).mul exchangeN_fp)
  have hE : UnaryFn (fun z => exchangeExponent (exchangeN z) (exchangeH z)) :=
    (hL.mul exchangeH_fp).add (UnaryFn.const 1)
  obtain ⟨M,C,d,hM⟩ := runs_of_fp (bits_mem_FP hE)
  refine ⟨padMachine M,C,d, fun s => ?_⟩
  have h : Runs M (exchangeBits s) (natBits (exchangeExponent s.I.n s.h))
      ((C : ℝ) * ((exchangeBits s).length+1 : ℝ)^d) := by
    rw [← exchangeN_exact s,← exchangeH_exact s]
    exact hM _
  exact h.padEncoded

end SantaClaus
