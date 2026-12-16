import SantaClaus.Algorithm.ExchangeNumbers

/-! Total bounded readers for the instance and depth inside an exchange request. -/
noncomputable section
namespace SantaClaus
open Complexity

def exchangeN (w : Word) :=
  let x := frameBody (frameBody w)
  cappedNat (frameBody x) (x.length + 1)

def exchangeH (w : Word) :=
  max 1 (cappedNat (fieldAt (frameBody w) 1) (roundsLog (exchangeN w)))

theorem exchangeN_fp : UnaryFn exchangeN := by
  have hx := mem_FP_comp frameBody_fp frameBody_fp
  exact cappedNat_fp (mem_FP_comp hx frameBody_fp)
    ((UnaryFn.length hx).add (UnaryFn.const 1))

theorem exchangeH_fp : UnaryFn exchangeH := by
  have hl : UnaryFn (fun w => roundsLog (exchangeN w)) := by
    simp only [roundsLog_eq]
    exact (UnaryFn.const 2).clog ((UnaryFn.const 2).mul exchangeN_fp)
  exact (UnaryFn.const 1).max
    (cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 1)) hl)

theorem exchangeN_exact (s : ExchangeInput) : exchangeN (exchangeBits s) = s.I.n := by
  simp only [exchangeN,exchangeBits,request,encode,frameBody_pack]
  exact cappedNat_bits (Capped.dimensions s.I).2

theorem exchangeH_exact (s : ExchangeInput) : exchangeH (exchangeBits s) = s.h := by
  rw [exchangeH,exchangeN_exact,exchangeBits,frameBody_pack,request,
    fieldAt_pack _ _ (by simp)]
  change max 1 (cappedNat (natBits s.h) _) = _
  rw [cappedNat_bits s.depth.2,max_eq_right s.depth.1]

end SantaClaus
