import Lax109476Proofs.RamBitLength
import Lax109476Proofs.RationalSizeBounds
import Lax808846Proofs.Tactic

/-! Measure the binary width of a RAM register while preserving tapes and arrays. -/
set_option autoImplicit false
namespace FairDivision.FE.SpernerRecordedSlotMeshRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamBitLength Lax109476Proofs.RationalSizeBounds

def measure (src dst : String) : Com :=
  .seq (.assign "bits.v" (.var src)) (.seq bitLength (.assign dst (.var "bits.k")))

theorem measure_spec (src dst : String) (B x : ℕ)
    (hB : 2 < B) (hx : x < B) :
    Spec B (fun σ => σ.vars src = x) (measure src dst)
      (fun σ τ => τ.vars dst = x.size ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out) (12 * x.size + 10) := by
  have hs : x.size < B := (size_le_self x).trans_lt hx
  have phase : Spec B (fun σ=>σ.vars "bits.v"=x) bitLength
      (fun σ τ=>τ.vars "bits.k"=x.size ∧ τ.arrs=σ.arrs ∧ τ.inp=σ.inp ∧ τ.out=σ.out) (12*x.size+6) := by
    intro σ h
    obtain ⟨τ,run,_,k⟩:=bitLength_spec B x hB hx σ h
    exact ⟨τ,run,k,(by funext a; exact run.frame_arr a (by change a∉([] : List String);simp)),run.frame_inp (by decide),run.out_eq (by decide)⟩
  intro σ hsrc
  unfold measure
  run_vcg [phase]
  all_goals simp_all

end FairDivision.FE.SpernerRecordedSlotMeshRAM
