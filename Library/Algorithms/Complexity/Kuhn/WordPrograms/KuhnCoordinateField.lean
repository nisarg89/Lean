import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnPublicFPCodecs
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnFixedWidthReadRAM
import ArithmeticPrograms.Rational.RationalWordOpsFP

/-! Convert padded little-endian Kuhn coordinate fields to the canonical binary natural-number stream. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCoordinateField
open Complexity Complexity.Cobham FairDivision.Optimization RationalWordOpsFP
open SpernerKuhnPublicFPCodecs
abbrev W := List Bool
private def zeroStep (v : Fin 2→W) := caseBit₀ (nonemptyFlag (v 1)) (false::v 1) []
private def oneStep (v : Fin 2→W) := true::v 1
def minimal (s : W) := recNotation (fun _ : Fin 0→W=>[]) zeroStep oneStep s Fin.elim0
private theorem minLen (s : W) : (minimal s).length ≤ s.length := by
  induction s with
  | nil => decide
  | cons b s ih =>
    change ((bif b then oneStep else zeroStep) ![s,minimal s]).length≤(b::s).length
    cases b <;> cases h : minimal s <;> simp_all [oneStep,zeroStep]
theorem minimal_fp : minimal∈FP := by
  have z : Cobham zeroStep:=Cobham.iteFn (Cobham.nonemptyFn (.proj 1)) (Cobham.appendFn (Cobham.const [false]) (.proj 1)) (Cobham.const [])
  have o : Cobham oneStep:=Cobham.appendFn (Cobham.const [true]) (.proj 1)
  apply CobhamFP_subset_FP
  exact (Cobham.boundedRec (Cobham.const ([] : W)) z o (.proj 0) (fun s p=>by
    have hp : p=Fin.elim0:=by ext i;exact i.elim0
    subst p
    exact minLen s)).of_eq (fun v=>by congr 1;ext i;exact i.elim0)
theorem minimal_value (s : W) : minimal s=(Nat.fromBitsLE s).bits := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    let a:=Nat.fromBitsLE s
    have zero : a.bits=[] ↔ a=0 := by
      constructor
      · intro h
        have h':=congrArg Nat.fromBitsLE h
        rw [Nat.fromBitsLE_bits] at h'
        exact h'
      · intro hz; rw [hz];rfl
    change ((bif b then oneStep else zeroStep) ![s,minimal s])=_
    rw [ih,Nat.fromBitsLE_cons]
    change ((bif b then oneStep else zeroStep) ![s,a.bits])=_
    cases b with
    | false =>
      by_cases ha : a=0
      · change zeroStep ![s,a.bits] = (0+2*a).bits
        rw [ha];rfl
      · have hn:= fun h=>ha (zero.mp h)
        have hb:=Nat.bits_append_bit a false (fun h=>False.elim (ha h))
        have hval : Nat.bit false a=2*a:=by simp [Nat.bit]
        rw [hval] at hb
        cases he : a.bits with
        | nil => exact False.elim (hn he)
        | cons k l => simpa [zeroStep,he,Nat.add_comm,a] using hb.symm
    | true =>
      have hb:=Nat.bits_append_bit a true (fun _=>rfl)
      simpa [oneStep,Nat.bit,Nat.add_comm,a] using hb.symm
def field (s : W) := [false,false] ++ digitCode (minimal s)
theorem field_fp : field∈FP := by
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [false,false]) (mem_FP_comp minimal_fp digitCode_mem_FP)
theorem field_value (s : W) : field s=block [Nat.fromBitsLE s] := by
  rw [field,minimal_value]
  exact numberCode_eq _
theorem minimal_padded (v k : ℕ) (hv : v < 2^k) : minimal (SpernerKuhnFixedWidthBitsRAM.bits v k)=v.bits := by
  have same (s : W) : Nat.fromBitsLE s=Hardness.littleEndianValue s := by
    induction s with
    | nil => rfl
    | cons b s ih => rw [Nat.fromBitsLE_cons,ih];rfl
  rw [minimal_value,same,SpernerKuhnFixedWidthReadRAM.littleEndianValue_bits,Nat.mod_eq_of_lt hv]
theorem field_padded (v k : ℕ) (hv : v < 2^k) : field (SpernerKuhnFixedWidthBitsRAM.bits v k)=block [v] := by
  rw [field,minimal_padded _ _ hv]
  exact numberCode_eq _
end FairDivision.FE.MixedManna.KuhnCoordinateField
