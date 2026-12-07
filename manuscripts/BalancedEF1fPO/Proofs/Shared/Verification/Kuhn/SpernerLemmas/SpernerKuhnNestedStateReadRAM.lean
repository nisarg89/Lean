import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedCellPayloadRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerRegisterBitLength
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Source flag and binary face-tag reader for the actual nested Kuhn word

There is one fixed command for every n and mesh. A source word checks every
remaining bit for zero; a cell word checks its actual binary tag before
using the corresponding lower-dimensional payload parser. An out-of-range
tag is rejected without an array read. Wrong external word lengths are
handled by the enclosing Boolean-word guard, so every theorem here keeps
the exact following tape explicit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FairDivision.FE.SpernerKuhnNestedStateReadRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame
open SpernerKuhnFixedWidthBitsRAM SpernerKuhnCellFieldReadRAM
open SpernerKuhnNestedCellPayloadRAM

/-- Widths are measured inside the machine, including the zero mesh case. -/
def widths : Com :=
  .seq (SpernerRecordedSlotMeshRAM.measure "kuhn.q" "kuhn.qbits")
    (SpernerRecordedSlotMeshRAM.measure "kuhn.topDimension" "kuhn.nbits")

/-- Number of bits following the source flag. -/
def remainder : Expr :=
  .add (.var "kuhn.nbits")
    (.add (.mul (.add (.var "kuhn.topDimension") (.lit 1)) (.var "kuhn.qbits"))
      (.mul (.var "kuhn.topDimension") (.var "kuhn.nbits")))

def source : Com :=
  .seq (.assign "padding.count" remainder)
    (.seq SpernerKuhnZeroPaddingRAM.program
      (.assign "state.valid" (.var "padding.valid")))

def goodTag : Com :=
  .seq (.assign "kuhn.dimension" (.add (.var "state.face") (.lit 1)))
    (.seq (SpernerRecordedSlotMeshRAM.measure "kuhn.dimension" "kuhn.dbits")
      (.seq SpernerKuhnNestedCellPayloadRAM.program
        (.assign "state.valid" (.var "kuhn.cellValid"))))

def cell : Com :=
  .seq (.assign "graph.header.len" (.var "kuhn.nbits"))
    (.seq SpernerKuhnFixedWidthReadRAM.program
      (.seq (.assign "state.face" (.var "fixed.decoded"))
        (.ite (.lt (.var "state.face") (.var "kuhn.topDimension"))
          goodTag (.assign "state.valid" (.lit 0)))))

def dispatch : Com :=
  .seq (.read "state.isSource")
    (.ite (.eq (.var "state.isSource") (.lit 1)) source cell)

def program : Com := .seq widths dispatch

/-- All quantities evaluated by the parser fit a word with this explicit
instance-only envelope. The binary width of this envelope is polynomial
in the physical nested word width. -/
def wordBound (n q : ℕ) : ℕ :=
  n + (n + 1) * (2 ^ q.size + 1) + 2 ^ (n.size + 1) + q +
    kuhnNestedWordBits n q + 512

theorem register_bounds {n q B : ℕ} (hB : wordBound n q < B) :
    n + 4 < B ∧ q < B ∧ 2 ^ (n.size + 1) < B ∧ kuhnNestedWordBits n q + 4 < B ∧
      n + (n + 1) * (2 ^ q.size + 1) + 2 ^ (n.size + 1) + q +
        kuhnNestedWordBits n q + 128 < B := by
  unfold wordBound at hB
  generalize (n + 1) * (2 ^ q.size + 1) = entries at hB ⊢
  generalize (2 : ℕ) ^ (n.size + 1) = tags at hB ⊢
  omega

theorem widths_spec (n q B : ℕ) (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q)
      widths
      (fun σ τ => τ.vars "kuhn.qbits" = q.size ∧ τ.vars "kuhn.nbits" = n.size ∧
        τ.vars "kuhn.topDimension" = n ∧ τ.vars "kuhn.q" = q ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (12 * q.size + 12 * n.size + 20) := by
  obtain ⟨hn4,hq,_,_,_⟩ := register_bounds hB
  have hn : n < B := by omega
  have ht : 2 < B := by omega
  have hqspec := spec_with_fields ["kuhn.topDimension","kuhn.q"]
    (SpernerRecordedSlotMeshRAM.measure_spec "kuhn.q" "kuhn.qbits" B q ht hq)
    (by intro x hx; simp only [List.mem_cons,List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide) (by decide)
  have hnspec := spec_with_fields ["kuhn.qbits","kuhn.topDimension","kuhn.q"]
    (SpernerRecordedSlotMeshRAM.measure_spec "kuhn.topDimension" "kuhn.nbits" B n ht hn)
    (by intro x hx; simp only [List.mem_cons,List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide) (by decide)
  intro σ hσ
  unfold widths
  run_vcg [hqspec,hnspec]
  all_goals simp_all [FieldsAgree]
  all_goals omega

/-- Source words are accepted exactly when every nonflag bit is zero. -/
theorem source_spec (n q B : ℕ) (rest : List Bool) (tail : List ℕ)
    (hlen : rest.length = kuhnNestedWordBits n q - 1)
    (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.qbits" = q.size ∧
      σ.vars "kuhn.nbits" = n.size ∧ σ.inp = bitWords rest ++ tail)
      source
      (fun σ τ => τ.vars "state.valid" = (if rest.all Bool.not then 1 else 0) ∧
        τ.inp = tail ∧ τ.out = σ.out ∧ τ.arrs = σ.arrs)
      (18 * rest.length + 30) := by
  obtain ⟨hn4,hq,_,hwidth4,_⟩ := register_bounds hB
  have hrest : rest.length + 4 < B := by omega
  have hqsize : q.size < B := (Lax109476Proofs.RationalSizeBounds.size_le_self q).trans_lt hq
  unfold kuhnNestedWordBits at hwidth4
  have hp := SpernerKuhnZeroPaddingRAM.program_spec rest tail B hrest
  intro σ ⟨hn,hq,hnb,hin⟩
  unfold source remainder
  run_vcg [hp]
  all_goals simp_all [kuhnNestedWordBits,Env.setVar]
  all_goals first | omega | (split <;> omega)

/-- A tag outside Fin n is rejected before the payload is inspected.
In particular this covers every false-source word when n=0. -/
theorem invalid_tag_spec (n q tag B : ℕ) (tail : List ℕ)
    (htag : tag < 2 ^ n.size) (houtside : n ≤ tag)
    (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧
      σ.vars "kuhn.nbits" = n.size ∧ σ.inp = bitWords (bits tag n.size) ++ tail)
      cell
      (fun σ τ => τ.vars "state.valid" = 0 ∧ τ.vars "state.face" = tag ∧
        τ.inp = tail ∧ τ.out = σ.out ∧ τ.arrs = σ.arrs)
      (25 * n.size + 30) := by
  obtain ⟨hn4,_,hp,_,_⟩ := register_bounds hB
  have hwidth : n.size < B := (Lax109476Proofs.RationalSizeBounds.size_le_self n).trans_lt (by omega)
  have htagB : tag < B := htag.trans ((Nat.pow_le_pow_right (by decide)
    (by omega : n.size ≤ n.size + 1)).trans_lt hp)
  have hread := spec_with_fields ["kuhn.topDimension"]
    (SpernerKuhnFixedWidthReadRAM.padded_spec tag n.size tail B htag hp)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide) (by decide)
  have impossible : Spec B (fun _ => False) goodTag (fun _ _ => False) 0 := by
    intro _ h
    exact h.elim
  intro σ hσ
  unfold cell
  run_vcg [hread, impossible]
  all_goals simp_all [FieldsAgree,Env.setVar]
  all_goals omega

/-- The successful tag branch still accepts arbitrary malformed cell
fields and padding; its bit is exactly the conjunction of their checks. -/
theorem valid_tag_spec {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool) (tail : List ℕ) (B : ℕ)
    (hpadding : padding.length = paddingLength n q (j.val + 1))
    (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
      σ.vars "kuhn.qbits" = q.size ∧ σ.vars "kuhn.nbits" = n.size ∧
      σ.arrs "kuhn.base" = List.replicate (j.val + 2) 0 ∧
      σ.arrs "kuhn.perm" = List.replicate (j.val + 1) 0 ∧
      (σ.arrs "kuhn.inverse").length = j.val + 1 ∧
      σ.inp = bitWords (bits j.val n.size ++
        eolWordToList (kuhnCellFieldsWord f) ++ padding) ++ tail)
      cell
      (fun σ τ => τ.vars "state.valid" =
          (if (kuhnCellFromFields? f).isSome = true ∧ padding.all Bool.not = true then 1 else 0) ∧
        τ.vars "state.face" = j.val ∧ τ.vars "kuhn.dimension" = j.val + 1 ∧
        τ.arrs "kuhn.base" = baseValues f ∧ τ.arrs "kuhn.perm" = permValues f ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (700 * (n + 1) ^ 2 + 100 * (n + 1) * (q.size + n.size + 1) +
        20 * kuhnNestedWordBits n q + 300) := by
  obtain ⟨hn4,_,hp,_,hpayload⟩ := register_bounds hB
  have hnB : n < B := by omega
  have hwidth : n.size < B := (Lax109476Proofs.RationalSizeBounds.size_le_self n).trans_lt hnB
  have htag : j.val < 2 ^ n.size := j.isLt.trans (Nat.lt_size_self n)
  have hread := spec_with_fields
    ["kuhn.topDimension","kuhn.q","kuhn.qbits","kuhn.nbits"]
    (SpernerKuhnFixedWidthReadRAM.padded_spec j.val n.size
      (bitWords (eolWordToList (kuhnCellFieldsWord f) ++ padding) ++ tail) B htag hp)
    (by intro x hx; simp only [List.mem_cons,List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hm := spec_with_fields
    ["state.face","kuhn.topDimension","kuhn.q","kuhn.qbits","kuhn.nbits","kuhn.dimension"]
    (SpernerRecordedSlotMeshRAM.measure_spec "kuhn.dimension" "kuhn.dbits"
      B (j.val + 1) (by omega) (by omega))
    (by intro x hx; simp only [List.mem_cons,List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hv := spec_with_write_frame ["state.face"]
    (SpernerKuhnNestedCellPayloadRAM.program_spec j f padding tail B hpadding hpayload)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide)
  have hsize : (j.val + 1).size ≤ n.size := Nat.size_le_size (by omega)
  have hpad : padding.length ≤ kuhnNestedWordBits n q := by
    rw [hpadding]
    unfold paddingLength kuhnNestedWordBits
    omega
  have hsmallRank : j.val + 1 ≤ n := j.isLt
  have hlargeRank : j.val + 2 ≤ n + 1 := by omega
  have hbaseCost := Nat.mul_le_mul_left (25 * q.size + 30) hlargeRank
  have hpermCost := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 25 hsize) 30)
    (show j.val + 1 ≤ n + 1 by omega)
  have hcheckCost := Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hlargeRank 2)
  have hfieldCost : (25 * q.size + 30) * (n + 1) + (25 * n.size + 30) * (n + 1) ≤
      100 * (n + 1) * (q.size + n.size + 1) := by
    nlinarith only [Nat.zero_le ((n + 1) * q.size), Nat.zero_le ((n + 1) * n.size)]
  have hcost : 25 * n.size + 12 * (j.val + 1).size +
      (25 * q.size + 30) * (j.val + 2) + (25 * (j.val + 1).size + 30) * (j.val + 1) +
      500 * (j.val + 2) ^ 2 + 18 * padding.length + 260 ≤
      700 * (n + 1) ^ 2 + 100 * (n + 1) * (q.size + n.size + 1) +
        20 * kuhnNestedWordBits n q + 300 := by
    have hsq : n ≤ (n + 1) ^ 2 := by nlinarith only [Nat.zero_le (n ^ 2)]
    have hns : n.size ≤ n := Lax109476Proofs.RationalSizeBounds.size_le_self n
    omega
  intro σ hσ
  unfold cell goodTag
  run_vcg [hread,hm,hv]
  all_goals simp_all [FieldsAgree,bitWords,List.map_append,List.append_assoc,Env.setVar]
  all_goals first | omega | (split <;> omega)

end FairDivision.FE.SpernerKuhnNestedStateReadRAM
