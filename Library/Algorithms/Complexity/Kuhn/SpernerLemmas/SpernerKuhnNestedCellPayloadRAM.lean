import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCanonicalListFields
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellValidityRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnZeroPaddingRAM
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordList
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordCanonical
import Mathlib.Tactic

/-!
# Checked lower-face payload including all canonical padding

After the face tag is decoded, the actual payload reader consumes its own
coordinate/permutation field widths, validates those raw fields, and checks
all remaining common-width padding. No well-formedness premise is imposed
on either the cell fields or the padding bits.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnNestedCellPayloadRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open SpernerKuhnCellFieldReadRAM

def paddingCount : Com :=
  .assign "padding.count"
    (.sub (.add (.mul (.add (.var "kuhn.topDimension") (.lit 1)) (.var "kuhn.qbits"))
        (.mul (.var "kuhn.topDimension") (.var "kuhn.nbits")))
      (.add (.mul (.add (.var "kuhn.dimension") (.lit 1)) (.var "kuhn.qbits"))
        (.mul (.var "kuhn.dimension") (.var "kuhn.dbits"))))

/-- Padding rejection is sticky with respect to the geometric success bit. -/
def finish : Com :=
  .ite (.eq (.var "padding.valid") (.lit 1)) .skip
    (.assign "kuhn.cellValid" (.lit 0))

def program : Com :=
  .seq SpernerKuhnCellFieldReadRAM.program
    (.seq SpernerKuhnCellValidityRAM.program
      (.seq paddingCount (.seq SpernerKuhnZeroPaddingRAM.program finish)))

/-- Actual raw payload execution, retaining an arbitrary following tape. -/
theorem program_spec {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool)
    (tail : List ℕ) (B : ℕ)
    (hpadding : padding.length = paddingLength n q (j.val + 1))
    (hB : n + (n + 1) * (2 ^ q.size + 1) + 2 ^ (n.size + 1) + q +
      kuhnNestedWordBits n q + 128 < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
      σ.vars "kuhn.dimension" = j.val + 1 ∧
      σ.vars "kuhn.qbits" = q.size ∧ σ.vars "kuhn.nbits" = n.size ∧
      σ.vars "kuhn.dbits" = (j.val + 1).size ∧
      σ.arrs "kuhn.base" = List.replicate (j.val + 2) 0 ∧
      σ.arrs "kuhn.perm" = List.replicate (j.val + 1) 0 ∧
      (σ.arrs "kuhn.inverse").length = j.val + 1 ∧
      σ.inp = bitWords (eolWordToList (kuhnCellFieldsWord f) ++ padding) ++ tail)
      program
      (fun σ τ => τ.vars "kuhn.cellValid" =
          (if (kuhnCellFromFields? f).isSome = true ∧ padding.all Bool.not = true then 1 else 0) ∧
        τ.arrs "kuhn.base" = baseValues f ∧ τ.arrs "kuhn.perm" = permValues f ∧
        τ.vars "kuhn.dimension" = j.val + 1 ∧ τ.vars "kuhn.topDimension" = n ∧
        τ.vars "kuhn.q" = q ∧ τ.inp = tail ∧ τ.out = σ.out)
      ((25 * q.size + 30) * (j.val + 2) +
        (25 * (j.val + 1).size + 30) * (j.val + 1) +
        500 * (j.val + 2) ^ 2 + 18 * padding.length + 180) := by
  let d := j.val + 1
  have hdn : d ≤ n := by dsimp [d]; omega
  have hsize : d.size ≤ n.size := Nat.size_le_size hdn
  have comp := Nat.add_le_add_right (Nat.le_add_right n ((n+1)*(2^q.size+1))) (2^(n.size+1)+q+kuhnNestedWordBits n q+128)
  have hlower : n + kuhnNestedWordBits n q + ((n+1)*(2^q.size+1))+128 < B := by nlinarith only [hB, Nat.zero_le (2^(n.size+1)),Nat.zero_le q]
  have hnB : n + 4 < B := by omega
  have hwordB : kuhnNestedWordBits n q + 4 < B := by omega
  have hq : 2 ^ (q.size + 1) < B := by
    have hn : 2 ≤ n + 1 := by have := j.isLt; omega
    have hm := Nat.mul_le_mul_right (2 ^ q.size + 1) hn
    have hprod : (n + 1) * (2 ^ q.size + 1) < B := by omega
    calc
      2 ^ (q.size + 1) = 2 * 2 ^ q.size := by simp [pow_succ, Nat.mul_comm]
      _ ≤ 2 * (2 ^ q.size + 1) := Nat.mul_le_mul_left 2 (Nat.le_succ _)
      _ ≤ (n + 1) * (2 ^ q.size + 1) := hm
      _ < B := hprod
  have hd : 2 ^ (d.size + 1) < B := by
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
      (Nat.add_le_add_right hsize 1)
    exact hp.trans_lt (by omega)
  have hvalidB : d + (d + 1) * (2 ^ q.size + 1) + 2 ^ d.size + q + 64 < B := by
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
      (show d.size ≤ n.size + 1 by omega)
    have hm := Nat.mul_le_mul_right (2 ^ q.size + 1) (Nat.add_le_add_right hdn 1)
    omega
  have hpadle : padding.length ≤ kuhnNestedWordBits n q := by
    rw [hpadding]
    unfold paddingLength kuhnNestedWordBits
    omega
  have hpadB : padding.length + 4 < B :=
    (Nat.add_le_add_right hpadle 4).trans_lt hwordB
  have hcountB : d + 4 < B := (Nat.add_le_add_right hdn 4).trans_lt hnB
  have htopB : (n + 1) * q.size + n * n.size < B := by
    have htop : (n + 1) * q.size + n * n.size ≤ kuhnNestedWordBits n q := by
      unfold kuhnNestedWordBits
      omega
    exact htop.trans_lt (by omega : kuhnNestedWordBits n q < B)
  have hcellB : (d + 1) * q.size + d * d.size < B := by
    have hcell : (d + 1) * q.size + d * d.size ≤ (n + 1) * q.size + n * n.size := by
      simpa only [kuhnCellWordBits, d] using kuhnCellWordBits_le_nested (q := q) j
    exact hcell.trans_lt htopB
  have hqsizeB : q.size < B := (Nat.lt_two_pow_self : q.size < 2 ^ q.size).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : q.size ≤ q.size + 1)).trans_lt hq)
  have hnsizeB : n.size < B := by
    have hw := hwordB
    unfold kuhnNestedWordBits at hw
    omega
  have hdsizeB : d.size < B := hsize.trans_lt hnsizeB
  have hpaddingEq :
      ((n + 1) * q.size + n * n.size) - ((d + 1) * q.size + d * d.size) = padding.length := by
    simpa only [paddingLength, kuhnCellWordBits, d] using hpadding.symm
  intro σ ⟨hnσ,hqσ,hdσ,hqb,hnb,hdb,hab,hap,hil,hin⟩
  obtain ⟨ρ, hr, habρ, hapρ, hinρ, hdρ, hqbρ, hdbρ, houtρ, hframeρ⟩ :=
    SpernerKuhnCellFieldReadRAM.program_spec f (bitWords padding ++ tail) B
      hq (by simpa [d] using hd) (by simpa only [d] using hcountB) σ
      ⟨hdσ,hqb,hdb,by simpa [d] using hab,hap,
        by simpa [bitWords,List.map_append,List.append_assoc] using hin⟩
  obtain ⟨υ,hv,hvalid,hdυ,hqυ,habυ,hapυ,hinυ,houtυ,hframeυ⟩ :=
    SpernerKuhnCellValidityRAM.program_spec f B (by simpa [d] using hvalidB) ρ
      ⟨hdρ,(hr.frame_var _ (by decide)).trans hqσ,habρ,hapρ,
        by simpa [hframeρ "kuhn.inverse" (by decide) (by decide)] using hil⟩
  have hnυ : υ.vars "kuhn.topDimension" = n :=
    (hv.frame_var _ (by decide)).trans ((hr.frame_var _ (by decide)).trans hnσ)
  have hqbυ : υ.vars "kuhn.qbits" = q.size :=
    (hv.frame_var _ (by decide)).trans hqbρ
  have hnbυ : υ.vars "kuhn.nbits" = n.size :=
    (hv.frame_var _ (by decide)).trans ((hr.frame_var _ (by decide)).trans hnb)
  have hdbυ : υ.vars "kuhn.dbits" = d.size := by
    simpa [d] using (hv.frame_var "kuhn.dbits" (by decide)).trans hdbρ
  let θ := υ.setVar "padding.count" padding.length
  have eN : (Expr.var "kuhn.topDimension").evalB B υ = some n :=
    evalB_var_iff.mpr ⟨hnυ.symm, by rw [hnυ]; omega⟩
  have eD : (Expr.var "kuhn.dimension").evalB B υ = some d :=
    evalB_var_iff.mpr ⟨by simpa only [d] using hdυ.symm, by rw [hdυ]; omega⟩
  have eQ : (Expr.var "kuhn.qbits").evalB B υ = some q.size :=
    evalB_var_iff.mpr ⟨hqbυ.symm, by rw [hqbυ]; exact hqsizeB⟩
  have eNB : (Expr.var "kuhn.nbits").evalB B υ = some n.size :=
    evalB_var_iff.mpr ⟨hnbυ.symm, by rw [hnbυ]; exact hnsizeB⟩
  have eDB : (Expr.var "kuhn.dbits").evalB B υ = some d.size :=
    evalB_var_iff.mpr ⟨hdbυ.symm, by rw [hdbυ]; exact hdsizeB⟩
  have eOne : (Expr.lit 1).evalB B υ = some 1 := evalB_lit (by omega)
  have eN1 : (Expr.add (.var "kuhn.topDimension") (.lit 1)).evalB B υ = some (n + 1) := by
    simpa only [Expr.add_def, Bop.apply_add] using
      evalB_bin (op := .add) eN eOne (by simpa only [Expr.add_def, Bop.apply_add] using (show n + 1 < B by omega))
  have eD1 : (Expr.add (.var "kuhn.dimension") (.lit 1)).evalB B υ = some (d + 1) := by
    simpa only [Expr.add_def, Bop.apply_add] using
      evalB_bin (op := .add) eD eOne (by simpa only [Expr.add_def, Bop.apply_add] using (show d + 1 < B by omega))
  have eNQ : (Expr.mul (.add (.var "kuhn.topDimension") (.lit 1))
      (.var "kuhn.qbits")).evalB B υ = some ((n + 1) * q.size) := by
    simpa only [Expr.mul_def, Bop.apply_mul] using evalB_bin (op := .mul) eN1 eQ
      (by simpa only [Expr.mul_def, Bop.apply_mul] using (show (n + 1) * q.size < B by omega))
  have eNN : (Expr.mul (.var "kuhn.topDimension") (.var "kuhn.nbits")).evalB B υ =
      some (n * n.size) := by
    simpa only [Expr.mul_def, Bop.apply_mul] using evalB_bin (op := .mul) eN eNB
      (by simpa only [Expr.mul_def, Bop.apply_mul] using (show n * n.size < B by omega))
  have eTop : (Expr.add (.mul (.add (.var "kuhn.topDimension") (.lit 1)) (.var "kuhn.qbits"))
      (.mul (.var "kuhn.topDimension") (.var "kuhn.nbits"))).evalB B υ =
      some ((n + 1) * q.size + n * n.size) := by
    simpa only [Expr.add_def, Bop.apply_add] using evalB_bin (op := .add) eNQ eNN
      (by simpa only [Expr.add_def, Bop.apply_add] using htopB)
  have eDQ : (Expr.mul (.add (.var "kuhn.dimension") (.lit 1))
      (.var "kuhn.qbits")).evalB B υ = some ((d + 1) * q.size) := by
    simpa only [Expr.mul_def, Bop.apply_mul] using evalB_bin (op := .mul) eD1 eQ
      (by simpa only [Expr.mul_def, Bop.apply_mul] using (show (d + 1) * q.size < B by omega))
  have eDD : (Expr.mul (.var "kuhn.dimension") (.var "kuhn.dbits")).evalB B υ =
      some (d * d.size) := by
    simpa only [Expr.mul_def, Bop.apply_mul] using evalB_bin (op := .mul) eD eDB
      (by simpa only [Expr.mul_def, Bop.apply_mul] using (show d * d.size < B by omega))
  have eCell : (Expr.add (.mul (.add (.var "kuhn.dimension") (.lit 1)) (.var "kuhn.qbits"))
      (.mul (.var "kuhn.dimension") (.var "kuhn.dbits"))).evalB B υ =
      some ((d + 1) * q.size + d * d.size) := by
    simpa only [Expr.add_def, Bop.apply_add] using evalB_bin (op := .add) eDQ eDD
      (by simpa only [Expr.add_def, Bop.apply_add] using hcellB)
  have eCount : (Expr.sub
      (.add (.mul (.add (.var "kuhn.topDimension") (.lit 1)) (.var "kuhn.qbits"))
        (.mul (.var "kuhn.topDimension") (.var "kuhn.nbits")))
      (.add (.mul (.add (.var "kuhn.dimension") (.lit 1)) (.var "kuhn.qbits"))
        (.mul (.var "kuhn.dimension") (.var "kuhn.dbits")))).evalB B υ = some padding.length := by
    simpa only [Expr.sub_def, Bop.apply_sub, hpaddingEq] using evalB_bin (op := .sub) eTop eCell
      (by simpa only [Expr.sub_def, Bop.apply_sub, hpaddingEq] using (show padding.length < B by omega))
  have hcount20 : Run B paddingCount υ θ 20 := by
    simpa only [paddingCount, θ, Expr.add_def, Expr.mul_def, Expr.sub_def, Expr.size] using Run.assign (x := "padding.count") eCount
  have hcount : Run B paddingCount υ θ 23 := hcount20.mono (by decide)
  obtain ⟨κ,hp,hpvalid,_,_,hinκ,houtκ,harrκ⟩ :=
    SpernerKuhnZeroPaddingRAM.program_spec padding tail B hpadB θ
      ⟨by simp [θ],by simpa [θ,hinυ] using hinρ⟩
  have hvκ : κ.vars "kuhn.cellValid" = (if (kuhnCellFromFields? f).isSome then 1 else 0) := by
    rw [hp.frame_var _ (by decide),hcount.frame_var _ (by decide),hvalid]
  have hfinish : Spec B (fun μ => μ = κ) finish
      (fun _ τ => τ.vars "kuhn.cellValid" =
        (if (kuhnCellFromFields? f).isSome = true ∧ padding.all Bool.not = true then 1 else 0)) 8 := by
    intro μ hμ; subst μ
    have honeB : 1 < B := by omega
    have hzeroB : 0 < B := by omega
    by_cases hpad : padding.all Bool.not = true
    · have eValid : (Expr.var "padding.valid").evalB B κ = some 1 :=
        evalB_var_iff.mpr ⟨by simpa [hpad] using hpvalid.symm, by rw [hpvalid]; simpa [hpad] using honeB⟩
      have hcond : (Cond.eq (.var "padding.valid") (.lit 1)).evalB B κ = some true :=
        evalB_condEq eValid (evalB_lit honeB)
      have hrun : Run B finish κ κ 5 := Run.ite_true hcond Run.skip
      refine ⟨κ, hrun.mono (by decide), ?_⟩
      simpa [hpad] using hvκ
    · have eValid : (Expr.var "padding.valid").evalB B κ = some 0 :=
        evalB_var_iff.mpr ⟨by simpa [hpad] using hpvalid.symm, by rw [hpvalid]; simpa [hpad] using hzeroB⟩
      have hcond : (Cond.eq (.var "padding.valid") (.lit 1)).evalB B κ = some false :=
        evalB_condEq eValid (evalB_lit honeB)
      have hrun : Run B finish κ (κ.setVar "kuhn.cellValid" 0) 6 :=
        Run.ite_false hcond (Run.assign (evalB_lit hzeroB))
      refine ⟨κ.setVar "kuhn.cellValid" 0, hrun.mono (by decide), ?_⟩
      simp [hpad]
  obtain ⟨τ,hf,hflagτ⟩ := hfinish κ rfl
  have hall := hr.seq (hv.seq (hcount.seq (hp.seq hf)))
  refine ⟨τ,hall.mono (by
    rw [show j.val + 1 + 1 = j.val + 2 by omega]
    omega),hflagτ,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hf.frame_arr "kuhn.base" (by decide), harrκ,
      hcount.frame_arr "kuhn.base" (by decide)]
    exact habυ
  · rw [hf.frame_arr "kuhn.perm" (by decide), harrκ,
      hcount.frame_arr "kuhn.perm" (by decide)]
    exact hapυ
  · exact (hall.frame_var _ (by decide)).trans hdσ
  · exact (hall.frame_var _ (by decide)).trans hnσ
  · exact (hall.frame_var _ (by decide)).trans hqσ
  · rw [hf.frame_inp (by decide),hinκ]
  · rw [hf.out_eq (by decide),houtκ,hcount.out_eq (by decide),houtυ,houtρ]

/-- The actual accepted fields are exactly the input fields; the runtime
pass does not choose a new geometric cell. -/
theorem accepted_fields {d q : ℕ} (f : KuhnCellFields d q) (c : Cell d q)
    (h : kuhnCellFromFields? f = some c) : kuhnCellFields c = f :=
  kuhnCellFields_of_accepted f c h

end FairDivision.FE.SpernerKuhnNestedCellPayloadRAM
