import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnGeometryCheckRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnPermutationInverseRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellValiditySound
import Mathlib.Tactic

/-!
# Complete raw-array Kuhn cell validity machine

This is a concrete implementation of the existing field decoder's tests:
range and distinctness, finite permutation inversion, every partial vertex,
and the barycentric mass. Invalid permutations are rejected before any
inverse lookup. The result is the decoder's actual success bit, rather
than a predicate which presupposes a valid input cell.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnCellValidityRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open SpernerKuhnCellFieldReadRAM SpernerKuhnGeometryCheckRAM

/-- The last mass comparison preserves a previously failed geometry flag. -/
def finishMass : Com :=
  .ite (.eq (.var "kuhn.sum") (.var "kuhn.q")) .skip
    (.assign "kuhn.cellValid" (.lit 0))

def acceptedBranch : Com :=
  .seq SpernerKuhnPermutationInverseRAM.program
    (.seq vertices (.seq sumBase finishMass))

def branch : Com :=
  .ite (.eq (.var "kuhn.permutationValid") (.lit 1))
    acceptedBranch (.assign "kuhn.cellValid" (.lit 0))

def program : Com :=
  .seq SpernerKuhnPermutationCheckRAM.program branch

private theorem permValues_eq {d q : ℕ} (f : KuhnCellFields d q)
    (hrange : ∀ i : Fin d, (f.perm i).toNat < d)
    (hinj : Function.Injective (kuhnFieldPermFun f)) :
    permValues f = List.ofFn (fun i => ((kuhnFieldPerm f hinj) i).val) := by
  apply congrArg List.ofFn
  funext i
  simp [kuhnFieldPerm, finPermOfInjective, kuhnFieldPermFun, hrange i]

private theorem success_iff {d q : ℕ} (f : KuhnCellFields d q)
    (hrange : ∀ i : Fin d, (f.perm i).toNat < d)
    (hinj : Function.Injective (kuhnFieldPermFun f)) :
    (kuhnCellFromFields? f).isSome = true ↔
      (∑ i : Fin (d + 1), (f.base i).toNat) = q ∧
        ∀ k i : Fin (d + 1),
          0 ≤ ((f.base i).toNat : ℤ) + voff (kuhnFieldPerm f hinj) k i := by
  by_cases hs : (∑ i : Fin (d + 1), (f.base i).toNat) = q
  · by_cases hv : ∀ k i : Fin (d + 1),
        0 ≤ ((f.base i).toNat : ℤ) + voff (kuhnFieldPerm f hinj) k i
    · simp [kuhnCellFromFields?, hrange, hinj, hs, hv]
    · simp [kuhnCellFromFields?, hrange, hinj, hs, hv]
  · simp [kuhnCellFromFields?, hrange, hinj, hs]

/-- Every raw fixed-width tuple has an execution. The final Boolean is
exactly the success Boolean of `kuhnCellFromFields?`. -/
theorem program_spec {d q : ℕ} (f : KuhnCellFields d q) (B : ℕ)
    (hB : d + (d + 1) * (2 ^ q.size + 1) + 2 ^ d.size + q + 64 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d ∧ σ.vars "kuhn.q" = q ∧
      σ.arrs "kuhn.base" = baseValues f ∧ σ.arrs "kuhn.perm" = permValues f ∧
      (σ.arrs "kuhn.inverse").length = d)
      program
      (fun σ τ => τ.vars "kuhn.cellValid" =
          (if (kuhnCellFromFields? f).isSome then 1 else 0) ∧
        τ.vars "kuhn.dimension" = d ∧ τ.vars "kuhn.q" = q ∧
        τ.arrs "kuhn.base" = baseValues f ∧ τ.arrs "kuhn.perm" = permValues f ∧
        τ.inp = σ.inp ∧ τ.out = σ.out ∧
        (∀ a ≠ "kuhn.inverse", τ.arrs a = σ.arrs a))
      (500 * (d + 1) ^ 2 + 100) := by
  let H := 2 ^ q.size
  let K := 2 ^ d.size
  let good := SpernerKuhnPermutationCheckRAM.PrefixGood (permValues f) d
  have hbase : ∀ x ∈ baseValues f, x ≤ H := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (f.base i).isLt.le
  have hperm : ∀ x ∈ permValues f, x < K := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (f.perm i).isLt
  have hlen : (permValues f).length = d := by
    simp only [permValues, List.length_ofFn]
  have hbound : d + (d + 1) * (H + 1) + K + q + 64 < B := hB
  have hproduct : H ≤ (d + 1) * (H + 1) :=
    (Nat.le_succ H).trans
      (Nat.le_mul_of_pos_left (H + 1) (Nat.succ_pos d))
  have hpadB : d + (d + 1) * (H + 1) + 8 < B :=
    (Nat.add_le_add
      ((Nat.le_add_right (d + (d + 1) * (H + 1)) K).trans
        (Nat.le_add_right (d + (d + 1) * (H + 1) + K) q))
      (by decide : 8 ≤ 64)).trans_lt hbound
  have hHB : d + H + 8 < B :=
    (Nat.add_le_add_right (Nat.add_le_add_left hproduct d) 8).trans_lt hpadB
  have hsumB : (d + 1) * (H + 1) + 8 < B :=
    (Nat.add_le_add_right
      (Nat.le_add_left ((d + 1) * (H + 1)) d) 8).trans_lt hpadB
  have hpermB : d + K + 8 < B :=
    (Nat.add_le_add
      ((Nat.add_le_add_right
        (Nat.le_add_right d ((d + 1) * (H + 1))) K).trans
          (Nat.le_add_right (d + (d + 1) * (H + 1) + K) q))
      (by decide : 8 ≤ 64)).trans_lt hbound
  have hdSmallB : d + 3 < B :=
    (Nat.add_le_add (Nat.le_add_right d K)
      (by decide : 3 ≤ 8)).trans_lt hpermB
  have hEightB : 8 < B :=
    (Nat.le_add_left 8 (d + K)).trans_lt hpermB
  have hqB : q < B :=
    ((Nat.le_add_left q (d + (d + 1) * (H + 1) + K)).trans
      (Nat.le_add_right (d + (d + 1) * (H + 1) + K + q) 64)).trans_lt hbound
  intro σ ⟨hd, hq, hab, hap, hilen⟩
  obtain ⟨ρ, hcheck, hflagρ, hdρ, harrρ, hinρ, houtρ⟩ :=
    SpernerKuhnPermutationCheckRAM.program_spec (permValues f) K B hperm
      (by simpa only [hlen] using hpermB) σ
      ⟨hap, by simpa only [hlen] using hd⟩
  have hflag : ρ.vars "kuhn.permutationValid" = (if good then 1 else 0) := by
    simpa only [good, hlen] using hflagρ
  have hdρ' : ρ.vars "kuhn.dimension" = d := by simpa only [hlen] using hdρ
  have hqρ : ρ.vars "kuhn.q" = q := (hcheck.frame_var _ (by decide)).trans hq
  by_cases hg : good
  · obtain ⟨hrange, hinj⟩ := SpernerKuhnPermutationCheckRAM.fields_success_iff f |>.mp hg
    let p := kuhnFieldPerm f hinj
    have hforward : permValues f = List.ofFn (fun i => (p i).val) :=
      permValues_eq f hrange hinj
    have hinverse : ∀ x ∈ List.ofFn (fun i => (p.symm i).val), x < d := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (p.symm i).isLt
    obtain ⟨υ, hi, hinvυ, _, hdυ, hframeυ, hinυ, houtυ⟩ :=
      SpernerKuhnPermutationInverseRAM.program_spec p B hdSmallB ρ
        ⟨hdρ', by simpa [harrρ, hap] using hforward,
          by simpa [harrρ] using hilen⟩
    have hbaseυ : υ.arrs "kuhn.base" = baseValues f :=
      (hframeυ _ (by decide)).trans (by simpa [harrρ] using hab)
    obtain ⟨θ, hv, hvalidθ, hdθ, harrθ, hinθ, houtθ⟩ :=
      vertices_spec (baseValues f) (List.ofFn (fun i => (p.symm i).val)) d H B
        (by simp [baseValues]) (by simp) hbase hinverse hHB υ
        ⟨hbaseυ, hinvυ, hdυ⟩
    obtain ⟨κ, hs, hsumκ, hdκ, harrκ, hinκ, houtκ⟩ :=
      sumBase_spec (baseValues f) d H B (by simp [baseValues]) hbase hsumB θ
        ⟨by simpa [harrθ] using hbaseυ, hdθ⟩
    have hqκ : κ.vars "kuhn.q" = q := by
      rw [hs.frame_var _ (by decide), hv.frame_var _ (by decide),
        hi.frame_var _ (by decide), hqρ]
    have hvalidκ : κ.vars "kuhn.cellValid" =
        (if ∀ k i : Fin (d + 1),
          0 ≤ ((f.base i).toNat : ℤ) + voff p k i then 1 else 0) := by
      rw [hs.frame_var _ (by decide)]
      have hsigned := safe_iff_signed
        (fun i : Fin (d + 1) => (f.base i).toNat) p
      simpa only [baseValues, hsigned] using hvalidθ
    have hsumκ' : κ.vars "kuhn.sum" = ∑ i : Fin (d + 1), (f.base i).toNat :=
      hsumκ.trans (field_sum f)
    have hsumLe : (∑ i : Fin (d + 1), (f.base i).toNat) ≤
        (d + 1) * H := by
      calc
        (∑ i : Fin (d + 1), (f.base i).toNat) ≤
            ∑ _i : Fin (d + 1), H :=
          Finset.sum_le_sum (fun i _ => (f.base i).isLt.le)
        _ = (d + 1) * H := by simp
    have hsumSmallB : (∑ i : Fin (d + 1), (f.base i).toNat) < B := by
      calc
        (∑ i : Fin (d + 1), (f.base i).toNat) ≤ (d + 1) * H := hsumLe
        _ ≤ (d + 1) * (H + 1) := Nat.mul_le_mul_left _ (Nat.le_succ H)
        _ ≤ (d + 1) * (H + 1) + 8 := Nat.le_add_right _ _
        _ < B := hsumB
    have hfinish : Spec B (fun μ => μ = κ) finishMass
        (fun _ τ => τ.vars "kuhn.cellValid" =
          (if (kuhnCellFromFields? f).isSome then 1 else 0)) 8 := by
      intro μ hμ
      subst μ
      have hsuccess : (kuhnCellFromFields? f).isSome = true ↔
          (∑ i : Fin (d + 1), (f.base i).toNat) = q ∧
            ∀ k i : Fin (d + 1),
              0 ≤ ((f.base i).toNat : ℤ) + voff p k i := by
        simpa only [p] using success_iff f hrange hinj
      have hsumEval : (Expr.var "kuhn.sum").evalB B κ =
          some (∑ i : Fin (d + 1), (f.base i).toNat) := by
        simpa only [hsumκ'] using
          (evalB_var (B := B) (σ := κ) (x := "kuhn.sum")
            (by rw [hsumκ']; exact hsumSmallB))
      have hqEval : (Expr.var "kuhn.q").evalB B κ = some q := by
        simpa only [hqκ] using
          (evalB_var (B := B) (σ := κ) (x := "kuhn.q")
            (by rw [hqκ]; exact hqB))
      have htest := evalB_condEq (B := B)
        (e := Expr.var "kuhn.sum") (f := Expr.var "kuhn.q")
        (σ := κ) (m := ∑ i : Fin (d + 1), (f.base i).toNat) (n := q)
        hsumEval hqEval
      by_cases hmass : (∑ i : Fin (d + 1), (f.base i).toNat) = q
      · have hguard : (Cond.eq (.var "kuhn.sum") (.var "kuhn.q")).evalB B κ =
            some true := by simpa [hmass] using htest
        have hr : Run B finishMass κ κ 8 := by
          simpa only [finishMass] using
            (Run.ite_true (d := .assign "kuhn.cellValid" (.lit 0))
              hguard (Run.skip (B := B) (σ := κ))).mono (K' := 8)
                (by simp [Cond.size, Expr.size])
        refine ⟨κ, hr, ?_⟩
        simpa only [hsuccess, hmass, true_and] using hvalidκ
      · have hguard : (Cond.eq (.var "kuhn.sum") (.var "kuhn.q")).evalB B κ =
            some false := by simpa [hmass] using htest
        have hnone : ¬ (kuhnCellFromFields? f).isSome = true := by
          intro h
          exact hmass (hsuccess.mp h).1
        let ζ := κ.setVar "kuhn.cellValid" 0
        have hz : Run B (.assign "kuhn.cellValid" (.lit 0)) κ ζ 2 := by
          simpa [ζ, Expr.size] using
            (Run.assign (x := "kuhn.cellValid")
              (evalB_lit (B := B) (σ := κ) (by omega : 0 < B)))
        have hr : Run B finishMass κ ζ 8 := by
          simpa only [finishMass] using
            (Run.ite_false (c := .skip) hguard hz).mono (K' := 8)
              (by simp [Cond.size, Expr.size])
        exact ⟨ζ, hr, by simp [ζ, hnone]⟩
    obtain ⟨τ, hf, hvalidτ⟩ := hfinish κ rfl
    have hguard : (Cond.eq (.var "kuhn.permutationValid") (.lit 1)).evalB B ρ =
        some true := by
      have hflag1 : ρ.vars "kuhn.permutationValid" = 1 := by
        simpa only [if_pos hg] using hflag
      have hvar : (Expr.var "kuhn.permutationValid").evalB B ρ = some 1 := by
        simpa only [hflag1] using
          (evalB_var (B := B) (σ := ρ) (x := "kuhn.permutationValid")
            (by rw [hflag1]; omega))
      simpa using
        (evalB_condEq (B := B) (e := Expr.var "kuhn.permutationValid")
          (f := Expr.lit 1) (σ := ρ) (m := 1) (n := 1) hvar
          (evalB_lit (by omega : 1 < B)))
    have haccepted : Run B acceptedBranch ρ τ
        (70 * d + 30 + ((116 * (d + 1) + 14) * (d + 1) + 12) +
          (14 * (d + 1) + 12) + 8) := by
      simpa [acceptedBranch, Nat.add_assoc] using hi.seq (hv.seq (hs.seq hf))
    have hb : Run B branch ρ τ
        (4 + (70 * d + 30 + ((116 * (d + 1) + 14) * (d + 1) + 12) +
          (14 * (d + 1) + 12) + 8)) := by
      exact Run.ite_true hguard haccepted
    have hall := hcheck.seq hb
    refine ⟨τ, hall.mono (K' := 500 * (d + 1) ^ 2 + 100) (by simp only [hlen]; nlinarith), hvalidτ,
      (hall.frame_var _ (by decide)).trans hd,
      (hall.frame_var _ (by decide)).trans hq, ?_, ?_,
      hall.frame_inp (by decide), hall.out_eq (by decide), ?_⟩
    · exact (hall.frame_arr _ (by decide)).trans hab
    · exact (hall.frame_arr _ (by decide)).trans hap
    · intro a ha
      exact hall.frame_arr a (by simp [program, branch, acceptedBranch,
        SpernerKuhnPermutationCheckRAM.program, SpernerKuhnPermutationCheckRAM.step,
        SpernerKuhnPermutationCheckRAM.pairs, SpernerKuhnPermutationCheckRAM.pairStep,
        SpernerKuhnPermutationInverseRAM.program, SpernerKuhnPermutationInverseRAM.scan,
        SpernerKuhnPermutationInverseRAM.step, SpernerKuhnPermutationInverseRAM.fillInverse,
        Lax808846Proofs.Reasoning.Lib.Fill.put, vertices, vertexStep, coordinates,
        coordinateStep, SpernerKuhnCoordinateRAM.program, sumBase, sumStep,
        finishMass, Com.warrs, ha])
  · have hnone : kuhnCellFromFields? f = none := by
      by_cases hrange : ∀ i : Fin d, (f.perm i).toNat < d
      · have hinj : ¬ Function.Injective (kuhnFieldPermFun f) := by
          intro hinj
          exact hg ((SpernerKuhnPermutationCheckRAM.fields_success_iff f).mpr ⟨hrange,hinj⟩)
        simp [kuhnCellFromFields?, hrange, hinj]
      · simp [kuhnCellFromFields?, hrange]
    let τ := ρ.setVar "kuhn.cellValid" 0
    have hz : Run B (.assign "kuhn.cellValid" (.lit 0)) ρ τ 2 := by
      simpa [τ, Expr.size] using Run.assign (evalB_lit (B := B) (σ := ρ) (by omega : 0 < B))
    have hguard : (Cond.eq (.var "kuhn.permutationValid") (.lit 1)).evalB B ρ =
        some false := by
      have hflag0 : ρ.vars "kuhn.permutationValid" = 0 := by
        simpa only [if_neg hg] using hflag
      have hvar : (Expr.var "kuhn.permutationValid").evalB B ρ = some 0 := by
        simpa only [hflag0] using
          (evalB_var (B := B) (σ := ρ) (x := "kuhn.permutationValid")
            (by rw [hflag0]; omega))
      simpa using
        (evalB_condEq (B := B) (e := Expr.var "kuhn.permutationValid")
          (f := Expr.lit 1) (σ := ρ) (m := 0) (n := 1) hvar
          (evalB_lit (by omega : 1 < B)))
    have hb : Run B branch ρ τ 6 := Run.ite_false hguard hz
    have hall := hcheck.seq hb
    refine ⟨τ, hall.mono (K' := 500 * (d + 1) ^ 2 + 100) (by simp only [hlen]; nlinarith), by simp [τ,hnone],
      (hall.frame_var _ (by decide)).trans hd,
      (hall.frame_var _ (by decide)).trans hq, ?_, ?_,
      hall.frame_inp (by decide), hall.out_eq (by decide), ?_⟩
    · simpa [τ,harrρ] using hab
    · simpa [τ,harrρ] using hap
    · intro a ha; simp [τ,harrρ]

end FairDivision.FE.SpernerKuhnCellValidityRAM
