import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCoordinateRAM
import Lax109476Proofs.RamZeroArray
import Lax808846Proofs.Lib.Fill
import Mathlib.Tactic

/-!
# Checked natural-array inversion of the Kuhn forward permutation

One counted pass fills the inverse with the dimension sentinel; a second
pass checks range and duplicate roots while storing the inverse positions.
The canonical-permutation theorem proves that every true cell passes and
that the resulting array is exactly its inverse permutation. The source
keeps explicit failure flags for the later arbitrary-word validity parser.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnPermutationInverseRAM

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamZeroArray

/-- Dimension is a data word, so the filler contains no dimension literal. -/
def fillInverse : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.while (.lt (.var "vec.i") (.var "vec.n"))
      (Lib.Fill.put "kuhn.inverse" "vec.i" (.var "vec.n")))

theorem fillInverse_spec (d B : ℕ) (hB : d + 2 < B) :
    Spec B (fun σ => (σ.arrs "kuhn.inverse").length = d ∧
      σ.vars "vec.n" = d ∧ σ.vars "kuhn.dimension" = d)
      fillInverse
      (fun σ τ => τ.arrs "kuhn.inverse" = List.replicate d d ∧
        τ.vars "kuhn.dimension" = d ∧
        (∀ name ≠ "kuhn.inverse", τ.arrs name = σ.arrs name) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out) (11 * d + 6) := by
  have hfill := Lib.Fill.loop_spec B d "kuhn.inverse" "vec.i" "vec.n"
    (.var "vec.n") (fun _ => d) (by decide) (by omega)
    (by
      intro σ _ hlimit _
      have hFit : σ.vars "vec.n" < B := by rw [hlimit]; omega
      simpa only [hlimit] using (evalB_var hFit))
  intro σ ⟨hlen, hn, hd⟩
  obtain ⟨τ, hr, ⟨g,harr,hg⟩, _⟩ := hfill σ ⟨exists_arrOf _ _ hlen, hn⟩
  refine ⟨τ, by simpa [fillInverse] using hr, ?_, ?_, ?_,
    hr.frame_inp (by decide), hr.out_eq (by decide)⟩
  · rw [harr, Lax808846Proofs.Reasoning.replicate_eq_arrOf]
    exact Lax808846Proofs.Reasoning.arrOf_congr hg
  · exact (hr.frame_var _ (by decide)).trans hd
  · intro name hname
    exact hr.frame_arr name (by simp [Lib.Fill.put, Com.warrs, hname])

/-- Read a root index, reject out-of-range or previously seen roots, then
store the actual inverse position. No failed branch reads an invalid index. -/
def step : Com :=
  .seq (.assign "inverse.root" (.get "kuhn.perm" (.var "inverse.i")))
    (.seq (.ite (.lt (.var "inverse.root") (.var "kuhn.dimension"))
      (.seq (.ite (.lt (.get "kuhn.inverse" (.var "inverse.root")) (.var "kuhn.dimension"))
        (.assign "kuhn.permutationValid" (.lit 0)) .skip)
        (.store "kuhn.inverse" (.var "inverse.root") (.var "inverse.i")))
      (.assign "kuhn.permutationValid" (.lit 0)))
      (.assign "inverse.i" (.add (.var "inverse.i") (.lit 1))))

def inversePrefix {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : ℕ) : List ℕ :=
  List.ofFn (fun root => if (σ.symm root).val < k then (σ.symm root).val else d)

def Invariant {d : ℕ} (σ : Equiv.Perm (Fin d)) (ρ : Env) : Prop :=
  ρ.vars "kuhn.dimension" = d ∧ ρ.vars "inverse.i" ≤ d ∧
    ρ.vars "kuhn.permutationValid" = 1 ∧
    ρ.arrs "kuhn.perm" = List.ofFn (fun j => (σ j).val) ∧
    ρ.arrs "kuhn.inverse" = inversePrefix σ (ρ.vars "inverse.i")

private theorem inversePrefix_step {d : ℕ} (σ : Equiv.Perm (Fin d))
    (i : ℕ) (hi : i < d) :
    (inversePrefix σ i).set (σ ⟨i, hi⟩).val i = inversePrefix σ (i + 1) := by
  apply List.ext_getElem
  · simp [inversePrefix]
  · intro root hr hs
    have hrD : root < d := by simpa [inversePrefix] using hr
    let r : Fin d := ⟨root, hrD⟩
    by_cases heq : root = (σ ⟨i,hi⟩).val
    · have hroot : r = σ ⟨i,hi⟩ := Fin.ext heq
      simp [inversePrefix, List.getElem_set, heq, r, hroot]
    · have hnot : (σ.symm r).val ≠ i := by
        intro h
        have hx : σ.symm r = ⟨i,hi⟩ := Fin.ext h
        have hy := congrArg σ hx
        simp only [Equiv.apply_symm_apply] at hy
        exact heq (congrArg Fin.val hy)
      have hrootNe : (σ ⟨i,hi⟩).val ≠ root := Ne.symm heq
      have hiff : (σ.symm r).val < i + 1 ↔ (σ.symm r).val < i := by omega
      simp only [inversePrefix, List.getElem_set, List.getElem_ofFn,
        hrootNe, ↓reduceIte]
      change (if (σ.symm r).val < i then (σ.symm r).val else d) =
        (if (σ.symm r).val < i+1 then (σ.symm r).val else d)
      simp only [hiff]

/-- On the canonical forward fields every check succeeds and the exact
inverse prefix grows by one. -/
theorem step_spec {d : ℕ} (σ : Equiv.Perm (Fin d)) (B : ℕ) (hB : d + 3 < B) :
    Spec B (fun ρ => Invariant σ ρ ∧ ρ.vars "inverse.i" < d)
      step (fun ρ τ => Invariant σ τ ∧ τ.vars "inverse.i" = ρ.vars "inverse.i" + 1 ∧
        τ.inp = ρ.inp ∧ τ.out = ρ.out ∧
        ∀ name ≠ "kuhn.inverse", τ.arrs name = ρ.arrs name) 50 := by
  intro ρ ⟨⟨hd, hi, hvalid, hperm, hinv⟩, hlt⟩
  let i := ρ.vars "inverse.i"
  let root := σ ⟨i,hlt⟩
  have hroot : root.val < d := root.isLt
  have hreadPerm : (ρ.arrs "kuhn.perm")[i]! = root.val := by
    rw [hperm]
    simp [root, i, getElem!_pos, hlt]
  have hreadInverse : (ρ.arrs "kuhn.inverse")[root.val]! = d := by
    rw [hinv]
    simp [inversePrefix, root, i, getElem!_pos, root.isLt]
  have hupdate := inversePrefix_step σ i hlt
  unfold step
  run_vcg
  all_goals simp_all [Invariant, root, i, inversePrefix, Env.setVar,
    getElem!_pos, List.length_ofFn]
  all_goals omega

def scan : Com :=
  .seq (.assign "kuhn.permutationValid" (.lit 1))
    (.seq (.assign "inverse.i" (.lit 0))
      (.while (.lt (.var "inverse.i") (.var "kuhn.dimension")) step))

def program : Com :=
  .seq (.assign "vec.n" (.var "kuhn.dimension")) (.seq fillInverse scan)

/-- A single finite source computes the inverse of every canonical Kuhn
permutation, in time linear in dimension. -/
theorem program_spec {d : ℕ} (σ : Equiv.Perm (Fin d)) (B : ℕ) (hB : d + 3 < B) :
    Spec B (fun ρ => ρ.vars "kuhn.dimension" = d ∧
      ρ.arrs "kuhn.perm" = List.ofFn (fun j => (σ j).val) ∧
      (ρ.arrs "kuhn.inverse").length = d)
      program
      (fun ρ τ => τ.arrs "kuhn.inverse" = List.ofFn (fun j => (σ.symm j).val) ∧
        τ.vars "kuhn.permutationValid" = 1 ∧ τ.vars "kuhn.dimension" = d ∧
        (∀ name ≠ "kuhn.inverse", τ.arrs name = ρ.arrs name) ∧
        τ.inp = ρ.inp ∧ τ.out = ρ.out) (70 * d + 30) := by
  let I := Invariant σ
  have hStep : Spec B (fun ρ => I ρ ∧ ρ.vars "inverse.i" < d) step
      (fun ρ τ => I τ ∧ τ.vars "inverse.i" = ρ.vars "inverse.i"+1) 50 :=
    (step_spec σ B hB).post (fun _ _ _ h => ⟨h.1,h.2.1⟩)
  have hloop := Spec.forRangeZero (B := B) "inverse.i" "kuhn.dimension" I d 50
    (by omega) (fun _ h => h.2.1) (fun _ h => h.1) hStep
  have hfill := fillInverse_spec d B (by omega)
  intro ρ ⟨hd,hperm,hlen⟩
  let υ := ρ.setVar "vec.n" d
  have hAssign : Run B (.assign "vec.n" (.var "kuhn.dimension")) ρ υ 2 := by
    apply Run.assign
    simpa only [hd] using
      (evalB_var (B := B) (σ := ρ) (x := "kuhn.dimension") (by omega))
  obtain ⟨θ,hFillRun,hInverseθ,hDimensionθ,hArraysθ,hInputθ,hOutputθ⟩ :=
    hfill υ ⟨by simpa [υ] using hlen, by simp [υ], by simpa [υ] using hd⟩
  have hPermutationθ : θ.arrs "kuhn.perm" = List.ofFn (fun j => (σ j).val) :=
    (hArraysθ "kuhn.perm" (by decide)).trans hperm
  let ξ := θ.setVar "kuhn.permutationValid" 1
  have hValid : Run B (.assign "kuhn.permutationValid" (.lit 1)) θ ξ 2 := by
    apply Run.assign
    exact evalB_lit (by omega)
  have hInitial : I (ξ.setVar "inverse.i" 0) := by
    simp [I,Invariant,ξ,Env.setVar,hDimensionθ,hPermutationθ,hInverseθ,
      inversePrefix,List.ofFn_const]
  obtain ⟨τ,hLoopRun,hInvariantτ,hCounterτ⟩ := hloop ξ hInitial
  have hFull : Run B program ρ τ
      (2+((11*d+6)+(2+((50+4)*d+6)))) := by
    simpa only [program,scan] using hAssign.seq (hFillRun.seq (hValid.seq hLoopRun))
  refine ⟨τ,hFull.mono (by omega),?_,hInvariantτ.2.2.1,hInvariantτ.1,?_,
    hFull.frame_inp (by decide),hFull.out_eq (by decide)⟩
  · rw [hInvariantτ.2.2.2.2,hCounterτ]
    unfold inversePrefix
    apply congrArg List.ofFn
    funext j
    simp only [(σ.symm j).isLt,ite_true]
  · intro name hName
    exact hFull.frame_arr name (by
      simp [program,scan,fillInverse,step,Lib.Fill.put,Com.warrs,hName])

end FairDivision.FE.SpernerKuhnPermutationInverseRAM
