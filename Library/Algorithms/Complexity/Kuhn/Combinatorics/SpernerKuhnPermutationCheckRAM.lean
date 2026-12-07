import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellFieldReadRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellPermDecode
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Total range and distinctness test for a raw Kuhn permutation

A fixed quadratic counted scan compares actual decoded fields. In
particular, the input is not required to be a permutation in the execution
theorem. The accepted case gives precisely the two hypotheses used by the
existing computable `kuhnFieldPerm` constructor. Its inverse is then
computed by the separately written linear inverse command.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnPermutationCheckRAM

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Exactly the range and earlier-entry conditions for the processed prefix. -/
def PrefixGood (xs : List ℕ) (k : ℕ) : Prop :=
  ∀ i < k, xs[i]! < xs.length ∧ ∀ j < i, xs[j]! ≠ xs[i]!

instance (xs : List ℕ) (k : ℕ) : Decidable (PrefixGood xs k) := by
  unfold PrefixGood
  infer_instance

@[simp] theorem prefixGood_zero (xs : List ℕ) : PrefixGood xs 0 := by
  intro i hi; omega

theorem prefixGood_succ (xs : List ℕ) (i : ℕ) :
    PrefixGood xs (i + 1) ↔ PrefixGood xs i ∧ xs[i]! < xs.length ∧
      ∀ j < i, xs[j]! ≠ xs[i]! := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h, hi, hsep⟩ j hj
    by_cases heq : j = i
    · subst j; exact ⟨hi, hsep⟩
    · exact h j (by omega)

/-- Pairwise inner pass. The flag is sticky once a failed comparison occurs. -/
def pairStep : Com :=
  .seq (.ite (.eq (.get "kuhn.perm" (.var "perm.j"))
      (.get "kuhn.perm" (.var "perm.i")))
    (.assign "kuhn.permutationValid" (.lit 0)) .skip)
    (.assign "perm.j" (.add (.var "perm.j") (.lit 1)))

def pairs : Com :=
  .seq (.assign "perm.j" (.lit 0))
    (.while (.lt (.var "perm.j") (.var "perm.i")) pairStep)

def step : Com :=
  .seq (.ite (.lt (.get "kuhn.perm" (.var "perm.i")) (.var "kuhn.dimension"))
    .skip (.assign "kuhn.permutationValid" (.lit 0)))
    (.seq pairs (.assign "perm.i" (.add (.var "perm.i") (.lit 1))))

def program : Com :=
  .seq (.assign "kuhn.permutationValid" (.lit 1))
    (.seq (.assign "perm.i" (.lit 0))
      (.while (.lt (.var "perm.i") (.var "kuhn.dimension")) step))

private def PairInvariant (xs : List ℕ) (i : ℕ) (G : Prop) [Decidable G]
    (σ : Env) : Prop :=
  σ.arrs "kuhn.perm" = xs ∧ σ.vars "perm.i" = i ∧
    σ.vars "perm.j" ≤ i ∧
    σ.vars "kuhn.permutationValid" =
      (if G ∧ ∀ j < σ.vars "perm.j", xs[j]! ≠ xs[i]! then 1 else 0)

private theorem separation_succ (xs : List ℕ) (i k : ℕ) :
    (∀ j < k + 1, xs[j]! ≠ xs[i]!) ↔
      (∀ j < k, xs[j]! ≠ xs[i]!) ∧ xs[k]! ≠ xs[i]! := by
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · rintro ⟨h, hk⟩ j hj
    by_cases heq : j = k
    · simpa [heq] using hk
    · exact h j (by omega)

private theorem pairStep_spec (xs : List ℕ) (i H B : ℕ)
    (G : Prop) [Decidable G] (hi : i < xs.length)
    (hvalues : ∀ v ∈ xs, v < H) (hB : xs.length + H + 8 < B) :
    Spec B (fun σ => PairInvariant xs i G σ ∧ σ.vars "perm.j" < i)
      pairStep
      (fun σ τ => PairInvariant xs i G τ ∧ τ.vars "perm.j" = σ.vars "perm.j" + 1)
      20 := by
  intro σ ⟨⟨ha, hiσ, hj, hflag⟩, hlt⟩
  have hjlen : σ.vars "perm.j" < xs.length := by omega
  have hvi : xs[i]! < H := by
    rw [getElem!_pos xs i hi]
    exact hvalues _ (List.getElem_mem hi)
  have hvj : xs[σ.vars "perm.j"]! < H := by
    rw [getElem!_pos xs (σ.vars "perm.j") hjlen]
    exact hvalues _ (List.getElem_mem hjlen)
  have hei : (Expr.get "kuhn.perm" (.var "perm.i")).evalB B σ =
      some xs[i]! := by
    apply evalB_get (k := i)
    · simpa only [hiσ] using
        (evalB_var (B := B) (σ := σ) (x := "perm.i") (by rw [hiσ]; omega))
    · rw [ha, List.getElem?_eq_getElem hi, getElem!_pos xs i hi]
    · omega
  have hej : (Expr.get "kuhn.perm" (.var "perm.j")).evalB B σ =
      some xs[σ.vars "perm.j"]! := by
    apply evalB_get (k := σ.vars "perm.j")
    · exact evalB_var (by omega)
    · rw [ha, List.getElem?_eq_getElem hjlen,
        getElem!_pos xs (σ.vars "perm.j") hjlen]
    · omega
  have hcmp := evalB_condEq hej hei
  let ρ := if xs[σ.vars "perm.j"]! = xs[i]! then
    σ.setVar "kuhn.permutationValid" 0 else σ
  have hchoose : Run B
      (.ite (.eq (.get "kuhn.perm" (.var "perm.j"))
        (.get "kuhn.perm" (.var "perm.i")))
        (.assign "kuhn.permutationValid" (.lit 0)) .skip) σ ρ 8 := by
    by_cases heq : xs[σ.vars "perm.j"]! = xs[i]!
    · have hb : (Cond.eq (.get "kuhn.perm" (.var "perm.j"))
          (.get "kuhn.perm" (.var "perm.i"))).evalB B σ = some true := by
        simpa only [heq,beq_self_eq_true] using hcmp
      simpa [ρ, heq, Cond.size, Expr.size] using
        (Run.ite_true (d := .skip) hb
          (Run.assign (evalB_lit (B := B) (σ := σ) (by omega : 0 < B))))
    · have hb : (Cond.eq (.get "kuhn.perm" (.var "perm.j"))
          (.get "kuhn.perm" (.var "perm.i"))).evalB B σ = some false := by
        simpa only [beq_eq_false_iff_ne.mpr heq] using hcmp
      have hr : Run B
          (.ite (.eq (.get "kuhn.perm" (.var "perm.j"))
            (.get "kuhn.perm" (.var "perm.i")))
            (.assign "kuhn.permutationValid" (.lit 0)) .skip) σ σ 7 := by
        simpa [Cond.size, Expr.size] using
          (Run.ite_false (c := .assign "kuhn.permutationValid" (.lit 0))
            hb (Run.skip (B := B) (σ := σ)))
      simpa only [ρ, if_neg heq] using hr.mono (K' := 8) (by decide)
  have hρarr : ρ.arrs = σ.arrs := by
    dsimp [ρ]
    split_ifs <;> rfl
  have hρi : ρ.vars "perm.i" = i := by
    dsimp [ρ]
    split_ifs <;> simpa [Env.setVar] using hiσ
  have hρj : ρ.vars "perm.j" = σ.vars "perm.j" := by
    dsimp [ρ]
    split_ifs <;> simp [Env.setVar]
  have hflagρ : ρ.vars "kuhn.permutationValid" =
      (if G ∧ ∀ j < σ.vars "perm.j" + 1, xs[j]! ≠ xs[i]! then 1 else 0) := by
    by_cases heq : xs[σ.vars "perm.j"]! = xs[i]!
    · have hbad : ¬ ∀ j < σ.vars "perm.j" + 1, xs[j]! ≠ xs[i]! := by
        intro h
        exact h (σ.vars "perm.j") (by omega) heq
      rw [show ρ=σ.setVar "kuhn.permutationValid" 0 by simp only [ρ,if_pos heq], if_neg (fun h=>hbad h.2)]
      rfl
    · simpa only [ρ, if_neg heq, separation_succ, ne_eq, heq,
        not_false_eq_true, and_true] using hflag
  let τ := ρ.setVar "perm.j" (σ.vars "perm.j" + 1)
  have hinc : Run B (.assign "perm.j" (.add (.var "perm.j") (.lit 1))) ρ τ 4 := by
    have hvar : (Expr.var "perm.j").evalB B ρ = some (σ.vars "perm.j") := by
      simpa only [hρj] using
        (evalB_var (B := B) (σ := ρ) (x := "perm.j") (by rw [hρj]; omega))
    simpa only [τ, Expr.size, Bop.apply_add] using
      (Run.assign (evalB_bin (op := .add) hvar
        (evalB_lit (by omega : 1 < B))
        (by omega : σ.vars "perm.j" + 1 < B)))
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa only [pairStep] using
      (hchoose.seq hinc).mono (K' := 20) (by decide)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ, hρarr] using ha
    · simpa [τ, Env.setVar] using hρi
    · change σ.vars "perm.j"+1 ≤ i
      omega
    · simpa [τ, Env.setVar] using hflagρ
  · simp [τ, Env.setVar]

/-- The inner scan accepts exactly when its incoming flag was set and no
prior raw entry equals this entry. -/
theorem pairs_spec (xs : List ℕ) (i H B : ℕ) (G : Prop) [Decidable G]
    (hi : i < xs.length) (hvalues : ∀ v ∈ xs, v < H)
    (hB : xs.length + H + 8 < B) :
    Spec B (fun σ => σ.arrs "kuhn.perm" = xs ∧ σ.vars "perm.i" = i ∧
      σ.vars "kuhn.permutationValid" = (if G then 1 else 0))
      pairs
      (fun σ τ => τ.vars "kuhn.permutationValid" =
          (if G ∧ ∀ j < i, xs[j]! ≠ xs[i]! then 1 else 0) ∧
        τ.vars "perm.i" = i ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (24 * i + 6) := by
  let I := PairInvariant xs i G
  have hloop := Spec.forRangeZero "perm.j" "perm.i" I i 20
    (by omega) (fun _ h => h.2.2.1) (fun _ h => h.2.1)
    (pairStep_spec xs i H B G hi hvalues hB)
  intro σ ⟨ha, hiσ, hflag⟩
  have hinit : I (σ.setVar "perm.j" 0) := by
    simpa [I, PairInvariant, Env.setVar] using And.intro ha (And.intro hiσ (And.intro
      (show 0 ≤ i from Nat.zero_le i) hflag))
  obtain ⟨τ, hr, hI, hj⟩ := hloop σ hinit
  refine ⟨τ, by simpa [pairs] using hr, ?_, hI.2.1,
    hr.frame_arrs_eqOn (by decide), hr.frame_inp (by decide), hr.out_eq (by decide)⟩
  simpa [I, PairInvariant, hj] using hI.2.2.2

private def Invariant (xs : List ℕ) (σ : Env) : Prop :=
  σ.arrs "kuhn.perm" = xs ∧ σ.vars "kuhn.dimension" = xs.length ∧
    σ.vars "perm.i" ≤ xs.length ∧
    σ.vars "kuhn.permutationValid" = (if PrefixGood xs (σ.vars "perm.i") then 1 else 0)

private theorem step_spec (xs : List ℕ) (H B : ℕ)
    (hvalues : ∀ v ∈ xs, v < H) (hB : xs.length + H + 8 < B) :
    Spec B (fun σ => Invariant xs σ ∧ σ.vars "perm.i" < xs.length)
      step
      (fun σ τ => Invariant xs τ ∧ τ.vars "perm.i" = σ.vars "perm.i" + 1)
      (24 * xs.length + 24) := by
  intro σ ⟨hI, hi⟩
  let i := σ.vars "perm.i"
  let G := PrefixGood xs i ∧ xs[i]! < xs.length
  have hvi : xs[i]! < H := by
    rw [getElem!_pos xs i hi]
    exact hvalues _ (List.getElem_mem hi)
  have hget : (Expr.get "kuhn.perm" (.var "perm.i")).evalB B σ =
      some xs[i]! := by
    apply evalB_get (k := i)
    · exact evalB_var (by omega)
    · rw [hI.1, List.getElem?_eq_getElem hi, getElem!_pos xs i hi]
    · omega
  have hdim : (Expr.var "kuhn.dimension").evalB B σ = some xs.length := by
    simpa only [hI.2.1] using
      (evalB_var (B := B) (σ := σ) (x := "kuhn.dimension") (by rw [hI.2.1]; omega))
  have hcond := evalB_condLt hget hdim
  have hguard : Spec B (fun ρ => ρ = σ)
      (.ite (.lt (.get "kuhn.perm" (.var "perm.i")) (.var "kuhn.dimension"))
        .skip (.assign "kuhn.permutationValid" (.lit 0)))
      (fun _ ρ => ρ.arrs "kuhn.perm" = xs ∧ ρ.vars "perm.i" = i ∧
        ρ.vars "kuhn.permutationValid" = (if G then 1 else 0)) 12 := by
    intro ρ hρ
    subst ρ
    by_cases hrange : xs[i]! < xs.length
    · have hb : (Cond.lt (.get "kuhn.perm" (.var "perm.i"))
          (.var "kuhn.dimension")).evalB B σ = some true := by
        simpa only [decide_eq_true hrange] using hcond
      refine ⟨σ, ?_, hI.1, rfl, ?_⟩
      · have hr : Run B
            (.ite (.lt (.get "kuhn.perm" (.var "perm.i")) (.var "kuhn.dimension"))
              .skip (.assign "kuhn.permutationValid" (.lit 0))) σ σ 6 := by
          simpa [Cond.size, Expr.size] using
            (Run.ite_true (d := .assign "kuhn.permutationValid" (.lit 0))
              hb (Run.skip (B := B) (σ := σ)))
        exact hr.mono (by decide)
      · simpa only [G, hrange, and_true] using hI.2.2.2
    · have hb : (Cond.lt (.get "kuhn.perm" (.var "perm.i"))
          (.var "kuhn.dimension")).evalB B σ = some false := by
        simpa only [decide_eq_false hrange] using hcond
      refine ⟨σ.setVar "kuhn.permutationValid" 0, ?_, ?_, ?_, ?_⟩
      · have hr : Run B
            (.ite (.lt (.get "kuhn.perm" (.var "perm.i")) (.var "kuhn.dimension"))
              .skip (.assign "kuhn.permutationValid" (.lit 0)))
            σ (σ.setVar "kuhn.permutationValid" 0) 7 := by
          simpa [Cond.size, Expr.size] using
            (Run.ite_false (c := .skip) hb
              (Run.assign (evalB_lit (B := B) (σ := σ) (by omega : 0 < B))))
        exact hr.mono (by decide)
      · exact hI.1
      · simp [Env.setVar, i]
      · rw [if_neg (show ¬G from fun h=>hrange h.2)]
        rfl
  obtain ⟨ρ, hfirst, haρ, hiρ, hflagρ⟩ := hguard σ rfl
  obtain ⟨υ, hpairs, hflagυ, hiυ, harrυ, hinυ, houtυ⟩ :=
    pairs_spec xs i H B G hi hvalues hB ρ ⟨haρ, hiρ, hflagρ⟩
  let τ := υ.setVar "perm.i" (i + 1)
  have hinc : Run B (.assign "perm.i" (.add (.var "perm.i") (.lit 1))) υ τ 4 := by
    have hvar : (Expr.var "perm.i").evalB B υ = some i := by
      simpa only [hiυ] using
        (evalB_var (B := B) (σ := υ) (x := "perm.i") (by rw [hiυ]; omega))
    simpa only [τ, Expr.size, Bop.apply_add] using
      (Run.assign (evalB_bin (op := .add) hvar
        (evalB_lit (by omega : 1 < B)) (by omega : i + 1 < B)))
  have hall := hfirst.seq (hpairs.seq hinc)
  refine ⟨τ, hall.mono (by omega), ?_, by simp [τ, i]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [τ, harrυ] using haρ
  · exact (hall.frame_var _ (by decide)).trans hI.2.1
  · simp [τ]; omega
  · simpa [τ, G, prefixGood_succ, and_assoc] using hflagυ

/-- Unconditional raw-array execution and exact success predicate. -/
theorem program_spec (xs : List ℕ) (H B : ℕ)
    (hvalues : ∀ v ∈ xs, v < H) (hB : xs.length + H + 8 < B) :
    Spec B (fun σ => σ.arrs "kuhn.perm" = xs ∧
      σ.vars "kuhn.dimension" = xs.length)
      program
      (fun σ τ => τ.vars "kuhn.permutationValid" =
          (if PrefixGood xs xs.length then 1 else 0) ∧
        τ.vars "kuhn.dimension" = xs.length ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((24 * xs.length + 28) * xs.length + 8) := by
  let I := Invariant xs
  have hloop := Spec.forRangeZero "perm.i" "kuhn.dimension" I xs.length
    (24 * xs.length + 24) (by omega)
    (fun _ h => h.2.2.1) (fun _ h => h.2.1) (step_spec xs H B hvalues hB)
  intro σ ⟨ha, hd⟩
  let υ := σ.setVar "kuhn.permutationValid" 1
  have hset : Run B (.assign "kuhn.permutationValid" (.lit 1)) σ υ 2 :=
    Run.assign (evalB_lit (by omega : 1 < B))
  have hpre : I (υ.setVar "perm.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [υ] using ha
    · simpa [υ, Env.setVar] using hd
    · simp [Env.setVar]
    · simp [υ, Env.setVar, prefixGood_zero]
  obtain ⟨τ, hrLoop, hI, hdone⟩ := hloop υ hpre
  have hall := hset.seq hrLoop
  refine ⟨τ, ?_, ?_, hI.2.1, ?_, ?_, ?_⟩
  · simpa only [program] using hall.mono
      (K' := (24 * xs.length + 28) * xs.length + 8)
      (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega)
  · simpa only [hdone] using hI.2.2.2
  · exact hall.frame_arrs_eqOn (by decide)
  · exact hall.frame_inp (by decide)
  · exact hall.out_eq (by decide)

/-- The raw prefix test is exactly finite range plus injectivity. -/
theorem prefixGood_ofFn_iff {d : ℕ} (p : Fin d → ℕ) :
    PrefixGood (List.ofFn p) d ↔
      (∀ i, p i < d) ∧ Function.Injective p := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      simpa [getElem!_pos, i.isLt] using (h i.val i.isLt).1
    · intro i j hij
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsep := (h j.val j.isLt).2 i.val hlt
        apply hsep
        simpa [getElem!_pos, i.isLt, j.isLt] using hij
      · have hsep := (h i.val i.isLt).2 j.val hgt
        apply hsep
        simpa [getElem!_pos, i.isLt, j.isLt] using hij.symm
  · rintro ⟨hrange, hinj⟩ i hi
    let a : Fin d := ⟨i, hi⟩
    refine ⟨by simpa [a, getElem!_pos, hi] using hrange a, ?_⟩
    intro j hj heq
    have hjd : j < d := by omega
    let b : Fin d := ⟨j, hjd⟩
    have hab : p b = p a := by
      simpa [a, b, getElem!_pos, hi, getElem!_pos, hjd] using heq
    have hval := congrArg Fin.val (hinj hab)
    simp [a,b] at hval
    omega

/-- Exactly the range and injectivity conditions consumed by the existing
field decoder, with no assumption that the raw fields form a cell. -/
theorem fields_success_iff {d q : ℕ} (f : KuhnCellFields d q) :
    PrefixGood (SpernerKuhnCellFieldReadRAM.permValues f) d ↔
      (∀ i : Fin d, (f.perm i).toNat < d) ∧
        Function.Injective (kuhnFieldPermFun f) := by
  rw [SpernerKuhnCellFieldReadRAM.permValues, prefixGood_ofFn_iff]
  constructor
  · rintro ⟨hrange, hinj⟩
    refine ⟨hrange, ?_⟩
    intro i j hij
    apply hinj
    have h := congrArg Fin.val hij
    simpa [kuhnFieldPermFun, hrange] using h
  · rintro ⟨hrange, hinj⟩
    refine ⟨hrange, ?_⟩
    intro i j hij
    apply hinj
    apply Fin.ext
    simpa [kuhnFieldPermFun, hrange] using hij

end FairDivision.FE.SpernerKuhnPermutationCheckRAM
