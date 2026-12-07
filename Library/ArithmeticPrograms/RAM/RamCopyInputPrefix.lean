import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerFrameCopyRAM
import Mathlib.Tactic

/-!
# Copy a bounded natural-word prefix and retain the input suffix

The existing three-instruction read/write/increment command is
independent of the source alphabet. This generic loop specializes its
Boolean proof to arbitrary machine words, with an explicit bound on
the copied prefix. It is the physical split primitive needed by the
retained FE QP/LP reply interface.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.RamCopyInputPrefix

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.Hardness.HZAnswerFrameCopyRAM

def Invariant («prefix» tail : List ℕ) (O : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "pack.i" ≤ «prefix».length ∧
  ρ.vars "pack.count" = «prefix».length ∧
  ρ.inp = «prefix».drop (ρ.vars "pack.i") ++ tail ∧
  ρ.out = O ++ «prefix».take (ρ.vars "pack.i")

theorem copy_step_spec
    (B : ℕ) («prefix» tail O : List ℕ)
    (hB : 1 < B) (hLengthB : «prefix».length < B)
    (hWordsB : ∀ z ∈ «prefix», z < B) :
    Spec B
      (fun ρ => Invariant «prefix» tail O ρ ∧
        ρ.vars "pack.i" < «prefix».length)
      copyAnswerBitStep
      (fun ρ τ => Invariant «prefix» tail O τ ∧
        τ.vars "pack.i" = ρ.vars "pack.i" + 1)
      7 := by
  intro ρ ⟨⟨hle, hcount, hinp, hout⟩, hlt⟩
  let i := ρ.vars "pack.i"
  have hi : i < «prefix».length := hlt
  have hiB : i < B := by omega
  have hiNextB : i + 1 < B := by omega
  have hwB : «prefix»[i] < B :=
    hWordsB «prefix»[i] (List.getElem_mem hi)
  have hin : ρ.inp =
      «prefix»[i] :: («prefix».drop (i + 1) ++ tail) := by
    rw [hinp]
    simpa only [List.cons_append] using
      congrArg (fun xs => xs ++ tail)
        (List.cons_getElem_drop_succ
          (l := «prefix») (n := i) (h := hi)).symm
  let υ : Env := { ρ.setVar "pack.bit" «prefix»[i] with
    inp := «prefix».drop (i + 1) ++ tail }
  have hrRead : Run B (.read "pack.bit") ρ υ 1 := by
    simpa [υ] using Run.read hin
  have heval : (Expr.var "pack.bit").evalB B υ =
      some «prefix»[i] := by
    apply evalB_var
    simpa [υ, Env.setVar] using hwB
  let θ : Env := { υ with out := υ.out ++ [«prefix»[i]] }
  have hrWrite : Run B (.write (.var "pack.bit")) υ θ 2 := by
    simpa [θ, Expr.size] using Run.write heval
  have hiθ : θ.vars "pack.i" = i := by
    simp [θ, υ, Env.setVar, i]
  have hevalI : (Expr.var "pack.i").evalB B θ = some i :=
    evalB_var (by simpa [hiθ] using hiB)
  have hevalOne : (Expr.lit 1).evalB B θ = some 1 :=
    evalB_lit (by omega)
  have hevalNext :
      (Expr.add (.var "pack.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (B := B) (op := Bop.add)
        (e := Expr.var "pack.i") (f := Expr.lit 1)
        (σ := θ) (m := i) (n := 1) hevalI hevalOne
        (by simpa only [Bop.apply_add] using hiNextB))
  let τ := θ.setVar "pack.i" (i + 1)
  have hrInc : Run B
      (.assign "pack.i" (.add (.var "pack.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hevalNext
  have hcountτ : τ.vars "pack.count" = «prefix».length := by
    simp [τ, θ, υ, Env.setVar, hcount]
  have hinτ : τ.inp = «prefix».drop (i + 1) ++ tail := rfl
  have houtτ : τ.out = O ++ «prefix».take (i + 1) := by
    change θ.out = _
    have houtρ : ρ.out = O ++ «prefix».take i := hout
    have htake : «prefix».take (i + 1) =
        «prefix».take i ++ [«prefix»[i]] :=
      List.take_succ_eq_append_getElem hi
    have houtθ : θ.out = ρ.out ++ [«prefix»[i]] := rfl
    rw [houtθ, houtρ, htake, List.append_assoc]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [copyAnswerBitStep] using
      hrRead.seq (hrWrite.seq hrInc)
  · refine ⟨?_, hcountτ, ?_, ?_⟩
    · simp [τ, i]
      omega
    · simpa [τ] using hinτ
    · simpa [τ] using houtτ
  · simp [τ, i]

/-- One fixed loop copies exactly the bounded prefix, leaving the
arbitrary suffix unread. The source cost is linear in prefix length. -/
theorem copy_prefix_spec
    (B : ℕ) («prefix» tail : List ℕ)
    (hB : 1 < B) (hLengthB : «prefix».length < B)
    (hWordsB : ∀ z ∈ «prefix», z < B) :
    Spec B
      (fun σ => σ.vars "pack.count" = «prefix».length ∧
        σ.inp = «prefix» ++ tail)
      copyAnswerPayload
      (fun σ τ => τ.out = σ.out ++ «prefix» ∧
        τ.inp = tail ∧
        τ.vars "pack.count" = «prefix».length)
      (11 * «prefix».length + 6) := by
  intro σ ⟨hcount, hinp⟩
  let I := Invariant «prefix» tail σ.out
  have hstep := copy_step_spec B «prefix» tail σ.out
    hB hLengthB hWordsB
  have hle : ∀ ρ, I ρ → ρ.vars "pack.i" ≤ «prefix».length :=
    fun _ h => h.1
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "pack.count" = «prefix».length :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "pack.i" "pack.count" I «prefix».length 7 hLengthB
    hle hlimit hstep
  have hpre : I (σ.setVar "pack.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simpa [Env.setVar] using hcount
    · simpa [Env.setVar] using hinp
    · simp [Env.setVar]
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  refine ⟨τ, ?_, ?_, ?_, hIτ.2.1⟩
  · simpa [copyAnswerPayload] using hr
  · simpa [hidxτ] using hIτ.2.2.2
  · have h := hIτ.2.2.1
    simpa [hidxτ] using h

end FairDivision.Optimization.RamCopyInputPrefix
