import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerFrameCopyRAM
import Mathlib.Tactic

/-!
# Fixed prefix copier for the public paired answer frame

After the public self-delimiting source length is read, the physical
input consists of the source bits followed by the HZ answer bits. This
fixed counted loop copies exactly the source prefix and leaves the
answer suffix unread. Unlike the earlier full-suffix copier, its loop
invariant retains an arbitrary unread tail. This is the physical split
needed before inserting an answer-length cell for the typed graph
producer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicFramePrefixCopyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZAnswerFrameCopyRAM

/-- The copied prefix and unread suffix partition the original
source-plus-answer physical bit tape at the current loop index. -/
def CopyPrefixInvariant
    (source answer : List Bool) (O : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "pack.i" ≤ source.length ∧
  ρ.vars "pack.count" = source.length ∧
  ρ.inp = (bitWords source).drop
      (ρ.vars "pack.i") ++ bitWords answer ∧
  ρ.out = O ++ (bitWords source).take
      (ρ.vars "pack.i")

/-- One fixed source-prefix copy step, with the HZ answer suffix
preserved exactly. -/
theorem copySourceBitStep_spec
    (B : ℕ) (source answer : List Bool)
    (O : List ℕ)
    (hB : 1 < B)
    (hSourceB : source.length < B) :
    Spec B
      (fun ρ =>
        CopyPrefixInvariant source answer O ρ ∧
        ρ.vars "pack.i" < source.length)
      copyAnswerBitStep
      (fun ρ τ =>
        CopyPrefixInvariant source answer O τ ∧
        τ.vars "pack.i" = ρ.vars "pack.i" + 1)
      7 := by
  intro ρ ⟨⟨hle, hcount, hinp, hout⟩, hlt⟩
  let i := ρ.vars "pack.i"
  let W := bitWords source
  let T := bitWords answer
  have hi : i < W.length := by
    simpa [W, bitWords] using hlt
  have hiB : i < B := by omega
  have hiNextB : i + 1 < B := by omega
  have hwB : W[i] < B := by
    have hw : W[i] ∈ bitWords source :=
      List.getElem_mem hi
    obtain ⟨b, _, hb⟩ :=
      List.mem_map.mp hw
    rw [← hb]
    cases b <;> simp [bitWord] <;> omega
  have hin : ρ.inp =
      W[i] :: (W.drop (i + 1) ++ T) := by
    rw [hinp]
    simpa only [List.cons_append] using
      congrArg (fun xs => xs ++ T)
        (List.cons_getElem_drop_succ
          (l := W) (n := i) (h := hi)).symm
  let υ : Env := { ρ.setVar "pack.bit" W[i] with
    inp := W.drop (i + 1) ++ T }
  have hrRead : Run B (.read "pack.bit") ρ υ 1 := by
    simpa [υ] using Run.read hin
  have heval :
      (Expr.var "pack.bit").evalB B υ =
        some W[i] := by
    apply evalB_var
    simpa [υ, Env.setVar] using hwB
  let θ : Env := { υ with out := υ.out ++ [W[i]] }
  have hrWrite : Run B
      (.write (.var "pack.bit")) υ θ 2 := by
    simpa [θ, Expr.size] using
      Run.write heval
  have hiθ : θ.vars "pack.i" = i := by
    simp [θ, υ, Env.setVar, i]
  have hevalI :
      (Expr.var "pack.i").evalB B θ =
        some i :=
    evalB_var (by simpa [hiθ] using hiB)
  have hevalOne :
      (Expr.lit 1).evalB B θ = some 1 :=
    evalB_lit (by omega)
  have hevalNext :
      (Expr.add (.var "pack.i")
        (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Expr.add_def, Bop.apply_add] using
      (evalB_bin (op := .add) hevalI hevalOne
        (by simpa only [Bop.apply_add]
          using hiNextB))
  let τ := θ.setVar "pack.i" (i + 1)
  have hrInc : Run B
      (.assign "pack.i"
        (.add (.var "pack.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign hevalNext
  have hcountτ :
      τ.vars "pack.count" = source.length := by
    simp [τ, θ, υ, Env.setVar, hcount]
  have hinτ :
      τ.inp = W.drop (i + 1) ++ T := rfl
  have houtτ :
      τ.out = O ++ W.take (i + 1) := by
    change ρ.out ++ [W[i]] = O ++ W.take (i + 1)
    have houti : ρ.out = O ++ W.take i := by
      simpa only [i, W] using hout
    rw [houti, List.take_succ_eq_append_getElem hi,
      List.append_assoc]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [copyAnswerBitStep] using
      hrRead.seq (hrWrite.seq hrInc)
  · refine ⟨?_, hcountτ, ?_, ?_⟩
    · simp [τ, i]
      omega
    · simpa [τ, W, T] using hinτ
    · simpa [τ, W] using houtτ
  · simp [τ, i]

/-- One fixed loop copies the source prefix, leaves exactly the HZ
answer suffix, and does not inspect the source circuit's gate syntax. -/
theorem copySourcePrefix_spec
    (B : ℕ) (source answer : List Bool)
    (hB : 1 < B)
    (hSourceB : source.length < B) :
    Spec B
      (fun σ =>
        σ.vars "pack.count" = source.length ∧
        σ.inp =
          bitWords source ++ bitWords answer)
      copyAnswerPayload
      (fun σ τ =>
        τ.out = σ.out ++ bitWords source ∧
        τ.inp = bitWords answer ∧
        τ.vars "pack.count" = source.length)
      (11 * source.length + 6) := by
  intro σ ⟨hcount, hinp⟩
  let I := CopyPrefixInvariant source answer σ.out
  have hstep :=
    copySourceBitStep_spec B source answer
      σ.out hB hSourceB
  have hle : ∀ ρ, I ρ →
      ρ.vars "pack.i" ≤ source.length :=
    fun _ h => h.1
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "pack.count" = source.length :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "pack.i" "pack.count" I
    source.length 7 hSourceB hle hlimit hstep
  have hpre : I (σ.setVar "pack.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simpa [Env.setVar] using hcount
    · simpa [Env.setVar, bitWords]
        using hinp
    · simp [Env.setVar]
  obtain ⟨τ, hr, hIτ, hidxτ⟩ :=
    hloop σ hpre
  have hWordLength : (bitWords source).length = source.length := by
    simp only [bitWords, List.length_map]
  refine ⟨τ, ?_, ?_, ?_, hIτ.2.1⟩
  · simpa [copyAnswerPayload] using hr
  · simpa only [hidxτ, ← hWordLength, List.take_length] using
      hIτ.2.2.2
  · simpa only [hidxτ, ← hWordLength, List.drop_length,
      List.nil_append] using hIτ.2.2.1

end HZPublicFramePrefixCopyRAM
end FairDivision.FE.Hardness
