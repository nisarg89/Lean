import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Fixed answer-frame copier for circuit-gadget output packing

The circuit gadget producer emits its public graph bits while leaving a
trailing HZ answer frame on the input tape. This fixed loop copies that
frame to the output, producing exactly graph bits followed by the answer
length word and answer bits. No graph or answer literal occurs in the
command text. The canonical theorem below is the tape-packing bridge;
malformed source words remain the responsibility of the safe producer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAnswerFrameCopyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

/-- Read, write, and advance one Boolean answer word. -/
def copyAnswerBitStep : Com :=
  .seq (.read "pack.bit")
    (.seq (.write (.var "pack.bit"))
      (.assign "pack.i"
        (.add (.var "pack.i") (.lit 1))))

/-- The arbitrary output prefix includes the graph word and its answer
length field. The unread suffix is exactly the complementary bit suffix. -/
def CopyAnswerInvariant
    (bits : List Bool) (O : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "pack.i" ≤ bits.length ∧
  ρ.vars "pack.count" = bits.length ∧
  ρ.inp = (bitWords bits).drop (ρ.vars "pack.i") ∧
  ρ.out = O ++ (bitWords bits).take (ρ.vars "pack.i")

theorem copyAnswerBitStep_spec
    (B : ℕ) (bits : List Bool) (O : List ℕ)
    (hB : 1 < B) (hLengthB : bits.length < B) :
    Spec B
      (fun ρ => CopyAnswerInvariant bits O ρ ∧
        ρ.vars "pack.i" < bits.length)
      copyAnswerBitStep
      (fun ρ τ => CopyAnswerInvariant bits O τ ∧
        τ.vars "pack.i" = ρ.vars "pack.i" + 1)
      7 := by
  intro ρ ⟨⟨hle, hcount, hinp, hout⟩, hlt⟩
  let i := ρ.vars "pack.i"
  let W := bitWords bits
  have hi : i < W.length := by
    simpa [W, bitWords] using hlt
  have hiB : i < B := by omega
  have hiNextB : i + 1 < B := by omega
  have hwB : W[i] < B := by
    have hw : W[i] ∈ bitWords bits := List.getElem_mem hi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hw
    rw [← hb]
    cases b <;> simp [bitWord] <;> omega
  have hin : ρ.inp = W[i] :: W.drop (i + 1) := by
    rw [hinp]
    exact (List.cons_getElem_drop_succ (l := W)
      (n := i) (h := hi)).symm
  let υ : Env := { ρ.setVar "pack.bit" W[i] with
    inp := W.drop (i + 1) }
  have hrRead : Run B (.read "pack.bit") ρ υ 1 := by
    simpa [υ] using Run.read hin
  have heval : (Expr.var "pack.bit").evalB B υ =
      some W[i] := by
    apply evalB_var
    simpa [υ, Env.setVar] using hwB
  let θ : Env := { υ with out := υ.out ++ [W[i]] }
  have hrWrite : Run B (.write (.var "pack.bit")) υ θ 2 := by
    simpa [θ, Expr.size] using Run.write heval
  have hiθ : θ.vars "pack.i" = i := by
    simp [θ, υ, Env.setVar, i]
  have hevalI : (Expr.var "pack.i").evalB B θ =
      some i := by
    exact evalB_var (by simpa [hiθ] using hiB)
  have hevalOne : (Expr.lit 1).evalB B θ = some 1 :=
    evalB_lit (by omega)
  have hevalNext :
      (Expr.add (.var "pack.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Expr.add_def, Bop.apply_add] using
      (evalB_bin (op := .add) hevalI hevalOne
        (by simpa only [Bop.apply_add] using hiNextB))
  let τ := θ.setVar "pack.i" (i + 1)
  have hrInc : Run B
      (.assign "pack.i"
        (.add (.var "pack.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hevalNext
  have hcountτ : τ.vars "pack.count" = bits.length := by
    simp [τ, θ, υ, Env.setVar, hcount]
  have hinτ : τ.inp = W.drop (i + 1) := rfl
  have houtτ : τ.out =
      O ++ W.take (i + 1) := by
    have houti : ρ.out = O ++ W.take i := hout
    change ρ.out ++ [W[i]] = O ++ W.take (i + 1)
    rw [houti, List.take_succ_eq_append_getElem hi, List.append_assoc]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [copyAnswerBitStep] using
      hrRead.seq (hrWrite.seq hrInc)
  · refine ⟨?_, hcountτ, ?_, ?_⟩
    · simp [τ, i]
      omega
    · simpa [τ, W] using hinτ
    · simpa [τ, W] using houtτ
  · simp [τ, i]

/-- Fixed counted copier for the Boolean payload after the answer-frame
length has been read into `pack.count`. -/
def copyAnswerPayload : Com :=
  .seq (.assign "pack.i" (.lit 0))
    (.while (.lt (.var "pack.i")
        (.var "pack.count"))
      copyAnswerBitStep)

theorem copyAnswerPayload_spec
    (B : ℕ) (bits : List Bool)
    (hB : 1 < B) (hLengthB : bits.length < B) :
    Spec B
      (fun σ =>
        σ.vars "pack.count" = bits.length ∧
        σ.inp = bitWords bits)
      copyAnswerPayload
      (fun σ τ =>
        τ.out = σ.out ++ bitWords bits ∧
        τ.inp = [] ∧
        τ.vars "pack.count" = bits.length)
      (11 * bits.length + 6) := by
  intro σ ⟨hcount, hinp⟩
  let I := CopyAnswerInvariant bits σ.out
  have hstep :=
    copyAnswerBitStep_spec B bits σ.out hB hLengthB
  have hle : ∀ ρ, I ρ →
      ρ.vars "pack.i" ≤ bits.length :=
    fun _ h => h.1
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "pack.count" = bits.length :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "pack.i" "pack.count" I
    bits.length 7 hLengthB hle hlimit hstep
  have hpre : I (σ.setVar "pack.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simpa [Env.setVar] using hcount
    · simpa [Env.setVar, bitWords] using hinp
    · simp [Env.setVar]
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  have hwordsLength : bits.length = (bitWords bits).length := by
    simp [bitWords]
  refine ⟨τ, ?_, ?_, ?_, hIτ.2.1⟩
  · simpa [copyAnswerPayload] using hr
  · simpa only [hidxτ, hwordsLength, List.take_length] using hIτ.2.2.2
  · simpa only [hidxτ, hwordsLength, List.drop_length] using hIτ.2.2.1

/-- The complete fixed answer-frame copier reads its length word,
re-emits it, then copies exactly that many Boolean words. -/
def copyFramedHZAnswer : Com :=
  .seq (.read "pack.count")
    (.seq (.write (.var "pack.count"))
      copyAnswerPayload)

theorem copyFramedHZAnswer_spec
    (B : ℕ) (bits : List Bool)
    (hB : 1 < B) (hLengthB : bits.length < B) :
    Spec B
      (fun σ =>
        σ.inp = bits.length :: bitWords bits)
      copyFramedHZAnswer
      (fun σ τ =>
        τ.out = σ.out ++
          (bits.length :: bitWords bits) ∧
        τ.inp = [])
      (11 * bits.length + 9) := by
  intro σ hin
  let υ : Env := { σ.setVar "pack.count" bits.length with
    inp := bitWords bits }
  have hrRead : Run B (.read "pack.count") σ υ 1 := by
    simpa [υ] using Run.read hin
  have heval : (Expr.var "pack.count").evalB B υ =
      some bits.length := by
    apply evalB_var
    simpa [υ, Env.setVar] using hLengthB
  let θ : Env := { υ with out := υ.out ++ [bits.length] }
  have hrWrite : Run B (.write (.var "pack.count")) υ θ 2 := by
    simpa [θ, Expr.size] using Run.write heval
  have hcountθ : θ.vars "pack.count" = bits.length := by
    simp [θ, υ, Env.setVar]
  obtain ⟨τ, hrCopy, houtτ, hinτ, _⟩ :=
    (copyAnswerPayload_spec B bits hB hLengthB)
      θ ⟨hcountθ, rfl⟩
  refine ⟨τ, ?_, ?_, hinτ⟩
  · have hcost : 1 + (2 + (11 * bits.length + 6)) =
        11 * bits.length + 9 := by omega
    simpa only [copyFramedHZAnswer, hcost] using
      hrRead.seq (hrWrite.seq hrCopy)
  · rw [houtτ]
    simp [θ, υ, List.append_assoc]

end HZAnswerFrameCopyRAM
end FairDivision.FE.Hardness
