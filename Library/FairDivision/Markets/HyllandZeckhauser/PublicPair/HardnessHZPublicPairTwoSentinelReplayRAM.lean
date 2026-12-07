import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairTwoSentinelPhysicalProgram
import Mathlib.Tactic

/-!
# Costed replay of the counted graph segment

The two-sentinel scanner leaves the graph in an input-sized array. This
fixed loop writes exactly its counted prefix and preserves the unread
answer suffix.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairTwoSentinelReplayRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZPublicPairTwoSentinelPhysicalProgram

private def ReplayInvariant (bits : List Bool)
    (O I : List ℕ) (ρ : Env) : Prop :=
  ρ.vars "segment.graph.i" ≤ bits.length ∧
  ρ.vars "segment.graph.count" = bits.length ∧
  (ρ.arrs "segment.graph").take bits.length = bitWords bits ∧
  ρ.inp = I ∧
  ρ.out = O ++ (bitWords bits).take
    (ρ.vars "segment.graph.i")

private theorem replayGraphBit_spec
    (B : ℕ) (bits : List Bool) (O I : List ℕ)
    (hB : 1 < B) (hlen : bits.length < B) :
    Spec B
      (fun ρ => ReplayInvariant bits O I ρ ∧
        ρ.vars "segment.graph.i" < bits.length)
      replayGraphBit
      (fun ρ τ => ReplayInvariant bits O I τ ∧
        τ.vars "segment.graph.i" =
          ρ.vars "segment.graph.i" + 1)
      7 := by
  intro ρ ⟨⟨hle, hcount, harr, hin, hout⟩, hlt⟩
  let i := ρ.vars "segment.graph.i"
  let W := bitWords bits
  have hi : i < W.length := by
    simpa [i, W, bitWords] using hlt
  have hiB : i < B := by omega
  have hiNextB : i + 1 < B := by omega
  have hiArray : i < (ρ.arrs "segment.graph").length := by
    have ht := congrArg List.length harr
    simp only [List.length_take, bitWords,
      List.length_map] at ht
    omega
  have hget : (ρ.arrs "segment.graph")[i]? = some W[i] := by
    have ht : ((ρ.arrs "segment.graph").take bits.length)[i]? = W[i]? :=
      congrArg (fun xs : List ℕ => xs[i]?) harr
    rw [List.getElem?_take_of_lt (show i < bits.length from hlt)] at ht
    exact ht.trans (List.getElem?_eq_getElem hi)
  have hwB : W[i] < B := by
    have hw : W[i] ∈ bitWords bits := List.getElem_mem hi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hw
    rw [← hb]
    cases b <;> simp [bitWord] <;> omega
  have hidx : (Expr.var "segment.graph.i").evalB B ρ =
      some i := evalB_var (by simpa [i] using hiB)
  have hvalue :
      (Expr.get "segment.graph" (.var "segment.graph.i")).evalB B ρ =
        some W[i] := evalB_get hidx hget hwB
  let υ := { ρ with out := ρ.out ++ [W[i]] }
  have hw : Run B
      (.write (.get "segment.graph" (.var "segment.graph.i")))
      ρ υ 3 := by
    simpa [υ, Expr.size] using Run.write hvalue
  have hiυ : υ.vars "segment.graph.i" = i := rfl
  have hnext :
      (Expr.add (.var "segment.graph.i") (.lit 1)).evalB B υ =
        some (i + 1) := by
    simpa only [Bop.apply_add, hiυ] using
      (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := υ) (x := "segment.graph.i")
          (by simpa only [hiυ] using hiB))
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hiNextB))
  let τ := υ.setVar "segment.graph.i" (i + 1)
  have ha : Run B
      (.assign "segment.graph.i"
        (.add (.var "segment.graph.i") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hnext
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [replayGraphBit] using hw.seq ha
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [τ, i]
      omega
    · simpa [τ, υ, Env.setVar] using hcount
    · simpa [τ, υ, Env.setVar] using harr
    · simpa [τ, υ, Env.setVar] using hin
    · change ρ.out ++ [W[i]] = O ++ W.take (i + 1)
      rw [List.take_succ_eq_append_getElem hi, hout]
      simp only [List.append_assoc] <;> rfl
  · simp [τ, i, Env.setVar]

/-- The graph replay has a linear exact IMP+ cost. -/
theorem replayGraph_spec
    (B : ℕ) (bits : List Bool) (I : List ℕ)
    (hB : 1 < B) (hlen : bits.length < B) :
    Spec B
      (fun σ =>
        σ.vars "segment.graph.count" = bits.length ∧
        (σ.arrs "segment.graph").take bits.length =
          bitWords bits ∧ σ.inp = I)
      replayGraph
      (fun σ τ =>
        τ.out = σ.out ++ bitWords bits ∧
        τ.inp = I ∧
        τ.vars "segment.graph.count" = bits.length)
      (11 * bits.length + 6) := by
  intro σ ⟨hcount, harr, hin⟩
  let Inv := ReplayInvariant bits σ.out I
  have hstep := replayGraphBit_spec B bits σ.out I hB hlen
  have hle : ∀ ρ, Inv ρ →
      ρ.vars "segment.graph.i" ≤ bits.length :=
    fun _ h => h.1
  have hlimit : ∀ ρ, Inv ρ →
      ρ.vars "segment.graph.count" = bits.length :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "segment.graph.i" "segment.graph.count" Inv
    bits.length 7 hlen hle hlimit hstep
  have hpre : Inv (σ.setVar "segment.graph.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simpa [Env.setVar] using hcount
    · simpa [Env.setVar] using harr
    · simpa [Env.setVar] using hin
    · simp [Env.setVar]
  obtain ⟨τ, hr, hInvτ, hidxτ⟩ := hloop σ hpre
  refine ⟨τ, ?_, ?_, hInvτ.2.2.2.1, hInvτ.2.1⟩
  · simpa [replayGraph] using hr
  · have h := hInvτ.2.2.2.2
    have htake : (bitWords bits).take bits.length = bitWords bits := by
      exact List.take_of_length_le (by simp [bitWords])
    simpa only [hidxτ, htake] using h

end HZPublicPairTwoSentinelReplayRAM
end FairDivision.FE.Hardness
