import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNaturalHeaderCoreRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderRAM
import Mathlib.Tactic

/-!
# Costed public bit header for a threshold graph

The source input uses a unary-framed Mathlib natural number, followed
by its row-major edge bits. This module connects that exact public
encoding to the numeric registers used by the graph-to-market writer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphBitHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphUnaryHeaderRAM GraphBinaryHeaderRAM
open LiteralBitEmitterRAM

def readBitGraphHeader : Com :=
  .seq readUnaryHeader
    (.seq readBinaryHeader
      (.seq (.assign "graph.n"
        (.var "graph.header.decoded"))
        (.assign "graph.count"
          (.mul (.var "graph.n") (.var "graph.n")))))

theorem readBitGraphHeader_spec
    (n B : ℕ) (tail : List ℕ)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hgraphB : n * n + n + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++ tail)
      readBitGraphHeader
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.vars "graph.count" = n * n ∧
        τ.inp = tail ∧ τ.out = σ.out)
      ((9 * (Nat.size n + 1) + 8) +
        (25 * Nat.size n + 22) + 2 + 4) := by
  intro σ hin
  have hsizeB : Nat.size n + 1 < B := by
    have hself : Nat.size n + 1 ≤
        2 ^ (Nat.size n + 1) := by
      have hself' : Nat.size n + 1 <
          2 ^ (Nat.size n + 1) := Nat.lt_two_pow_self
      omega
    omega
  have hunaryPre : σ.inp =
      List.replicate (Nat.size n) 1 ++
        0 :: (bitWords (Computability.encodeNat n) ++ tail) := by
    rw [hin]
    exact bitWords_lengthPrefixedNatBits n tail
  obtain ⟨υ, hrUnary, hlenυ, _, hinυ,
    houtυ⟩ :=
    readUnaryHeader_spec B (Nat.size n)
      (bitWords (Computability.encodeNat n) ++ tail)
      (by omega) hsizeB σ hunaryPre
  obtain ⟨θ, hrBinary, hdecodedθ, _,
    hinθ, houtθ⟩ :=
    readBinaryHeader_spec B n tail hbinaryB υ
      ⟨hlenυ, hinυ⟩
  have hevalN :
      (Expr.var "graph.header.decoded").evalB B θ =
        some n := by
    simpa only [hdecodedθ] using
      (evalB_var (B := B) (σ := θ) (x := "graph.header.decoded")
        (by simpa only [hdecodedθ] using (show n < B by omega)))
  let ρ := θ.setVar "graph.n" n
  have hrN : Run B
      (.assign "graph.n" (.var "graph.header.decoded"))
      θ ρ 2 := by
    simpa [ρ, Expr.size] using
      (Run.assign hevalN)
  have hnρ : ρ.vars "graph.n" = n := by
    simp [ρ, Env.setVar]
  have eGraphN : (Expr.var "graph.n").evalB B ρ = some n := by
    simpa only [hnρ] using
      (evalB_var (B := B) (σ := ρ) (x := "graph.n")
        (by simpa only [hnρ] using (show n < B by omega)))
  have hevalSquare :
      (Expr.mul (.var "graph.n")
        (.var "graph.n")).evalB B ρ =
          some (n * n) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) eGraphN eGraphN
        (by simpa only [Bop.apply_mul] using (show n * n < B by omega)))
  let τ := ρ.setVar "graph.count" (n * n)
  have hrSquare : Run B
      (.assign "graph.count"
        (.mul (.var "graph.n") (.var "graph.n")))
      ρ τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign hevalSquare)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [readBitGraphHeader, Nat.add_assoc]
      using hrUnary.seq
        (hrBinary.seq (hrN.seq hrSquare))
  · simp [τ, ρ, Env.setVar]
  · simp [τ, Env.setVar]
  · rw [hrSquare.frame_inp (by decide),
      hrN.frame_inp (by decide)]
    exact hinθ
  · rw [hrSquare.out_eq (by decide),
      hrN.out_eq (by decide)]
    exact houtθ.trans houtυ

end GraphBitHeaderRAM
end FairDivision.FE.Hardness
