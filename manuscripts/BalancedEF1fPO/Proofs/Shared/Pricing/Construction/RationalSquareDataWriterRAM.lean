import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonPriceInputRAM
import Lax109476Proofs.RamWriteVector
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Shared writer for a square market with two rational metadata vectors

The four array names are fixed program parameters. All dimensions
come from registers. The same exact serializer can therefore retain
source context across common-dual reading and the two recovery calls,
without reimplementing any rational output operation.
-/

set_option autoImplicit false

namespace FairDivision.FE.RationalSquareDataWriterRAM

open FairDivision.FE.Hardness
open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays Lax109476Proofs.RamWriteVector
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- All four bank names are fixed, never supplied by unbounded control state. -/
def program (values allocation first second : String) : Com :=
  .seq (.write (.var "fe.a"))
    (.seq (.assign "output.count" (.var "fe.a2"))
      (.seq (Lax109476Proofs.RamWriteVector.writePrefix values)
        (.seq (Lax109476Proofs.RamWriteVector.writePrefix allocation)
          (.seq (.assign "output.count" (.var "fe.a"))
            (.seq (Lax109476Proofs.RamWriteVector.writePrefix first)
              (Lax109476Proofs.RamWriteVector.writePrefix second))))))

def cost (n : ℕ) : ℕ :=
  2 + 2 + (35 * (n * n) + 6) + (35 * (n * n) + 6) +
    2 + (35 * n + 6) + (35 * n + 6)

private theorem prefix_arrays {B K : ℕ} {σ τ : Env} {name : String}
    (h : Run B (writePrefix name) σ τ K) : τ.arrs = σ.arrs := by
  funext port
  exact h.frame_arr port (by change port ∉ ([] : List String); simp)

private theorem prefix_scalar {B K : ℕ} {σ τ : Env} {name : String}
    (h : Run B (writePrefix name) σ τ K) (x : String)
    (hx : x ∉ (writePrefix "").wvars) : τ.vars x = σ.vars x :=
  h.frame_var x (by change x ∉ (writePrefix "").wvars; exact hx)

/-- The same fixed serializer applies to any square market and two
metadata vectors, including a zero-dimensional input. -/
theorem raw_program_spec (a : RationalMarketInputRAM.Input)
    (f g : Fin a.agents → ℚ) (values allocation first second : String) (B H : ℕ)
    (hB : 1 < B) (hHB : H < B)
    (hDim : a.agents * a.agents + a.agents + 1 < B)
    (hv : ∀ i j, Height (a.values i j) H)
    (hx : ∀ i j, Height (a.allocation i j) H)
    (hFirst : ∀ i, Height (f i) H) (hSecond : ∀ i, Height (g i) H) :
    Spec B
      (fun σ => Represents values (RationalMatrixRows.flat a.values) σ ∧
        Represents allocation (RationalMatrixRows.flat a.allocation) σ ∧
        Represents first (List.ofFn f) σ ∧ Represents second (List.ofFn g) σ ∧
        σ.vars "fe.a" = a.agents ∧ σ.vars "fe.a2" = a.agents * a.agents)
      (program values allocation first second)
      (fun σ τ => τ.out = σ.out ++
        (RationalMarketInputRAM.words a ++ encodeVector f ++ encodeVector g)) (cost a.agents) := by
  let n := a.agents
  have hn : n < B := by dsimp [n]; omega
  have hn2 : n * n < B := by dsimp [n]; omega
  have hV := writePrefix_spec B H (n * n) values
    (RationalMatrixRows.flat a.values) hB hHB hn2
    (by simp [n, RationalMatrixRows.flat_length])
    (by intro q hq; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq; exact hv _ _)
  have hX := writePrefix_spec B H (n * n) allocation
    (RationalMatrixRows.flat a.allocation) hB hHB hn2
    (by simp [n, RationalMatrixRows.flat_length])
    (by intro q hq; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq; exact hx _ _)
  have hF := writePrefix_spec B H n first (List.ofFn f) hB hHB hn (by simp [n])
    (by intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact hFirst i)
  have hG := writePrefix_spec B H n second (List.ofFn g) hB hHB hn (by simp [n])
    (by intro q hq; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq; exact hSecond i)
  intro σ ⟨hvσ, hxσ, hfσ, hgσ, hnσ, hn2σ⟩
  let header := { σ with out := σ.out ++ [n] }
  have hevalN : (Expr.var "fe.a").evalB B σ = some n :=
    evalB_var_iff.mpr ⟨hnσ.symm, hnσ ▸ hn⟩
  have hWriteHeader : Run B (.write (.var "fe.a")) σ header 2 := Run.write hevalN
  let matrixReady := header.setVar "output.count" (n * n)
  have hEvalSquare : (Expr.var "fe.a2").evalB B header = some (n * n) :=
    evalB_var_iff.mpr ⟨hn2σ.symm, hn2σ ▸ hn2⟩
  have hCountMatrix : Run B (.assign "output.count" (.var "fe.a2")) header matrixReady 2 :=
    Run.assign hEvalSquare
  obtain ⟨υ, hWriteV, hOutV⟩ := hV matrixReady ⟨hvσ, by simp [matrixReady]⟩
  have hArrayReady : matrixReady.arrs = σ.arrs := rfl
  have hArrayV := prefix_arrays hWriteV
  have hCountV : υ.vars "output.count" = n * n :=
    (prefix_scalar hWriteV "output.count" (by decide)).trans (by simp [matrixReady])
  obtain ⟨θ, hWriteX, hOutX⟩ := hX υ
    ⟨by simpa only [Represents, hArrayV, hArrayReady] using hxσ, hCountV⟩
  have hArrayX := prefix_arrays hWriteX
  have hnθ : θ.vars "fe.a" = n := (prefix_scalar hWriteX "fe.a" (by decide)).trans
    ((prefix_scalar hWriteV "fe.a" (by decide)).trans (by simpa [matrixReady, header] using hnσ))
  let vectorReady := θ.setVar "output.count" n
  have hEvalN : (Expr.var "fe.a").evalB B θ = some n :=
    evalB_var_iff.mpr ⟨hnθ.symm, hnθ ▸ hn⟩
  have hCountVector : Run B (.assign "output.count" (.var "fe.a")) θ vectorReady 2 :=
    Run.assign hEvalN
  obtain ⟨ξ, hWriteF, hOutF⟩ := hF vectorReady
    ⟨by simpa only [Represents, vectorReady, arrs_setVar, hArrayX, hArrayV, hArrayReady] using hfσ,
      by simp [vectorReady]⟩
  have hArrayF := prefix_arrays hWriteF
  have hCountF : ξ.vars "output.count" = n :=
    (prefix_scalar hWriteF "output.count" (by decide)).trans (by simp [vectorReady])
  obtain ⟨τ, hWriteG, hOutG⟩ := hG ξ
    ⟨by simpa only [Represents, vectorReady, arrs_setVar, hArrayF, hArrayX, hArrayV, hArrayReady] using hgσ,
      hCountF⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa only [program, cost, n, Nat.add_assoc] using
      hWriteHeader.seq (hCountMatrix.seq (hWriteV.seq (hWriteX.seq
        (hCountVector.seq (hWriteF.seq hWriteG)))))
  · change τ.out = σ.out ++ (RationalMarketInputRAM.words a ++ encodeVector f ++ encodeVector g)
    rw [hOutG, hOutF, show vectorReady.out = θ.out by rfl, hOutX, hOutV,
      show matrixReady.out = σ.out ++ [n] by rfl]
    have hTakeMatrix (v : Fin a.agents → Fin a.agents → ℚ) :
        (RationalMatrixRows.flat v).take (n * n) = RationalMatrixRows.flat v :=
      List.take_of_length_le (by simp [n, RationalMatrixRows.flat_length])
    have hTakeVector (v : Fin a.agents → ℚ) : (List.ofFn v).take n = List.ofFn v :=
      List.take_of_length_le (by simp [n])
    simp only [hTakeMatrix, hTakeVector, RationalMatrixRows.flat_encodeRows, encodeVector,
      RationalMarketInputRAM.words, n, List.nil_append, List.cons_append, List.append_assoc]

/-- The selected physical banks yield precisely the registered
market/two-vector input format, with all writes counted. -/
theorem program_spec (a : CommonPriceInputRAM.Input)
    (values allocation first second : String) (B H : ℕ)
    (hB : 1 < B) (hHB : H < B)
    (hDim : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < B)
    (hv : ∀ i g, Height (a.market.1.values i g) H)
    (hx : ∀ i g, Height (a.market.1.allocation i g) H)
    (hFirst : ∀ i, Height (a.alpha i) H) (hSecond : ∀ i, Height (a.xi i) H) :
    Spec B
      (fun σ => Represents values (RationalMatrixRows.flat a.market.1.values) σ ∧
        Represents allocation (RationalMatrixRows.flat a.market.1.allocation) σ ∧
        Represents first (List.ofFn a.alpha) σ ∧ Represents second (List.ofFn a.xi) σ ∧
        σ.vars "fe.a" = a.market.1.agents ∧
        σ.vars "fe.a2" = a.market.1.agents * a.market.1.agents)
      (program values allocation first second)
      (fun σ τ => τ.out = σ.out ++ CommonPriceInputRAM.words a) (cost a.market.1.agents) := by
  exact raw_program_spec a.market.1 a.alpha a.xi values allocation first second
    B H hB hHB hDim hv hx hFirst hSecond

end FairDivision.FE.RationalSquareDataWriterRAM
