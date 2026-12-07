import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalReplicationScales
import ArithmeticPrograms.Machines.NaturalWordFrameTM2
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Straight-line fixed-gap parameter program

For each fixed rational gap, five constants are embedded in one IMP+
program. From the parsed source size, it computes the manuscript's
quadratic copy count, expanded agent count, and quadratic physical
replication factor. The constants are fixed before the source input.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedFixedScaleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Fixed-gap constants are literal syntax, not input-dependent code. -/
def setupFixedScales (d T C E D : ℕ) : Com :=
  .seq (.assign "copy.d" (.lit d))
    (.seq (.assign "copy.T" (.lit T))
      (.seq (.assign "scale.nplus"
          (.add (.var "copy.n") (.lit 1)))
        (.seq (.assign "scale.nsq"
            (.mul (.var "scale.nplus")
              (.var "scale.nplus")))
          (.seq (.assign "scale.interpLen"
              (.sub (.mul (.lit 2) (.var "copy.T"))
                (.lit 1)))
            (.seq (.assign "scale.interpCount"
                (.mul (.var "copy.n")
                  (.var "scale.interpLen")))
              (.seq (.assign "scale.copyQuad"
                  (.mul (.lit C) (.var "scale.nsq")))
                (.seq (.assign "scale.copyInner"
                    (.add
                      (.add (.var "scale.copyQuad")
                        (.mul (.lit 2) (.var "copy.T")))
                      (.add (.var "scale.interpCount")
                        (.lit 2))))
                  (.seq (.assign "copy.k"
                      (.mul (.var "copy.d")
                        (.var "scale.copyInner")))
                    (.seq (.assign "scale.twoCopies"
                        (.mul
                          (.mul (.lit 2) (.var "copy.k"))
                          (.var "copy.n")))
                      (.seq (.assign "scale.A"
                          (.add (.var "scale.twoCopies")
                            (.var "scale.interpCount")))
                        (.seq (.assign "scale.A2"
                            (.mul (.var "scale.A")
                              (.var "scale.A")))
                          (.seq (.assign "scale.repCore"
                              (.mul (.lit D)
                                (.var "scale.A2")))
                            (.assign "copy.Q"
                              (.add
                                (.add (.lit 1) (.lit E))
                                (.var "scale.repCore")))))))))))))))

/-- The concrete fixed-gap program writes the exact polynomial scales.
The extended word guard is stated in terms of the final size and the
small intermediate products so it can be discharged from a single
large polynomial bound. -/
theorem setupFixedScales_exact
    (B n d T C E D : ℕ)
    (hd : 0 < d) (hT : 0 < T)
    (hnB : n < B) (hdB : d < B)
    (hTB : T < B) (hCB : C < B)
    (hEB : E < B) (hDB : D < B)
    (honeB : 1 < B) (htwoB : 2 < B)
    (hnplusB : n + 1 < B)
    (hnsqB : (n + 1) * (n + 1) < B)
    (htwiceTB : 2 * T < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hinterpCountB : interpolationCount n T < B)
    (hcopyQuadB : C * (n + 1) ^ 2 < B)
    (hcopyInnerB : C * (n + 1) ^ 2 +
      2 * T + interpolationCount n T + 2 < B)
    (hkB : expandedPolynomialCopyCount d T C n < B)
    (hdoubleKB : 2 * expandedPolynomialCopyCount d T C n < B)
    (htwoCopiesB : 2 *
      expandedPolynomialCopyCount d T C n * n < B)
    (hAB : expandedAgentCount n
      (expandedPolynomialCopyCount d T C n) T < B)
    (hA2B : (expandedAgentCount n
      (expandedPolynomialCopyCount d T C n) T) ^ 2 < B)
    (hrepCoreB : D * (expandedAgentCount n
      (expandedPolynomialCopyCount d T C n) T) ^ 2 < B)
    (hEplusB : 1 + E < B)
    (hQB : replicationCount
      (expandedAgentCount n
        (expandedPolynomialCopyCount d T C n) T)
      E D < B) :
    let k := expandedPolynomialCopyCount d T C n
    let A := expandedAgentCount n k T
    let Q := replicationCount A E D
    Spec B
      (fun σ => σ.vars "copy.n" = n)
      (setupFixedScales d T C E D)
      (fun σ τ =>
        τ.vars "copy.d" = d ∧
        τ.vars "copy.T" = T ∧
        τ.vars "copy.k" = k ∧
        τ.vars "copy.Q" = Q ∧
        τ.vars "scale.A" = A ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
        τ.out = σ.out)
      64 := by
  dsimp
  intro σ hn
  simp only [expandedPolynomialCopyCount, expandedAgentCount,
    interpolationCount, replicationCount, pow_two,
    Nat.add_assoc, Nat.mul_assoc] at hinterpCountB hcopyQuadB hcopyInnerB hkB hdoubleKB htwoCopiesB hAB hA2B hrepCoreB hQB
  run_vcg
  all_goals
    simp [expandedPolynomialCopyCount, expandedAgentCount,
      interpolationCount, replicationCount, pow_two,
      Nat.add_assoc, Nat.mul_assoc, hn]
  all_goals omega

end ExpandedFixedScaleRAM
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.FixedCopiedRecoveryFrames

open FairDivision.Optimization.NaturalWordFrame

abbrev nExpr : Expr := .cell 0
abbrev square (e : Expr) : Expr := .mul e e

def kExpr (ζ : ℚ) : Expr :=
  .mul (.literal (expandedRationalDimension ζ))
    (.add (.add (.add
      (.mul (.literal (expandedRationalCopyCoefficient ζ))
        (square (.add nExpr (.literal 1))))
      (.literal (2 * expandedRationalInterpolation ζ)))
      (.mul nExpr (.literal (2 * expandedRationalInterpolation ζ - 1)))) (.literal 2))

def agentsExpr (ζ : ℚ) : Expr :=
  .add (.mul (.mul (.literal 2) (kExpr ζ)) nExpr)
    (.mul nExpr (.literal (2 * expandedRationalInterpolation ζ - 1)))

def copiesExpr (ζ : ℚ) : Expr :=
  .add (.add (.literal 1) (.literal (expandedRationalReplicationE ζ)))
    (.mul (.mul (.literal (expandedRationalReplicationD ζ)) (agentsExpr ζ)) (agentsExpr ζ))

def sourceLengthExpr : Expr := .add (.literal 1) (.mul (.literal 3) (square nExpr))
def ownersLengthExpr (ζ : ℚ) : Expr := .mul (agentsExpr ζ) (copiesExpr ζ)
def originalLengthExpr (ζ : ℚ) : Expr := .add sourceLengthExpr (ownersLengthExpr ζ)
def matrixLengthExpr (ζ : ℚ) : Expr := .mul (.literal 3) (square (agentsExpr ζ))

/-- Fixed arithmetic syntax evaluates to the literal manuscript counts. -/
theorem counts_eval (ζ : ℚ) (n : ℕ) (xs : List ℕ) (hHead : xs.getD 0 0 = n) :
    (kExpr ζ).eval xs = ComputedFixedRecovery.copies ζ n ∧
    (agentsExpr ζ).eval xs = expandedFixedAgentCount ζ n ∧
    (copiesExpr ζ).eval xs = expandedFixedReplicationCount ζ n ∧
    sourceLengthExpr.eval xs = 1 + 3 * (n * n) ∧
    (originalLengthExpr ζ).eval xs =
      1 + 3 * (n * n) + expandedFixedAgentCount ζ n * expandedFixedReplicationCount ζ n ∧
    (matrixLengthExpr ζ).eval xs =
      3 * (expandedFixedAgentCount ζ n * expandedFixedAgentCount ζ n) := by
  simp only [kExpr, agentsExpr, copiesExpr, sourceLengthExpr, originalLengthExpr,
    ownersLengthExpr, matrixLengthExpr, square, nExpr, Expr.eval, hHead,
    ComputedFixedRecovery.copies, expandedFixedAgentCount, expandedFixedReplicationCount,
    expandedPolynomialCopyCount, expandedAgentCount, interpolationCount,
    replicationCount, pow_two] <;> simp

/-- Fixed words, including the three canonical fields of rho, have no
slice-validity condition and are emitted unchanged. -/
def literals (xs : List ℕ) : Plan := xs.map (fun u => .emitWord (.literal u))

@[simp] theorem literals_valid (xs ys : List ℕ) : Valid xs (literals ys) := by
  simp [Valid, literals, Piece.Valid]

@[simp] theorem literals_output (xs ys : List ℕ) : output (literals ys) xs = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      change y :: output (literals ys) xs = y :: ys
      exact congrArg (List.cons y) ih

def sourcePlan : Plan := [.emitSlice (.literal 0) sourceLengthExpr]


end FairDivision.FE.Hardness.FixedCopiedRecoveryFrames
