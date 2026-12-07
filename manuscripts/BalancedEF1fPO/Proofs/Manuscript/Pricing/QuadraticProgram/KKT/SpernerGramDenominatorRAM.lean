import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.ComputationalKKMGramMesh
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Words.SpernerNaturalTwoPowerRAM
import Lax109476Proofs.RamNaturalPower
import Lax109476Proofs.RamFrame
import Lax109476Proofs.RamBitLength
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Actual arithmetic for the two uniform Gram gap denominators

The same fixed command computes `r! * (r*C^2+1)^r` for either the Pareto-gap
LP or the common-label coincidence LP. Factorial and natural-power loops
are reused from the existing upstream Lax certificate; no new simulation or
arithmetic-loop theorem is assumed. The mesh command then computes the
manuscript's power-of-two denominator from that integer gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE.SpernerGramDenominatorRAM

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamNaturalPower Lax109476Proofs.RamFrame
open Lax109476Proofs.RamBitLength
open Lax109476Proofs.RationalSizeBounds
open SpernerQPCallerControlRAM

/-- Numerical resource bound for the literal integer operations. Its binary
size is polynomial; it is a proof parameter and is not a program literal. -/
def gramBase (r C : ℕ) : ℕ :=
  let A := r * C ^ 2 + 1
  r + C + A + r.factorial + A ^ r + gramGapDenominator r C + 32

/-- One finite source computes the exact uniform denominator. -/
def makeGram : Com :=
  .seq (.assign "factorial.n" (.var "gap.rows"))
    (.seq factorial
      (.seq (.assign "gap.factorial" (.var "factorial.value"))
        (.seq (.assign "power.base"
          (.add (.mul (.mul (.var "gap.rows") (.var "gap.coeff"))
            (.var "gap.coeff")) (.lit 1)))
          (.seq (.assign "power.exponent" (.var "gap.rows"))
            (.seq power (.assign "gap.D"
              (.mul (.var "gap.factorial") (.var "power.value"))))))))

theorem makeGram_spec (r C B : ℕ) (hB : gramBase r C < B) :
    Spec B
      (fun σ => σ.vars "gap.rows" = r ∧ σ.vars "gap.coeff" = C)
      makeGram
      (fun σ τ => τ.vars "gap.D" = gramGapDenominator r C ∧
        τ.vars "gap.rows" = r ∧ τ.vars "gap.coeff" = C ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (24 * r + 34) := by
  let A := r * C ^ 2 + 1
  have hbase : r + C + A + r.factorial + A ^ r + gramGapDenominator r C + 32 < B := hB
  have hrB : r < B := by omega
  have hCB : C < B := by omega
  have hAB : A < B := by omega
  have hfacB : r.factorial < B := by omega
  have hpowB : A ^ r < B := by omega
  have hgapB : gramGapDenominator r C < B := by omega
  have h1 : 1 < B := by omega
  have hrc2 : r * C * C < B := by dsimp [A] at hAB; nlinarith
  have hrc : r * C < B := by
    by_cases hC : C = 0
    · simp [hC]; omega
    · exact (Nat.le_mul_of_pos_right (r * C) (by omega : 0 < C)).trans_lt hrc2
  have hf := spec_with_fields ["gap.rows", "gap.coeff"]
    (factorial_spec B r hrB hfacB)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide) (by rfl)
  have hp := spec_with_fields ["gap.rows", "gap.coeff", "gap.factorial"]
    (power_spec B A r (by dsimp [A]; omega) hAB hrB hpowB)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide) (by rfl)
  intro σ ⟨hrσ, hCσ⟩
  have hrun : ∃ τ, Run B makeGram σ τ (24 * r + 34) ∧
      τ.vars "gap.D" = gramGapDenominator r C ∧
      τ.vars "gap.rows" = r ∧ τ.vars "gap.coeff" = C := by
    unfold makeGram
    run_vcg [hf, hp]
    all_goals simp_all [FieldsAgree, A, gramGapDenominator, pow_two,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    all_goals omega
  obtain ⟨τ, hr, hD, hrows, hcoeff⟩ := hrun
  exact ⟨τ, hr, hD, hrows, hcoeff, hr.frame_arrs_eqOn (by decide),
    hr.frame_inp (by decide), hr.out_eq (by decide)⟩

/-- Binary resource width using the exact previously proved Gram budget. -/
theorem gramBase_size (r C : ℕ) :
    (gramBase r C).size ≤
      24 + 4 * r * (r + 2 + r.size + 2 * C.size) +
        4 * r.size + 4 * C.size := by
  let A := r * C ^ 2 + 1
  let T := r * (r + 2 + r.size + 2 * C.size)
  have hD : (gramGapDenominator r C).size ≤ 2 + T := by
    have exactBound := natSize_uniformGramDenominator_le r C
    change (gramGapDenominator r C).size ≤ _ at exactBound
    simpa only [T,Nat.add_assoc] using exactBound
  have hfac : r.factorial ≤ gramGapDenominator r C := by
    unfold gramGapDenominator
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hpow : A ^ r ≤ gramGapDenominator r C := by
    unfold gramGapDenominator
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
  have hFsize := Nat.size_le_size hfac
  have hPsize := Nat.size_le_size hpow
  have hAsize : A.size ≤ r.size + 2 * C.size + 2 := by
    have h1 := size_pow_le C 2
    have h2 := size_mul_le r (C ^ 2)
    have h3 : A.size ≤ (r * C ^ 2).size + 1 := size_add_one_le _
    omega
  have h4 := size_add_le r C
  have h5 := size_add_le (r + C) A
  have h6 := size_add_le (r + C + A) r.factorial
  have h7 := size_add_le (r + C + A + r.factorial) (A ^ r)
  have h8 := size_add_le (r + C + A + r.factorial + A ^ r) (gramGapDenominator r C)
  have h9 := size_add_le
    (r + C + A + r.factorial + A ^ r + gramGapDenominator r C) 32
  rw [show (32 : ℕ).size = 6 by decide] at h9
  rw [Nat.mul_assoc]
  change (r + C + A + r.factorial + A ^ r + gramGapDenominator r C + 32).size ≤
    24 + 4 * T + 4 * r.size + 4 * C.size
  omega

/-- The gap integer and vertex scale are different fields; this block
leaves `gap.D` intact for subsequent exact common-point recovery. -/
def makeMesh : Com :=
  .seq (.assign "bits.v"
    (.mul (.mul (.lit 4) (.var "mesh.agents")) (.var "gap.D")))
    (.seq bitLength (.seq (.assign "qp.Dbits" (.var "bits.k"))
      (.seq makeD (.assign "mesh.q" (.var "fe.D")))))

def meshBase (n D : ℕ) : ℕ :=
  n + D + 4 * n + 4 * n * D + (4 * n * D).size + spernerMeshScale n D + 32

theorem makeMesh_spec (n D B : ℕ) (hB : meshBase n D < B) :
    Spec B (fun σ => σ.vars "mesh.agents" = n ∧ σ.vars "gap.D" = D)
      makeMesh
      (fun σ τ => τ.vars "mesh.q" = spernerMeshScale n D ∧
        τ.vars "gap.D" = D ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (12 * (4 * n * D).size + 20) := by
  have hnB : n < B := by unfold meshBase at hB; omega
  have hDB : D < B := by unfold meshBase at hB; omega
  have hmulB : 4 * n * D < B := by unfold meshBase at hB; omega
  have hsizeB : (4 * n * D).size < B := by unfold meshBase at hB; omega
  have hqB : spernerMeshScale n D < B := by unfold meshBase at hB; omega
  have h4 : 4 < B := by unfold meshBase at hB; omega
  have h4n : 4 * n < B := by
    unfold meshBase at hB
    omega
  intro σ ⟨hnσ, hDσ⟩
  let υ := σ.setVar "bits.v" (4 * n * D)
  have hload : Run B
      (.assign "bits.v" (.mul (.mul (.lit 4) (.var "mesh.agents")) (.var "gap.D")))
      σ υ 6 := by
    apply Run.assign
    have hn : (Expr.var "mesh.agents").evalB B σ = some n := by
      simpa [hnσ] using evalB_var (B := B) (σ := σ) (x := "mesh.agents") (by simpa [hnσ] using hnB)
    have hD : (Expr.var "gap.D").evalB B σ = some D := by
      simpa [hDσ] using evalB_var (B := B) (σ := σ) (x := "gap.D") (by simpa [hDσ] using hDB)
    exact evalB_bin (op := .mul) (evalB_bin (op := .mul) (evalB_lit h4) hn h4n) hD hmulB
  obtain ⟨ρ, hbits, _, hsize⟩ :=
    (bitLength_spec B (4 * n * D) (by omega) hmulB) υ (by simp [υ])
  let ξ := ρ.setVar "qp.Dbits" (4 * n * D).size
  have hcopy : Run B (.assign "qp.Dbits" (.var "bits.k")) ρ ξ 2 := by
    apply Run.assign
    simpa [hsize] using evalB_var (B := B) (σ := ρ) (x := "bits.k") (by simpa [hsize] using hsizeB)
  obtain ⟨η, hshift, hval, _, _, _⟩ :=
    (makeD_spec B (4 * n * D).size (by omega) hsizeB
      (by simpa [spernerMeshScale] using hqB)) ξ (by simp [ξ])
  let τ := η.setVar "mesh.q" (spernerMeshScale n D)
  have hsave : Run B (.assign "mesh.q" (.var "fe.D")) η τ 2 := by
    apply Run.assign
    simpa [hval, spernerMeshScale] using
      evalB_var (B := B) (σ := η) (x := "fe.D") (by simpa [hval, spernerMeshScale] using hqB)
  have hall := hload.seq (hbits.seq (hcopy.seq (hshift.seq hsave)))
  refine ⟨τ, hall.mono (by omega),
    by simp [τ], (hall.frame_var _ (by decide)).trans hDσ,
    hall.frame_arrs_eqOn (by decide), hall.frame_inp (by decide), hall.out_eq (by decide)⟩

end FairDivision.FE.SpernerGramDenominatorRAM
