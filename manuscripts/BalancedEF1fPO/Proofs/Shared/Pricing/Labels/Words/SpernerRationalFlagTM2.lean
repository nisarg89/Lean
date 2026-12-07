import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import ArithmeticPrograms.Machines.NaturalWordFrameTM2
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-! Literal exact equality/nonnegativity of a canonical rational reply.
Zero belongs to the nonnegative branch independently of its sign field.
Source writing only. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRationalFlagTM2

open FairDivision.FE FairDivision.Optimization FiniteTM2
open Lax109476Proofs.RamRationalArrays
open Lax109476.RationalEncoding Lax759944.BinaryWordEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Polynomial

structure Case where
  mode : ℕ
  value : ℚ

def words (a : Case) : List ℕ := a.mode :: encodeRational a.value

def outputWords (a : Case) : List ℕ :=
  [if (if a.mode = 0 then a.value = 0 else 0 ≤ a.value) then 1 else 0]

def program : Com :=
  .seq (.read "flag.length") (.seq (.read "flag.mode")
    (.seq (.read "flag.sign") (.seq (.read "flag.numerator") (.seq (.read "flag.denominator")
      (.ite (.eq (.var "flag.numerator") (.lit 0)) (.write (.lit 1))
        (.ite (.eq (.var "flag.mode") (.lit 0)) (.write (.lit 0))
          (.ite (.eq (.var "flag.sign") (.lit 0)) (.write (.lit 1)) (.write (.lit 0)))))))))

noncomputable def exponent : Polynomial ℕ := X + C 10

theorem program_spec (a : Case) :
    Spec (PolynomialBaseProgramTM2.base exponent (words a))
      (fun σ => σ = initEnv (fun _ => 0) ((words a).length :: words a)) program
      (fun _ τ => τ.out = outputWords a) 30 := by
  let B := PolynomialBaseProgramTM2.base exponent (words a)
  have hBase : B = 2^(bitSize (words a)+10) := by simp [B,PolynomialBaseProgramTM2.base,exponent]
  have hB : 2 < B := by
    rw [hBase]
    exact (by decide : 2 < 2^10).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hWord (u : ℕ) (hu : u ∈ words a) : u < B := by
    rw [hBase]
    exact (Nat.lt_size_self u).trans_le
      (Nat.pow_le_pow_right (by decide)
        ((Lax109476Proofs.WordSolverSize.member_size_le hu).trans (by omega)))
  have hMode : a.mode < B := hWord a.mode (by simp [words])
  have hSign : rationalSign a.value < B := hWord _ (by simp [words,encodeRational,rationalSign,Rat.num_neg])
  have hNumerator : a.value.num.natAbs < B := hWord _ (by simp [words,encodeRational,rationalSign,Rat.num_neg])
  have hZero : a.value.num.natAbs = 0 ↔ a.value = 0 := by
    rw [Int.natAbs_eq_zero,Rat.num_eq_zero]
  have hNonnegative : rationalSign a.value = 0 ↔ 0 ≤ a.value := by
    constructor
    · intro hSignZero
      apply Rat.num_nonneg.mp
      by_contra hNumeratorNegative
      have hNegative : a.value.num < 0 := lt_of_not_ge hNumeratorNegative
      have hSignOne : rationalSign a.value = 1 := if_pos hNegative
      exact zero_ne_one (hSignZero.symm.trans hSignOne)
    · intro hValue
      exact if_neg (not_lt_of_ge (Rat.num_nonneg.mpr hValue))
  let σ0 := initEnv (fun _ => 0) ((words a).length :: words a)
  let σ1 : Env := { σ0.setVar "flag.length" 4 with inp := words a }
  let σ2 : Env := { σ1.setVar "flag.mode" a.mode with inp := encodeRational a.value }
  let σ3 : Env := { σ2.setVar "flag.sign" (rationalSign a.value) with
    inp := [a.value.num.natAbs,a.value.den] }
  let σ4 : Env := { σ3.setVar "flag.numerator" a.value.num.natAbs with inp := [a.value.den] }
  let σ5 : Env := { σ4.setVar "flag.denominator" a.value.den with inp := [] }
  have rLength : Run B (.read "flag.length") σ0 σ1 1 :=
    Run.read (by simp [σ0,words,encodeRational,initEnv])
  have rMode : Run B (.read "flag.mode") σ1 σ2 1 := Run.read rfl
  have rSign : Run B (.read "flag.sign") σ2 σ3 1 :=
    Run.read (by simp [σ2,encodeRational,rationalSign,Rat.num_neg])
  have rNumerator : Run B (.read "flag.numerator") σ3 σ4 1 := Run.read rfl
  have rDenominator : Run B (.read "flag.denominator") σ4 σ5 1 := Run.read rfl
  have readValue (name : String) (v : ℕ) (hv : σ5.vars name = v) (hvb : v < B) :
      (Expr.var name).evalB B σ5 = some v := by
    simpa only [hv] using
      (evalB_var (B := B) (σ := σ5) (x := name) (by rw [hv]; exact hvb))
  have eMode := readValue "flag.mode" a.mode
    (by simp [σ5,σ4,σ3,σ2,Env.setVar]) hMode
  have eSign := readValue "flag.sign" (rationalSign a.value)
    (by simp [σ5,σ4,σ3,Env.setVar]) hSign
  have eNumerator := readValue "flag.numerator" a.value.num.natAbs
    (by simp [σ5,σ4,Env.setVar]) hNumerator
  have eZero : (Expr.lit 0).evalB B σ5 = some 0 := evalB_lit (by omega)
  have hNumeratorTest := evalB_condEq eNumerator eZero
  have hModeTest := evalB_condEq eMode eZero
  have hSignTest := evalB_condEq eSign eZero
  let decision : Com := .ite (.eq (.var "flag.numerator") (.lit 0)) (.write (.lit 1))
    (.ite (.eq (.var "flag.mode") (.lit 0)) (.write (.lit 0))
      (.ite (.eq (.var "flag.sign") (.lit 0)) (.write (.lit 1)) (.write (.lit 0))))
  have hDecision : ∃ τ, Run B decision σ5 τ 25 ∧ τ.out = outputWords a := by
    have writeZero : Run B (.write (.lit 0)) σ5 { σ5 with out := σ5.out ++ [0] } 2 :=
      Run.write (evalB_lit (by omega))
    have writeOne : Run B (.write (.lit 1)) σ5 { σ5 with out := σ5.out ++ [1] } 2 :=
      Run.write (evalB_lit (by omega))
    by_cases hz : a.value.num.natAbs = 0
    · refine ⟨_,(Run.ite_true (by simpa [hz] using hNumeratorTest) writeOne).mono
        (by decide),?_⟩
      simp [σ5,σ4,σ3,σ2,σ1,σ0,Env.setVar,initEnv,outputWords,hZero.mp hz]
    · have hnTest : (Cond.eq (.var "flag.numerator") (.lit 0)).evalB B σ5 = some false := by
        simpa [hz] using hNumeratorTest
      have hq : a.value ≠ 0 := fun hq => hz (hZero.mpr hq)
      by_cases hm : a.mode = 0
      · refine ⟨_,(Run.ite_false hnTest
          (Run.ite_true (by simpa [hm] using hModeTest) writeZero)).mono (by decide),?_⟩
        simp [σ5,σ4,σ3,σ2,σ1,σ0,Env.setVar,initEnv,outputWords,hm,hq]
      · have hmTest : (Cond.eq (.var "flag.mode") (.lit 0)).evalB B σ5 = some false := by
          simpa [hm] using hModeTest
        by_cases hs : rationalSign a.value = 0
        · refine ⟨_,(Run.ite_false hnTest (Run.ite_false hmTest
            (Run.ite_true (by simpa [hs] using hSignTest) writeOne))).mono (by decide),?_⟩
          simp [σ5,σ4,σ3,σ2,σ1,σ0,Env.setVar,initEnv,outputWords,hm,hNonnegative.mp hs]
        · have hsTest : (Cond.eq (.var "flag.sign") (.lit 0)).evalB B σ5 = some false := by
            simpa [hs] using hSignTest
          refine ⟨_,(Run.ite_false hnTest (Run.ite_false hmTest
            (Run.ite_false hsTest writeZero))).mono (by decide),?_⟩
          simp [σ5,σ4,σ3,σ2,σ1,σ0,Env.setVar,initEnv,outputWords,hm,
            show ¬0 ≤ a.value from fun hv => hs (hNonnegative.mpr hv)]
  obtain ⟨τ,rDecision,hOutput⟩ := hDecision
  rintro σ rfl
  refine ⟨τ,?_,hOutput⟩
  exact rLength.seq (rMode.seq (rSign.seq (rNumerator.seq (rDenominator.seq rDecision))))

theorem finitePolytime : FinitePolytime (fun a : Case => encode (words a)) encode outputWords := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec words id outputWords program
    (fun _ _ => 0) exponent (C 30) (fun _ => 30)
  · intro a; simp [exponent]
  · exact program_spec
  · intro a u hu
    have hs : u.size ≤ bitSize (words a) + 1 := by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (Lax109476Proofs.RationalSizeBounds.size_le_self _).trans
          ((Lax109476Proofs.WordSolverSize.length_le_bitSize _).trans (by omega))
      · exact (Lax109476Proofs.WordSolverSize.member_size_le hu).trans (by omega)
    exact (Nat.lt_size_self u).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [exponent]; omega))
  · intro a; simp

end FairDivision.FE.SpernerRationalFlagTM2
