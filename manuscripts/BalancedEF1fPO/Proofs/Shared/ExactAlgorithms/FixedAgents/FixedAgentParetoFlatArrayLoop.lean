import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Counted row-major fill of a represented rational LP array

This generic loop isolates the only nontrivial list-state invariant
needed by the Pareto LP producer: every entry before the cursor equals
the intended flat program datum. Instantiation requires a costed
single-entry selector for the FE matrix/RHS/objective case. The loop
itself adds only four instructions per entry plus initialization.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

/-- Earlier LP entries are exact; later preallocated entries may still
be zero or hold an irrelevant previous value. -/
def RationalPrefixFilled
    (target current : List ℚ) (i : ℕ) : Prop :=
  current.length = target.length ∧
  i ≤ target.length ∧
  ∀ (j : ℕ) (hj : j < i)
    (hc : j < current.length) (ht : j < target.length),
    current[j] = target[j]

theorem RationalPrefixFilled.zero
    (target current : List ℚ)
    (hlen : current.length = target.length) :
    RationalPrefixFilled target current 0 := by
  refine ⟨hlen, Nat.zero_le _, ?_⟩
  intro j hj
  omega

theorem RationalPrefixFilled.step
    (target current : List ℚ) (i : ℕ)
    (hI : RationalPrefixFilled target current i)
    (hi : i < target.length) :
    RationalPrefixFilled target
      (current.set i target[i]) (i + 1) := by
  rcases hI with ⟨hlen, hle, hprefix⟩
  have hci : i < current.length := by omega
  refine ⟨by simpa using hlen, by omega, ?_⟩
  intro j hj hc ht
  by_cases hji : j = i
  · subst j
    simp [hci]
  · have hjold : j < i := by omega
    have hset := List.getElem_set_of_ne
      (l := current) (i := i) (j := j)
      (Ne.symm hji) target[i] hc
    exact hset.trans (hprefix j hjold
      (by simpa using hc) ht)

theorem RationalPrefixFilled.finish
    (target current : List ℚ)
    (hI : RationalPrefixFilled
      target current target.length) :
    current = target := by
  rcases hI with ⟨hlen, _, hprefix⟩
  apply List.ext_getElem hlen
  intro j hc ht
  exact hprefix j ht hc ht

/-- The fixed counted loop body is supplied by one costed entry
selector; this theorem handles the entire array and the exact final
representation without assuming the selector's correctness. -/
theorem rationalParetoFlatArrayLoop_spec
    (B Kb : ℕ) (target countField indexField : String)
    (data : List ℚ) (entry : Com) (Q : Env → Prop)
    (hNB : data.length < B)
    (hFields : countField ≠ indexField)
    (hEntry : ∀ (current : List ℚ) (k : ℕ),
      RationalPrefixFilled data current k →
      ∀ (hk : k < data.length),
      Spec B
        (fun σ => Represents target current σ ∧
          σ.vars indexField = k ∧
          σ.vars countField = data.length ∧ Q σ)
        entry
        (fun _ τ =>
          Represents target (current.set k (data.get ⟨k, hk⟩)) τ ∧
          τ.vars indexField = k + 1 ∧
          τ.vars countField = data.length ∧ Q τ)
        Kb) :
    Spec B
      (fun σ =>
        Represents target (List.replicate data.length 0) σ ∧
        σ.vars countField = data.length ∧
        Q (σ.setVar indexField 0))
      (.seq (.assign indexField (.lit 0))
        (.while (.lt (.var indexField) (.var countField)) entry))
      (fun _ τ => Represents target data τ ∧ Q τ)
      ((Kb + 4) * data.length + 6) := by
  let I : Env → Prop := fun σ =>
    ∃ current : List ℚ,
      Represents target current σ ∧
      RationalPrefixFilled data current (σ.vars indexField) ∧
      σ.vars countField = data.length ∧ Q σ
  have hle : ∀ σ, I σ → σ.vars indexField ≤ data.length := by
    intro σ ⟨current, _, hprefix, _, _⟩
    exact hprefix.2.1
  have hcount : ∀ σ, I σ →
      σ.vars countField = data.length := by
    intro σ ⟨current, _, _, hc, _⟩
    exact hc
  have hbody :
      Spec B
        (fun σ => I σ ∧ σ.vars indexField < data.length)
        entry
        (fun σ τ => I τ ∧
          τ.vars indexField = σ.vars indexField + 1)
        Kb := by
    intro σ ⟨⟨current, hRep, hPrefix, hc, hQ⟩, hlt⟩
    obtain ⟨τ, hr, hRepτ, hIndexτ, hcτ, hQτ⟩ :=
      (hEntry current (σ.vars indexField) hPrefix hlt)
        σ ⟨hRep, rfl, hc, hQ⟩
    refine ⟨τ, hr, ⟨current.set (σ.vars indexField)
      data[σ.vars indexField], hRepτ, ?_, hcτ, hQτ⟩,
      hIndexτ⟩
    rw [hIndexτ]
    exact RationalPrefixFilled.step data current
      (σ.vars indexField) hPrefix hlt
  have hLoop := Spec.forRangeZero
    indexField countField I data.length Kb
    hNB hle hcount hbody
  intro σ ⟨hRep, hc, hQ⟩
  have hInitial : I (σ.setVar indexField 0) := by
    refine ⟨List.replicate data.length 0, ?_, ?_, ?_, hQ⟩
    · simpa [Represents] using hRep
    · simpa using RationalPrefixFilled.zero
        data (List.replicate data.length 0) (by simp)
    · simpa [Env.setVar, hFields] using hc
  obtain ⟨τ, hr, ⟨current, hRepτ, hPrefixτ, _, hQτ⟩,
      hIndexτ⟩ := hLoop σ hInitial
  have hFinal : current = data := by
    apply RationalPrefixFilled.finish data current
    simpa [hIndexτ] using hPrefixτ
  exact ⟨τ, hr, by simpa [hFinal] using hRepτ, hQτ⟩

end FairDivision.FE
