import Mathlib.Data.List.GetD
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerFirstSignScanRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Exact leftmost-index result of the fixed first-hit command

The earlier scan invariant established a valid selected hit. For the
serialized deterministic manuscript answer, record additionally that
the saved index is the first hit in the inspected prefix, including
copy zero as the explicit no-hit fallback.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFirstSignExactRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFirstSignScanRAM

/-- A total, explicit left-to-right search of the inspected prefix. -/
def firstHitPrefix (hits : List ℕ) (i : ℕ) : Option ℕ :=
  (List.range i).find? (fun j => decide (hits.getD j 0 = 1))

@[simp] theorem firstHitPrefix_zero (hits : List ℕ) : firstHitPrefix hits 0 = none := rfl

theorem firstHitPrefix_step (hits : List ℕ) (i : ℕ) :
    firstHitPrefix hits (i + 1) =
      match firstHitPrefix hits i with
      | some j => some j
      | none => if hits.getD i 0 = 1 then some i else none := by
  simp only [firstHitPrefix, List.range_succ, List.find?_append]
  cases h : (List.range i).find? (fun j => decide (hits.getD j 0 = 1)) <;>
    simp [h]

theorem firstHitPrefix_some_lt (hits : List ℕ) (i j : ℕ)
    (h : firstHitPrefix hits i = some j) : j < i := by
  have hm := List.mem_of_find?_eq_some h
  exact List.mem_range.mp hm

/-- The exact saved flag/index, rather than only validity of a found hit. -/
def ExactInvariant (hits : List ℕ) (K : ℕ) (σ : Env) : Prop :=
  σ.arrs "sign.hits" = hits ∧ σ.vars "sign.cursor" ≤ K ∧
  σ.vars "sign.count" = K ∧
  σ.vars "sign.found" = (if (firstHitPrefix hits (σ.vars "sign.cursor")).isSome then 1 else 0) ∧
  σ.vars "sign.best" = (firstHitPrefix hits (σ.vars "sign.cursor")).getD 0

/-- The literal scan step preserves the first-hit prefix computation. -/
theorem scanHitStep_exact_spec (B K : ℕ) (hits : List ℕ)
    (hB : 3 < B) (hKB : K < B) (hLength : hits.length = K)
    (hBits : ∀ v ∈ hits, v ≤ 1) :
    Spec B (fun σ => ExactInvariant hits K σ ∧ σ.vars "sign.cursor" < K)
      scanHitStep
      (fun σ τ => ExactInvariant hits K τ ∧
        τ.vars "sign.cursor" = σ.vars "sign.cursor" + 1) 20 := by
  intro σ ⟨⟨hArray, hLe, hCount, hFound, hBest⟩, hLt⟩
  let i := σ.vars "sign.cursor"
  let v := hits.getD i 0
  have hi : i < hits.length := by omega
  have hiB : i < B := hLt.trans hKB
  have hNext : i + 1 < B := by omega
  have hValue : v ≤ 1 := by
    simpa only [v, List.getD_eq_getElem _ _ hi] using hBits _ (List.getElem_mem hi)
  have hEntryBound : hits[σ.vars "sign.cursor"] < B :=
    (hBits _ (List.getElem_mem hi)).trans_lt (by omega : 1 < B)
  have hGet : (σ.arrs "sign.hits")[i]? = some v := by
    simp [hArray, v, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  have hFlag : σ.vars "sign.found" < B := by
    rw [hFound]
    split_ifs <;> omega
  have hSaved : σ.vars "sign.best" < B := by
    rw [hBest]
    cases hSearch : firstHitPrefix hits i with
    | none => simp; omega
    | some j =>
        have hh := firstHitPrefix_some_lt hits i j hSearch
        simp
        omega
  have hStep := firstHitPrefix_step hits i
  dsimp [scanHitStep, selectHit]
  cases hSearch : firstHitPrefix hits i with
  | none =>
      by_cases hHit : v = 1
      · run_vcg
        all_goals simp_all [ExactInvariant, i, v] <;> omega
      · run_vcg
        all_goals simp_all [ExactInvariant, i, v] <;> omega
  | some j =>
      run_vcg
      all_goals simp_all [ExactInvariant, i, v] <;> omega

/-- The saved numeric index is exactly the finite first-match search,
on every bit table, including tables containing no hit. -/
theorem scanFirstHit_exact_spec (B K : ℕ) (hits : List ℕ)
    (hB : 3 < B) (hKB : K < B) (hLength : hits.length = K)
    (hBits : ∀ v ∈ hits, v ≤ 1) :
    Spec B (fun σ => σ.arrs "sign.hits" = hits ∧ σ.vars "sign.count" = K)
      scanFirstHit
      (fun _ τ => τ.vars "sign.best" = (firstHitPrefix hits K).getD 0 ∧
        τ.vars "sign.found" = (if (firstHitPrefix hits K).isSome then 1 else 0))
      (24 * K + 10) := by
  intro σ ⟨hArray, hCount⟩
  let I := ExactInvariant hits K
  let υ := σ.setVar "sign.found" 0
  let θ := υ.setVar "sign.best" 0
  have rFound : Run B (.assign "sign.found" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign (evalB_lit (by omega : 0 < B))
  have rBest : Run B (.assign "sign.best" (.lit 0)) υ θ 2 := by
    simpa [θ, Expr.size] using Run.assign (evalB_lit (by omega : 0 < B))
  have hInitial : I (θ.setVar "sign.cursor" 0) := by
    simp [I, ExactInvariant, θ, υ, hArray, hCount]
  have hLoop := Spec.forRangeZero "sign.cursor" "sign.count" I K 20 hKB
    (fun ρ hρ => hρ.2.1) (fun ρ hρ => hρ.2.2.1)
    (scanHitStep_exact_spec B K hits hB hKB hLength hBits)
  obtain ⟨τ, rLoop, hFinal, hCursor⟩ := hLoop θ hInitial
  refine ⟨τ, ?_, ?_, ?_⟩
  · unfold scanFirstHit
    exact (rFound.seq (rBest.seq rLoop)).mono (by omega)
  · simpa [hCursor] using hFinal.2.2.2.2
  · simpa [hCursor] using hFinal.2.2.2.1

private theorem find_map_naturals {K : ℕ} (xs : List (Fin K)) (P : ℕ → Bool) :
    (xs.map Fin.val).find? P = (xs.find? (fun i => P i.val)).map Fin.val := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases h : P i.val <;> simp [List.find?_cons, h, ih]

/-- The numeric search is exactly the same finite enumeration as the
manuscript's first-good-copy selector. -/
theorem firstHitPrefix_signHitWords {N M K : ℕ}
    (S : StrongSpernerLabel N M) (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K)) (coordinate : Fin N) (sign : Bool) :
    firstHitPrefix (signHitWords S points good coordinate sign) K =
      (S.firstGoodSignCopy? points good coordinate sign).map Fin.val := by
  have hRange : (List.finRange K).map Fin.val = List.range K := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp
  unfold firstHitPrefix
  rw [← hRange, find_map_naturals]
  rw [firstGoodSignCopy?_eq_hitFind]

/-- The numeric default zero agrees with the typed selector's default
copy zero whenever the copy set is positive. -/
theorem firstHitPrefix_default_eq_firstGoodSignCopy {N M K : ℕ}
    (S : StrongSpernerLabel N M) (hK : 0 < K)
    (points : Fin K → Fin N → Fin M) (good : Finset (Fin K))
    (coordinate : Fin N) (sign : Bool) :
    (firstHitPrefix (signHitWords S points good coordinate sign) K).getD 0 =
      (S.firstGoodSignCopy hK points good coordinate sign).val := by
  rw [firstHitPrefix_signHitWords]
  unfold StrongSpernerLabel.firstGoodSignCopy
  cases S.firstGoodSignCopy? points good coordinate sign <;> rfl

end StrongSpernerFirstSignExactRAM
end FairDivision.FE.Hardness
