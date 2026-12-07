import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadWitness

/-!
# Extract all raw decoder stages from a successful FE query-prefix parse

The pure prefix grammar is a succession of eight `Option` binds.  Its
successful result supplies exactly the intermediate suffix witness consumed
by the costed RAM payload theorem, with the header dimensions and caps
identified definitionally.  This applies to unreduced rational spellings.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.WordDecoding

theorem spernerQPPaddedKKTRawPayloadWitness_of_prefix
    (n m D C : ℕ) (xs : List ℕ)
    (q : SpernerQPPaddedKKTQuery) (reply : List ℕ)
    (h : readSpernerQPPaddedKKTQueryPrefix
      ([n, m, D, C] ++ xs) = some (q, reply)) :
    q.n = n ∧ q.m = m ∧ q.D = D ∧ q.C = C ∧
      Nonempty (SpernerQPPaddedKKTRawPayloadWitness q xs reply) := by
  have hguard : n ≤ xs.length ∧ m ≤ xs.length ∧
      n * m ≤ xs.length := by
    by_contra hh
    simp [readSpernerQPPaddedKKTQueryPrefix, hh] at h
  simp only [readSpernerQPPaddedKKTQueryPrefix,
    List.cons_append, List.nil_append,
    if_neg (show ¬¬(n ≤ xs.length ∧ m ≤ xs.length ∧
      n * m ≤ xs.length) by exact not_not.mpr hguard)] at h
  obtain ⟨⟨v, afterV⟩, hV, h₁⟩ :=
    Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rho, afterRho⟩, hRho, h₂⟩ :=
    Option.bind_eq_some_iff.mp h₁
  obtain ⟨⟨M₀, afterM0⟩, hM0, h₃⟩ :=
    Option.bind_eq_some_iff.mp h₂
  obtain ⟨⟨lam, afterLam⟩, hLam, h₄⟩ :=
    Option.bind_eq_some_iff.mp h₃
  obtain ⟨⟨w, afterW⟩, hW, h₅⟩ :=
    Option.bind_eq_some_iff.mp h₄
  obtain ⟨⟨xi, afterXi⟩, hXi, h₆⟩ :=
    Option.bind_eq_some_iff.mp h₅
  obtain ⟨⟨price, afterPrice⟩, hPrice, h₇⟩ :=
    Option.bind_eq_some_iff.mp h₆
  obtain ⟨⟨positiveXi, afterPositive⟩, hPositive, h₈⟩ :=
    Option.bind_eq_some_iff.mp h₇
  simp only [Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h₈
  rcases h₈ with ⟨hquery, hreply⟩
  subst q
  subst reply
  refine ⟨rfl, rfl, rfl, rfl, ⟨?_⟩⟩
  exact {
    afterV := afterV
    afterRho := afterRho
    afterM0 := afterM0
    afterLam := afterLam
    afterW := afterW
    afterXi := afterXi
    afterPrice := afterPrice
    hV := hV
    hRho := hRho
    hM0 := hM0
    hLam := hLam
    hW := hW
    hXi := hXi
    hPrice := hPrice
    hPositive := hPositive
  }

end FairDivision.FE
