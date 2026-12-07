import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagDecisionCompilerRAM

/-!
# Fixed decision tree for the six FE market buyer roles

The manuscript's valuation table is a finite equality-test program on
numeric role and vertex words. A balancing good uses the sentinel owner
`n`, which differs from every genuine vertex ordinal. Consequently the
same tree handles both listed and balancing goods without a separate
exceptional output branch.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketNumericDecision

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagDecisionCompilerRAM

/-- Sentinel representation for a good with no owning graph vertex. -/
def goodOwnerWord {n : ℕ} : Option (Fin n) → ℕ
  | none => n
  | some v => v.val

theorem goodOwnerWord_le {n : ℕ} (o : Option (Fin n)) :
    goodOwnerWord o ≤ n := by
  cases o with
  | none => rfl
  | some v => exact Nat.le_of_lt v.isLt

theorem goodOwnerWord_eq_vertex {n : ℕ}
    (o : Option (Fin n)) (v : Fin n) :
    goodOwnerWord o = v.val ↔ o = some v := by
  cases o with
  | none =>
      constructor
      · intro h
        have hv := v.isLt
        change n = v.val at h
        omega
      · intro h
        cases h
  | some w =>
      constructor
      · intro h
        exact congrArg some (Fin.ext h)
      · intro h
        cases Option.some.inj h
        rfl

private def zero : Decision := .leaf (0 : Fin 3)
private def half : Decision := .leaf (1 : Fin 3)
private def one : Decision := .leaf (2 : Fin 3)

/-- Test a good role code, then compare its owner with a buyer field. -/
def goodAt (k : Fin 6) (r : Register)
    (yes no : Decision) : Decision :=
  .test (.register .goodKind) (.code k)
    (.test (.register .goodOwner) (.register r) yes no)
    no

/-- The six-case paper table, rendered as a fixed equality-test tree. -/
def marketDecision : Decision :=
  let lower :=
    goodAt 0 .buyerOwner half
      (goodAt 1 .buyerOwner one zero)
  let upper :=
    goodAt 1 .buyerOwner half
      (goodAt 4 .buyerOwner half
        (goodAt 2 .buyerOwner one zero))
  let floor :=
    goodAt 0 .buyerOwner half
      (goodAt 1 .buyerOwner one
        (goodAt 3 .buyerOwner one zero))
  let wire :=
    goodAt 0 .buyerOwner half
      (goodAt 2 .buyerTarget one zero)
  let floorAnchor := goodAt 3 .buyerOwner one zero
  let upperAnchor := goodAt 4 .buyerOwner one zero
  .test (.register .buyerKind) (.code 0) lower
    (.test (.register .buyerKind) (.code 1) upper
      (.test (.register .buyerKind) (.code 2) floor
        (.test (.register .buyerKind) (.code 3) wire
          (.test (.register .buyerKind) (.code 4)
            floorAnchor upperAnchor))))

/-- The five scalar fields consumed by the fixed selector. -/
def DescriptorRegisters {n : ℕ}
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n)
    (σ : Env) : Prop :=
  σ.vars "buyer.kind" = b.kind ∧
  σ.vars "buyer.owner" = b.owner.val ∧
  σ.vars "buyer.target" = b.target.val ∧
  σ.vars "good.kind" = g.kind ∧
  σ.vars "good.owner" = goodOwnerWord g.owner

theorem goodAt_value (k : Fin 6) (r : Register)
    (yes no : Decision) (σ : Env) :
    (goodAt k r yes no).value σ =
      if σ.vars "good.kind" = k.val ∧
          σ.vars "good.owner" = σ.vars r.name then
        yes.value σ else no.value σ := by
  change (if σ.vars "good.kind" = k.val then
      (if σ.vars "good.owner" = σ.vars r.name then yes.value σ else no.value σ)
    else no.value σ) = _
  by_cases hk : σ.vars "good.kind" = k.val <;>
    by_cases hr : σ.vars "good.owner" = σ.vars r.name <;>
    simp [hk, hr]

/-- The executable tree agrees with the mathematical numeric lookup.
The owner-sentinel lemma discharges the balancing-good case. -/
theorem marketDecision_value_eq_numericMarketTag {n : ℕ}
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n)
    (σ : Env) (hσ : DescriptorRegisters b g σ) :
    marketDecision.value σ = numericMarketTag b g := by
  rcases hσ with ⟨hbk, hbo, hbt, hgk, hgo⟩
  have howner :
      (g.owner = some b.owner) ↔
        goodOwnerWord g.owner = b.owner.val :=
    (goodOwnerWord_eq_vertex g.owner b.owner).symm
  have htarget :
      (g.owner = some b.target) ↔
        goodOwnerWord g.owner = b.target.val :=
    (goodOwnerWord_eq_vertex g.owner b.target).symm
  by_cases hb0 : b.kind = 0
  · by_cases ho : goodOwnerWord g.owner = b.owner.val <;>
      simp [marketDecision, goodAt_value, Decision.value, Atom.value,
        Register.name, zero, half, one,
        numericMarketTag, hbk, hbo, hbt,
        hgk, hgo, howner, htarget,
        hb0, ho, ite_or]
  by_cases hb1 : b.kind = 1
  · by_cases ho : goodOwnerWord g.owner = b.owner.val <;>
      simp [marketDecision, goodAt_value, Decision.value, Atom.value,
        Register.name, zero, half, one,
        numericMarketTag, hbk, hbo, hbt,
        hgk, hgo, howner, htarget,
        hb0, hb1, ho, ite_or]
  by_cases hb2 : b.kind = 2
  · by_cases ho : goodOwnerWord g.owner = b.owner.val <;>
      simp [marketDecision, goodAt_value, Decision.value, Atom.value,
        Register.name, zero, half, one,
        numericMarketTag, hbk, hbo, hbt,
        hgk, hgo, howner, htarget,
        hb0, hb1, hb2, ho,
        ite_or]
  by_cases hb3 : b.kind = 3
  · by_cases ho : goodOwnerWord g.owner = b.owner.val <;>
      by_cases ht : goodOwnerWord g.owner = b.target.val <;>
      simp [marketDecision, goodAt_value, Decision.value, Atom.value,
        Register.name, zero, half, one,
        numericMarketTag, hbk, hbo, hbt,
        hgk, hgo, howner, htarget,
        hb0, hb1, hb2, hb3,
        ho, ht, ite_or]
  by_cases hb4 : b.kind = 4
  · by_cases ho : goodOwnerWord g.owner = b.owner.val <;>
      simp [marketDecision, goodAt_value, Decision.value, Atom.value,
        Register.name, zero, half, one,
        numericMarketTag, hbk, hbo, hbt,
        hgk, hgo, howner, htarget,
        hb0, hb1, hb2, hb3,
        hb4, ho, ite_or]
  · by_cases ho : goodOwnerWord g.owner = b.owner.val <;>
      simp [marketDecision, goodAt_value, Decision.value, Atom.value,
        Register.name, zero, half, one,
        numericMarketTag, hbk, hbo, hbt,
        hgk, hgo, howner, htarget,
        hb0, hb1, hb2, hb3,
        hb4, ho, ite_or]

/-- Running the compiled fixed tree computes the exact numeric table tag
at one already-loaded buyer-good descriptor pair. -/
theorem marketDecision_run {n : ℕ}
    (B : ℕ) (hB : 6 < B) (hnB : n < B)
    (b : BuyerTagDescriptor n) (g : GoodTagDescriptor n)
    (hbk : b.kind ≤ 5) (hgk : g.kind ≤ 5)
    (σ : Env) (hσ : DescriptorRegisters b g σ) :
    ∃ τ, Run B marketDecision.compile σ τ
        (4 * marketDecision.height + 2) ∧
      τ.vars "entry.tag" = numericMarketTag b g ∧
      τ.arrs = σ.arrs ∧ τ.out = σ.out := by
  have hreg : ∀ r : Register, σ.vars r.name < B := by
    intro r
    rcases hσ with ⟨hbkσ, hbo, hbt, hgkσ, hgo⟩
    cases r with
    | buyerKind => simpa [Register.name, hbkσ] using
        (show b.kind < B by omega)
    | buyerOwner => simpa [Register.name, hbo] using
        (b.owner.isLt.trans hnB)
    | buyerTarget => simpa [Register.name, hbt] using
        (b.target.isLt.trans hnB)
    | goodKind => simpa [Register.name, hgkσ] using
        (show g.kind < B by omega)
    | goodOwner => simpa [Register.name, hgo] using
        (lt_of_le_of_lt (goodOwnerWord_le g.owner) hnB)
  obtain ⟨τ, hr, htag, harr, hout⟩ :=
    Decision.compile_run B hB marketDecision σ hreg
  refine ⟨τ, hr, ?_, harr, hout⟩
  rw [htag]
  exact marketDecision_value_eq_numericMarketTag b g σ hσ

end MarketNumericDecision
end FairDivision.FE.Hardness
