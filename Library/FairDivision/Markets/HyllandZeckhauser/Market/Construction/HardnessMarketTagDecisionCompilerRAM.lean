import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorProduct
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput

/-!
# A fixed decision-tree compiler for three-valued market cells

A numeric market cell is determined by equality tests on five machine
registers and the six fixed role codes. This leaf gives the generic
costed IMP+ proof for any such tree. The tree used by the manuscript's
role table is supplied in the next leaf. Every path has cost at most
`4 * height + 2`, independent of the graph size and valuation table.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketTagDecisionCompilerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The five fields used by the manuscript's per-cell decision table. -/
inductive Register where
  | buyerKind | buyerOwner | buyerTarget | goodKind | goodOwner
  deriving DecidableEq

def Register.name : Register → String
  | .buyerKind => "buyer.kind"
  | .buyerOwner => "buyer.owner"
  | .buyerTarget => "buyer.target"
  | .goodKind => "good.kind"
  | .goodOwner => "good.owner"

/-- A test operand is either one of the five registers or one of the
six fixed role codes. -/
inductive Atom where
  | register (r : Register)
  | code (c : Fin 6)

def Atom.expr : Atom → Expr
  | .register r => .var r.name
  | .code c => .lit c.val

def Atom.value (σ : Env) : Atom → ℕ
  | .register r => σ.vars r.name
  | .code c => c.val

/-- The finite branch program has only three allowed output leaves. -/
inductive Decision where
  | leaf (tag : Fin 3)
  | test (a b : Atom) (yes no : Decision)

def Decision.value (σ : Env) : Decision → ℕ
  | .leaf tag => tag.val
  | .test a b yes no =>
      if a.value σ = b.value σ then yes.value σ else no.value σ

def Decision.compile : Decision → Com
  | .leaf tag => .assign "entry.tag" (.lit tag.val)
  | .test a b yes no =>
      .ite (.eq a.expr b.expr) yes.compile no.compile

/-- The longest branch path; each test is one IMP+ conditional. -/
def Decision.height : Decision → ℕ
  | .leaf _ => 0
  | .test _ _ yes no => 1 + max yes.height no.height

theorem Atom.evalB (B : ℕ) (hB : 6 < B)
    (σ : Env) (hreg : ∀ r : Register, σ.vars r.name < B)
    (a : Atom) :
    a.expr.evalB B σ = some (a.value σ) := by
  cases a with
  | register r =>
      simpa [Atom.expr, Atom.value] using
        (Lax808846Proofs.Reasoning.evalB_var
          (B := B) (σ := σ) (x := r.name) (hreg r))
  | code c =>
      have hc : c.val < B := lt_trans c.isLt hB
      simpa [Atom.expr, Atom.value] using
        (Lax808846Proofs.Reasoning.evalB_lit
          (B := B) (σ := σ) hc)

/-- Executing a decision tree sets the exact selected three-value tag.
The state contains the same arrays and output tape afterward. -/
theorem Decision.compile_run (B : ℕ) (hB : 6 < B)
    (d : Decision) (σ : Env)
    (hreg : ∀ r : Register, σ.vars r.name < B) :
    ∃ τ, Run B d.compile σ τ (4 * d.height + 2) ∧
      τ.vars "entry.tag" = d.value σ ∧
      τ.arrs = σ.arrs ∧
      τ.out = σ.out := by
  induction d with
  | leaf tag =>
      let τ := σ.setVar "entry.tag" tag.val
      have htag : tag.val < B := lt_trans tag.isLt (by omega)
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [Decision.compile, Decision.height, Expr.size, τ]
          using (Run.assign
            (Lax808846Proofs.Reasoning.evalB_lit
              (B := B) (σ := σ) htag))
      · simp [τ, Decision.value, Env.setVar]
  | test a b yes no ihyes ihno =>
      have ha := a.evalB B hB σ hreg
      have hb := b.evalB B hB σ hreg
      have htest := Lax808846Proofs.Reasoning.evalB_condEq ha hb
      have hsize : (Cond.eq a.expr b.expr).size = 3 := by
        cases a <;> cases b <;> rfl
      by_cases heq : a.value σ = b.value σ
      · have htrue : (Cond.eq a.expr b.expr).evalB B σ =
            some true := by simpa [heq] using htest
        obtain ⟨τ, hr, htag, harr, hout⟩ := ihyes
        refine ⟨τ, ?_, ?_, harr, hout⟩
        · have hmax : yes.height ≤
              max yes.height no.height := le_max_left _ _
          have hcost :
              1 + (Cond.eq a.expr b.expr).size +
                (4 * yes.height + 2) ≤
                  4 * (Decision.test a b yes no).height + 2 := by
            rw [hsize]
            simp only [Decision.height]
            omega
          exact (Run.ite_true htrue hr).mono hcost
        · simpa [Decision.value, heq] using htag
      · have hfalse : (Cond.eq a.expr b.expr).evalB B σ =
            some false := by simpa [heq] using htest
        obtain ⟨τ, hr, htag, harr, hout⟩ := ihno
        refine ⟨τ, ?_, ?_, harr, hout⟩
        · have hmax : no.height ≤
              max yes.height no.height := le_max_right _ _
          have hcost :
              1 + (Cond.eq a.expr b.expr).size +
                (4 * no.height + 2) ≤
                  4 * (Decision.test a b yes no).height + 2 := by
            rw [hsize]
            simp only [Decision.height]
            omega
          exact (Run.ite_false hfalse hr).mono hcost
        · simpa [Decision.value, heq] using htag

end MarketTagDecisionCompilerRAM
end FairDivision.FE.Hardness
