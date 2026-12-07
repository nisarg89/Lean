import ArithmeticPrograms.CircuitCompiler.RationalAIGMacros

/-! Application-facing contracts for literal raw-fraction register macros.
Inputs are actual address registers and every output comes from the existing
expression compiler. Width assumptions are ordinary local arithmetic bounds,
which are discharged by the scoped program's raw-width recurrence. -/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGMacros

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction

variable {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}

def ValidFraction (aig : AIG α) (r : FractionRegister w) : Prop :=
  validWire aig r.negative ∧ validWord aig r.numerator ∧ validWord aig r.denominator

def FractionExpr.Valid (e : FractionExpr w) (aig : AIG α) : Prop :=
  e.negative.Valid aig ∧ e.numerator.Valid aig ∧ e.denominator.Valid aig

def FractionExpr.evalIn (e : FractionExpr w) (aig : AIG α)
    (assign : α → Bool) : WordFraction w :=
  e.eval (denoteWire aig assign) (wordValue aig assign)

theorem represented_valid (aig : AIG α) (assign : α → Bool)
    (r : FractionRegister w) (a : WordFraction w) (hr : RepresentsFraction aig assign r a) :
    ValidFraction aig r := ⟨hr.1.1, hr.2.1.1, hr.2.2.1⟩

theorem atom_valid (aig : AIG α) (r : FractionRegister w) (hr : ValidFraction aig r) :
    (FractionExpr.atom r).Valid aig := by
  refine ⟨⟨hr.1, rfl⟩, ⟨hr.2.1, ?_⟩, ⟨hr.2.2, ?_⟩⟩
  · intro i; exact (wordValue_bit _ _ _ i).symm
  · intro i; exact (wordValue_bit _ _ _ i).symm

theorem atom_eval (aig : AIG α) (assign : α → Bool)
    (r : FractionRegister w) (a : WordFraction w) (hr : RepresentsFraction aig assign r a) :
    (FractionExpr.atom r).evalIn aig assign = a := by
  cases a
  simp only [FractionExpr.evalIn, FractionExpr.eval, FractionExpr.atom, Expr.eval]
  congr 1
  · exact hr.1.2
  · exact wordValue_eq aig assign _ _ hr.2.1
  · exact wordValue_eq aig assign _ _ hr.2.2

theorem FractionExpr.valid_reads (e : FractionExpr w) (aig : AIG α)
    (assign : α → Bool) (he : e.Valid aig) :
    e.Reads aig assign (denoteWire aig assign) (wordValue aig assign) :=
  ⟨e.negative.valid_reads aig assign he.1, e.numerator.valid_reads aig assign he.2.1,
    e.denominator.valid_reads aig assign he.2.2⟩

theorem FractionExpr.compiled_eval (e : FractionExpr w) (aig : AIG α)
    (assign : α → Bool) (he : e.Valid aig) :
    RepresentsFraction (e.compile aig).2 assign (e.compile aig).1 (e.evalIn aig assign) :=
  e.compile_correct aig assign _ _ (e.valid_reads aig assign he)

/-- The validity proof is purely syntactic; no arithmetic semantics is used. -/
theorem literal_valid (a : WordFraction w) (aig : AIG α) :
    (FractionExpr.literal a).Valid aig := ⟨trivial, trivial, trivial⟩

theorem negate_valid (a : FractionExpr w) (aig : AIG α) (ha : a.Valid aig) :
    a.negate.Valid aig := ⟨ha.1, ha.2.1, ha.2.2⟩

theorem select_valid (c : Expr w .bit) (a b : FractionExpr w) (aig : AIG α)
    (hc : c.Valid aig) (ha : a.Valid aig) (hb : b.Valid aig) :
    (FractionExpr.select c a b).Valid aig :=
  ⟨⟨hc, ha.1, hb.1⟩, ⟨hc, ha.2.1, hb.2.1⟩, ⟨hc, ha.2.2, hb.2.2⟩⟩

theorem ofBool_valid (c : Expr w .bit) (aig : AIG α) (hc : c.Valid aig) :
    (FractionExpr.ofBool c).Valid aig := ⟨trivial, ⟨hc, trivial, trivial⟩, trivial⟩

theorem truth_valid (a : FractionExpr w) (aig : AIG α) (ha : a.Valid aig) :
    a.truth.Valid aig := ⟨ha.2.1, trivial⟩

theorem add_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.add b).Valid aig := by
  rcases ha with ⟨has, han, had⟩
  rcases hb with ⟨hbs, hbn, hbd⟩
  simp only [FractionExpr.add, FractionExpr.Valid, Expr.Valid, Expr.Reads]
  tauto

theorem sub_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.sub b).Valid aig :=
  add_valid a b.negate aig ha (negate_valid b aig hb)

theorem mul_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.mul b).Valid aig :=
  ⟨⟨ha.1, hb.1⟩, ⟨ha.2.1, hb.2.1⟩, ⟨ha.2.2, hb.2.2⟩⟩

theorem div_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.div b).Valid aig := by
  apply select_valid _ _ _ aig
  · exact ⟨hb.2.1, trivial⟩
  · exact literal_valid _ aig
  · exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2.1, hb.2.2⟩, ⟨ha.2.2, hb.2.1⟩⟩

theorem leq_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.leq b).Valid aig := by
  rcases ha with ⟨has, han, had⟩
  rcases hb with ⟨hbs, hbn, hbd⟩
  simp only [FractionExpr.leq, Expr.Valid, Expr.Reads]
  tauto

theorem less_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.less b).Valid aig := by
  rcases ha with ⟨has, han, had⟩
  rcases hb with ⟨hbs, hbn, hbd⟩
  simp only [FractionExpr.less, Expr.Valid, Expr.Reads]
  tauto

theorem equal_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.equal b).Valid aig :=
  ⟨leq_valid a b aig ha hb, leq_valid b a aig hb ha⟩

theorem maximum_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.maximum b).Valid aig :=
  select_valid _ _ _ aig (leq_valid a b aig ha hb) hb ha

theorem minimum_valid (a b : FractionExpr w) (aig : AIG α)
    (ha : a.Valid aig) (hb : b.Valid aig) : (a.minimum b).Valid aig :=
  select_valid _ _ _ aig (leq_valid a b aig ha hb) ha hb

end FairDivision.Optimization.RationalAIGMacros
