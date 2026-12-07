import ArithmeticPrograms.CircuitCompiler.AIGExpression

/-! Structural correctness, preserved addresses, and actual node counts for
the finite arithmetic-macro compiler. These proofs compose the existing Std
primitive semantics; they introduce no arithmetic or circuit oracle. -/

set_option autoImplicit false

namespace FairDivision.Optimization.AIGExpression

open Std.Sat AIGRawBuilder

variable {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}

theorem prefix_refl (aig : AIG α) : AIG.IsPrefix aig.decls aig.decls :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem Expr.reads_frame {s : «Sort»} (e : Expr w s) {old new : AIG α}
    (h : AIG.IsPrefix old.decls new.decls) (assign : α → Bool)
    (bits : Wire → Bool) (words : Word w → BitVec w)
    (he : e.Reads old assign bits words) : e.Reads new assign bits words := by
  induction e with
  | bit r => exact bit_frame h assign r _ he
  | word r => exact word_frame h assign r _ he
  | literal _ => trivial
  | not a ih => exact ih he
  | binary op a b iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | ite c a b ihc iha ihb => exact ⟨ihc he.1, iha he.2.1, ihb he.2.2⟩

theorem Expr.compile_prefix {s : «Sort»} (e : Expr w s) (aig : AIG α) :
    AIG.IsPrefix aig.decls (e.compile aig).2.decls := by
  induction e generalizing aig with
  | bit _ | word _ => exact prefix_refl aig
  | @literal s value => cases s <;> exact prefix_refl aig
  | not a ih => exact ih aig
  | binary op a b iha ihb =>
      let l := a.compile aig
      let r := b.compile l.2
      change AIG.IsPrefix aig.decls (op.compile l.1 r.1 r.2).2.decls
      exact prefix_trans (prefix_trans (iha aig) (ihb l.2))
        (op.«prefix» r.2 l.1 r.1)
  | ite c a b ihc iha ihb =>
      let c' := c.compile aig
      let a' := a.compile c'.2
      let b' := b.compile a'.2
      change AIG.IsPrefix aig.decls (select c'.1 a'.1 b'.1 b'.2).2.decls
      exact prefix_trans (prefix_trans (prefix_trans (ihc aig) (iha c'.2)) (ihb a'.2))
        (select_prefix b'.2 c'.1 a'.1 b'.1)

theorem Expr.compile_size {s : «Sort»} (e : Expr w s) (aig : AIG α) :
    (e.compile aig).2.decls.size ≤ aig.decls.size + primitiveBudget w * e.size := by
  induction e generalizing aig with
  | bit _ | word _ =>
      change aig.decls.size ≤ aig.decls.size + primitiveBudget w * 1
      omega
  | @literal s value => cases s <;> simp [Expr.compile, Expr.size, constant, wordConstant]
  | not a ih =>
      have ha := ih aig
      change (a.compile aig).2.decls.size ≤ _
      simp only [Expr.size]
      nlinarith
  | binary op a b iha ihb =>
      let l := a.compile aig
      let r := b.compile l.2
      have hl := iha aig
      have hr := ihb l.2
      have hout := op.size r.2 l.1 r.1
      change (op.compile l.1 r.1 r.2).2.decls.size ≤ _
      change l.2.decls.size ≤ _ at hl
      change r.2.decls.size ≤ _ at hr
      simp only [Expr.size]
      nlinarith
  | ite c a b ihc iha ihb =>
      let c' := c.compile aig
      let a' := a.compile c'.2
      let b' := b.compile a'.2
      have hc := ihc aig
      have ha := iha c'.2
      have hb := ihb a'.2
      have hout := select_size b'.2 c'.1 a'.1 b'.1
      change (select c'.1 a'.1 b'.1 b'.2).2.decls.size ≤ _
      change c'.2.decls.size ≤ _ at hc
      change a'.2.decls.size ≤ _ at ha
      change b'.2.decls.size ≤ _ at hb
      simp only [Expr.size]
      nlinarith

/-- Every output has exactly the typed expression's value, for any assignment
and any environment satisfying its atom occurrences. -/
theorem Expr.compile_correct {s : «Sort»} (e : Expr w s) (aig : AIG α)
    (assign : α → Bool) (bits : Wire → Bool) (words : Word w → BitVec w)
    (he : e.Reads aig assign bits words) :
    RepresentsValue s (e.compile aig).2 assign (e.compile aig).1 (e.eval bits words) := by
  induction e generalizing aig with
  | bit r => exact he
  | word r => exact he
  | @literal s value =>
      cases s
      · exact constant_correct aig assign value
      · exact wordConstant_correct aig assign value
  | not a ih =>
      change RepresentsBit (a.compile aig).2 assign
        ((a.compile aig).1.flip true) (!(a.eval bits words))
      exact negate_correct _ _ _ _ (ih aig he)
  | binary op a b iha ihb =>
      let l := a.compile aig
      let r := b.compile l.2
      have hl := iha aig he.1
      have hr := ihb l.2 (b.reads_frame (a.compile_prefix aig) assign bits words he.2)
      have hl' := represents_frame (b.compile_prefix l.2) assign l.1 (a.eval bits words) hl
      change RepresentsValue _ (op.compile l.1 r.1 r.2).2 assign
        (op.compile l.1 r.1 r.2).1 (op.eval (a.eval bits words) (b.eval bits words))
      exact op.correct r.2 assign l.1 r.1 _ _ hl' hr
  | ite c a b ihc iha ihb =>
      let c' := c.compile aig
      let a' := a.compile c'.2
      let b' := b.compile a'.2
      have hc := ihc aig he.1
      have ha := iha c'.2 (a.reads_frame (c.compile_prefix aig) assign bits words he.2.1)
      have hb := ihb a'.2 (b.reads_frame
        (prefix_trans (c.compile_prefix aig) (a.compile_prefix c'.2)) assign bits words he.2.2)
      have hc' := represents_frame
        (prefix_trans (a.compile_prefix c'.2) (b.compile_prefix a'.2)) assign c'.1 _ hc
      have ha' := represents_frame (b.compile_prefix a'.2) assign a'.1 _ ha
      change RepresentsValue _ (select c'.1 a'.1 b'.1 b'.2).2 assign
        (select c'.1 a'.1 b'.1 b'.2).1
        (_root_.cond (c.eval bits words : Bool) (a.eval bits words) (b.eval bits words))
      have hselect := select_correct b'.2 assign c'.1 a'.1 b'.1
        (c.eval bits words : Bool) (a.eval bits words) (b.eval bits words) hc' ha' hb
      cases hcondition : (c.eval bits words : Bool) <;>
        simpa [hcondition, _root_.cond] using hselect

end FairDivision.Optimization.AIGExpression
