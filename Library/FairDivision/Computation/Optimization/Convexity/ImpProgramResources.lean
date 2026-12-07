import Lax109476Proofs.RamAutomaticLayout
import Mathlib.Tactic

/-!
# Quantitative syntax resources of the actual IMP compiler

Literal magnitudes, syntax length and execution length are different
resources. In particular, replacing a literal by the number of agents
changes neither an automatic layout nor the compiled instruction count.
The lemmas below refer to the actual compiler used by the certificate.
Jump labels are excluded from `dataArgument`: they stay in finite control
and the stack interpreter's `instrArgument` excludes them as well.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.ImpProgramResources

open Lax808846Proofs.Imp Lax808846Proofs.Compile
open Lax109476Proofs.RamAutomaticLayout

namespace Expr

def weight : Lax808846Proofs.Imp.Expr → ℕ
  | .lit _ | .var _ => 1
  | .get _ i => weight i + 1
  | .bin _ e f => weight e + weight f + 1

def literalBound : Lax808846Proofs.Imp.Expr → ℕ
  | .lit n => n
  | .var _ => 0
  | .get _ i => literalBound i
  | .bin _ e f => max (literalBound e) (literalBound f)

/-- The source template retains names and operations, erasing only values
embedded in literal expressions. -/
def template : Lax808846Proofs.Imp.Expr → Lax808846Proofs.Imp.Expr
  | .lit _ => .lit 0
  | .var x => .var x
  | .get a i => .get a (template i)
  | .bin op e f => .bin op (template e) (template f)

@[simp] theorem template_idempotent (e : Lax808846Proofs.Imp.Expr) :
    template (template e) = template e := by
  induction e <;> simp_all [template]

@[simp] theorem weight_positive (e : Lax808846Proofs.Imp.Expr) : 0 < weight e := by
  induction e <;> simp_all [weight] <;> omega

@[simp] theorem weight_template (e : Lax808846Proofs.Imp.Expr) :
    weight (template e) = weight e := by
  induction e <;> simp_all [weight, template]

@[simp] theorem size_template (e : Lax808846Proofs.Imp.Expr) :
    (template e).size = e.size := by
  induction e <;> simp_all [template, Lax808846Proofs.Imp.Expr.size]

@[simp] theorem names_template (e : Lax808846Proofs.Imp.Expr) :
    expressionNames (template e) = expressionNames e := by
  induction e <;> simp_all [template, expressionNames]

@[simp] theorem esize_template (L : Layout) (e : Lax808846Proofs.Imp.Expr) :
    esize L (template e) = esize L e := by
  induction e <;> simp_all [template, esize]

theorem size_le_weight (e : Lax808846Proofs.Imp.Expr) : e.size ≤ weight e := by
  induction e <;> simp_all [weight, Lax808846Proofs.Imp.Expr.size] <;> omega

theorem names_le_weight (e : Lax808846Proofs.Imp.Expr) :
    (expressionNames e).1.length + (expressionNames e).2.length ≤ weight e := by
  induction e <;> simp_all [expressionNames, weight, List.length_append] <;> omega

theorem esize_le_weight (L : Layout) (e : Lax808846Proofs.Imp.Expr) :
    esize L e ≤ 6 * weight e := by
  induction e with
  | lit n => simp [esize, weight]
  | var x => simp [esize, weight]
  | get a i ih => simp only [esize, Layout.idxLen, weight]; omega
  | bin op e f ihe ihf =>
      have hOp := binLen_le_four op
      simp only [esize, weight]
      omega

end Expr

namespace Cond

def weight (b : Lax808846Proofs.Imp.Cond) := Expr.weight (condExpr b)
def literalBound (b : Lax808846Proofs.Imp.Cond) := Expr.literalBound (condExpr b)

def template : Lax808846Proofs.Imp.Cond → Lax808846Proofs.Imp.Cond
  | .eq e f => .eq (Expr.template e) (Expr.template f)
  | .lt e f => .lt (Expr.template e) (Expr.template f)

/-- The condition compiler contributes the same fixed literals in every
member of a source family, including the literal one used for `<`. -/
@[simp] theorem template_condExpr (b : Lax808846Proofs.Imp.Cond) :
    Expr.template (condExpr (template b)) = Expr.template (condExpr b) := by
  cases b <;> simp [template, condExpr, Expr.template]

@[simp] theorem weight_template (b : Lax808846Proofs.Imp.Cond) :
    weight (template b) = weight b := by
  cases b <;> simp [weight, template, condExpr, Expr.weight]

@[simp] theorem names_template (b : Lax808846Proofs.Imp.Cond) :
    conditionNames (template b) = conditionNames b := by
  cases b <;> simp [conditionNames, template, condExpr, expressionNames]

@[simp] theorem size_template (b : Lax808846Proofs.Imp.Cond) :
    (condExpr (template b)).size = (condExpr b).size := by
  cases b <;> simp [template, condExpr, Lax808846Proofs.Imp.Expr.size]

@[simp] theorem bsize_template (L : Layout) (b : Lax808846Proofs.Imp.Cond) :
    bsize L (template b) = bsize L b := by
  cases b <;> simp [template, bsize, condExpr, esize]

end Cond

namespace Com

def weight : Lax808846Proofs.Imp.Com → ℕ
  | .skip | .read _ => 1
  | .assign _ e | .write e => Expr.weight e + 1
  | .store _ i e => Expr.weight i + Expr.weight e + 1
  | .seq c d => weight c + weight d + 1
  | .ite b c d => Cond.weight b + weight c + weight d + 1
  | .while b c => Cond.weight b + weight c + 1

def literalBound : Lax808846Proofs.Imp.Com → ℕ
  | .skip | .read _ => 0
  | .assign _ e | .write e => Expr.literalBound e
  | .store _ i e => max (Expr.literalBound i) (Expr.literalBound e)
  | .seq c d => max (literalBound c) (literalBound d)
  | .ite b c d => max (Cond.literalBound b) (max (literalBound c) (literalBound d))
  | .while b c => max (Cond.literalBound b) (literalBound c)

def template : Lax808846Proofs.Imp.Com → Lax808846Proofs.Imp.Com
  | .skip => .skip
  | .assign x e => .assign x (Expr.template e)
  | .store a i e => .store a (Expr.template i) (Expr.template e)
  | .seq c d => .seq (template c) (template d)
  | .ite b c d => .ite (Cond.template b) (template c) (template d)
  | .while b c => .while (Cond.template b) (template c)
  | .read x => .read x
  | .write e => .write (Expr.template e)

@[simp] theorem weight_positive (c : Lax808846Proofs.Imp.Com) : 0 < weight c := by
  induction c <;> simp_all [weight] <;> omega

@[simp] theorem weight_template (c : Lax808846Proofs.Imp.Com) :
    weight (template c) = weight c := by
  induction c <;> simp_all [template, weight]

@[simp] theorem names_template (c : Lax808846Proofs.Imp.Com) :
    commandNames (template c) = commandNames c := by
  induction c <;> simp_all [template, commandNames]

@[simp] theorem depth_template (c : Lax808846Proofs.Imp.Com) :
    commandDepth (template c) = commandDepth c := by
  induction c <;> simp_all [template, commandDepth]

@[simp] theorem layout_template (c : Lax808846Proofs.Imp.Com) :
    layout (template c) = layout c := by simp [layout]

@[simp] theorem size_template (L : Layout) (c : Lax808846Proofs.Imp.Com) :
    size L (template c) = size L c := by
  induction c <;> simp_all [template, size]

theorem names_le_weight (c : Lax808846Proofs.Imp.Com) :
    (commandNames c).1.length + (commandNames c).2.length ≤ weight c := by
  induction c with
  | skip => simp [commandNames, weight]
  | read x => simp [commandNames, weight]
  | assign x e =>
      have h := Expr.names_le_weight e
      simp only [commandNames, List.length_cons, weight]
      omega
  | store a i e =>
      have hi := Expr.names_le_weight i
      have he := Expr.names_le_weight e
      simp only [commandNames, List.length_cons, List.length_append, weight]
      omega
  | seq c d hc hd =>
      simp only [commandNames, List.length_append, weight]
      omega
  | ite b c d hc hd =>
      have hb := Expr.names_le_weight (condExpr b)
      simp only [commandNames, conditionNames, List.length_append, weight, Cond.weight]
      omega
  | «while» b c hc =>
      have hb := Expr.names_le_weight (condExpr b)
      simp only [commandNames, conditionNames, List.length_append, weight, Cond.weight]
      omega
  | write e =>
      exact (Expr.names_le_weight e).trans (by simp [weight])

theorem depth_le_weight (c : Lax808846Proofs.Imp.Com) : commandDepth c ≤ weight c + 1 := by
  induction c with
  | skip => simp [commandDepth, weight]
  | read x => simp [commandDepth, weight]
  | assign x e =>
      have he := Expr.size_le_weight e
      simp only [commandDepth, weight]
      omega
  | store a i e =>
      have hi := Expr.size_le_weight i
      have he := Expr.size_le_weight e
      simp only [commandDepth, weight]
      omega
  | seq c d hc hd => simp only [commandDepth, weight]; omega
  | ite b c d hc hd =>
      have hb := Expr.size_le_weight (condExpr b)
      simp only [commandDepth, weight, Cond.weight]
      have hbc := Expr.weight_positive (condExpr b)
      have hp := weight_positive c
      have hq := weight_positive d
      omega
  | «while» b c hc =>
      have hb := Expr.size_le_weight (condExpr b)
      have hp := weight_positive c
      have hbc := Expr.weight_positive (condExpr b)
      simp only [commandDepth, weight, Cond.weight]
      omega
  | write e =>
      have he := Expr.size_le_weight e
      simp only [commandDepth, weight]
      omega

theorem size_le_weight (L : Layout) (c : Lax808846Proofs.Imp.Com) :
    size L c ≤ 6 * weight c := by
  induction c with
  | skip => simp [size, weight]
  | read x => simp [size, weight]
  | assign x e =>
      have h := Expr.esize_le_weight L e
      simp only [size, weight]
      omega
  | store a i e =>
      have hi := Expr.esize_le_weight L i
      have he := Expr.esize_le_weight L e
      simp only [size, weight, Layout.idxLen]
      omega
  | seq c d hc hd => simp only [size, weight]; omega
  | ite b c d hc hd =>
      have hb := Expr.esize_le_weight L (condExpr b)
      simp only [size, weight, bsize, Cond.weight]
      omega
  | «while» b c hc =>
      have hb := Expr.esize_le_weight L (condExpr b)
      simp only [size, weight, bsize, Cond.weight]
      omega
  | write e =>
      have h := Expr.esize_le_weight L e
      simp only [size, weight]
      omega

end Com

/-- All static data-memory addresses and stride literals of a layout are
at most this number. No assumptions about deduplicating names are needed. -/
def layoutMagnitude (L : Layout) := L.temps + 2 + L.scalars.length + L.arrays.length

private theorem idxOf_le_length (x : String) (xs : List String) : xs.idxOf x ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      by_cases h : y = x
      · subst y; simp
      · simp [List.idxOf_cons, h, Ne.symm h]
        omega

theorem varAddr_le_layoutMagnitude (L : Layout) (x : String) :
    L.varAddr x ≤ layoutMagnitude L := by
  have h := idxOf_le_length x L.scalars
  simp only [Layout.varAddr, layoutMagnitude]
  omega

theorem arrBase_le_layoutMagnitude (L : Layout) (a : String) :
    L.arrBase a ≤ layoutMagnitude L := by
  have h := idxOf_le_length a L.arrays
  simp only [Layout.arrBase, layoutMagnitude]
  omega

theorem automatic_layoutMagnitude (c : Lax808846Proofs.Imp.Com) :
    layoutMagnitude (layout c) ≤ 2 * Com.weight c + 5 := by
  have hd := Com.depth_le_weight c
  have hn := Com.names_le_weight c
  simp only [layoutMagnitude, layout]
  omega

theorem automatic_layoutAllowance (c : Lax808846Proofs.Imp.Com) :
    Lax109476Proofs.RamTransfer.layoutAllowance (layout c) ≤ 2 * Com.weight c + 6 := by
  have h := automatic_layoutMagnitude c
  simp only [Lax109476Proofs.RamTransfer.layoutAllowance, layoutMagnitude] at *
  omega

/-- Numerical data embedded in one current-RAM instruction. Program labels
are excluded because the actual microcode interpreter excludes them too. -/
def dataArgument : Lax808846.Ram.Instr → ℕ
  | .set a n => max a n
  | .load a b | .store a b | .not a b | .inputLoad a b => max a b
  | .add a b c | .sub a b c | .mul a b c | .div a b c
  | .and a b c | .shiftl a b c => max a (max b c)
  | .jzero a _ | .inputLength a | .read a | .write a => a
  | .jump _ | .jeof _ | .halt => 0

def ArgumentsFit (K : ℕ) (p : Lax808846.Ram.Program) : Prop :=
  ∀ i ∈ p, dataArgument i ≤ K

@[simp] theorem argumentsFit_append (K : ℕ) (p q : Lax808846.Ram.Program) :
    ArgumentsFit K (p ++ q) ↔ ArgumentsFit K p ∧ ArgumentsFit K q := by
  simp only [ArgumentsFit, List.mem_append, or_imp, forall_and]

private theorem binCode_arguments (op : Bop) (d K : ℕ) (hd : d + 3 ≤ K) :
    ArgumentsFit K (binCode op d) := by
  cases op <;> simp [ArgumentsFit, binCode, dataArgument] <;> omega

private theorem idxCode_arguments (L : Layout) (a : String) (d K : ℕ)
    (hL : layoutMagnitude L ≤ K) (hd : d + 1 ≤ K) :
    ArgumentsFit K (L.idxCode a d) := by
  have ha := arrBase_le_layoutMagnitude L a
  have hStride : L.arrays.length ≤ K := by dsimp [layoutMagnitude] at hL; omega
  simp [ArgumentsFit, Layout.idxCode, dataArgument]
  omega

/-- Direct induction on the real expression compiler. The temporary bound
is syntax dependent and the literal bound is numerical; neither is charged
as an input iteration count. -/
theorem compileExpr_arguments (L : Layout) (e : Lax808846Proofs.Imp.Expr) (d K : ℕ)
    (hLiteral : Expr.literalBound e ≤ K) (hLayout : layoutMagnitude L ≤ K)
    (hDepth : d + Expr.weight e + 3 ≤ K) :
    ArgumentsFit K (compileExpr L e d) := by
  induction e generalizing d with
  | lit n =>
      simp only [Expr.literalBound] at hLiteral
      simp [compileExpr, ArgumentsFit, dataArgument]
      simp only [Expr.weight] at hDepth
      omega
  | var x =>
      have hx := varAddr_le_layoutMagnitude L x
      simp [compileExpr, ArgumentsFit, dataArgument]
      simp only [Expr.weight] at hDepth
      omega
  | get a i ih =>
      have hi := ih d (by simpa [Expr.literalBound] using hLiteral)
        (by simp only [Expr.weight] at hDepth; omega)
      have hIndex := idxCode_arguments L a d K hLayout (by
        simp only [Expr.weight] at hDepth; omega)
      simp only [compileExpr, argumentsFit_append]
      refine ⟨⟨hi, hIndex⟩, ?_⟩
      simp [ArgumentsFit, dataArgument]
      simp only [Expr.weight] at hDepth
      omega
  | bin op e f ihe ihf =>
      have he := ihe (d + 1) (by simp only [Expr.literalBound] at hLiteral; omega)
        (by simp only [Expr.weight] at hDepth; omega)
      have hf := ihf d (by simp only [Expr.literalBound] at hLiteral; omega)
        (by simp only [Expr.weight] at hDepth; omega)
      have hOp := binCode_arguments op d K (by simp only [Expr.weight] at hDepth; omega)
      simpa only [compileExpr, argumentsFit_append] using And.intro (And.intro hf he) hOp

/-- All current-RAM data operands generated from a command fit the maximum
of its literal, layout and syntactic temporary rulers. The starting program
address affects jumps only and does not enter this estimate. -/
theorem compile_arguments (L : Layout) (c : Lax808846Proofs.Imp.Com) (a K : ℕ)
    (hLiteral : Com.literalBound c ≤ K) (hLayout : layoutMagnitude L ≤ K)
    (hWeight : Com.weight c + 5 ≤ K) : ArgumentsFit K (compile L c a) := by
  induction c generalizing a with
  | skip => simp [compile, ArgumentsFit]
  | read x =>
      have h := varAddr_le_layoutMagnitude L x
      simp [compile, ArgumentsFit, dataArgument]
      omega
  | assign x e =>
      have he := compileExpr_arguments L e 0 K hLiteral hLayout (by
        simp only [Com.weight] at hWeight; omega)
      have hx := varAddr_le_layoutMagnitude L x
      simp only [compile, argumentsFit_append]
      refine ⟨he, ?_⟩
      simp [ArgumentsFit, dataArgument]
      have hp := Com.weight_positive (.assign x e)
      omega
  | store b i e =>
      have hi := compileExpr_arguments L i 0 K
        (by simp only [Com.literalBound] at hLiteral; omega) hLayout
        (by simp only [Com.weight] at hWeight; omega)
      have he := compileExpr_arguments L e 1 K
        (by simp only [Com.literalBound] at hLiteral; omega) hLayout
        (by simp only [Com.weight] at hWeight; omega)
      have hIndex := idxCode_arguments L b 0 K hLayout (by omega)
      simp only [compile, argumentsFit_append]
      refine ⟨⟨⟨hi, hIndex⟩, he⟩, ?_⟩
      simp [ArgumentsFit, dataArgument]
      omega
  | seq c d hc hd =>
      apply (argumentsFit_append K _ _).mpr
      constructor
      · exact hc a (by simp only [Com.literalBound] at hLiteral; omega)
          (by simp only [Com.weight] at hWeight; omega)
      · exact hd _ (by simp only [Com.literalBound] at hLiteral; omega)
          (by simp only [Com.weight] at hWeight; omega)
  | ite b c d hc hd =>
      have hb := compileExpr_arguments L (condExpr b) 0 K
        (by simp only [Com.literalBound, Cond.literalBound] at hLiteral; omega) hLayout
        (by simp only [Com.weight, Cond.weight] at hWeight; omega)
      have hp := hc (a + bsize L b + 1 + size L d + 1)
        (by simp only [Com.literalBound] at hLiteral; omega)
        (by simp only [Com.weight] at hWeight; omega)
      have hq := hd (a + bsize L b + 1)
        (by simp only [Com.literalBound] at hLiteral; omega)
        (by simp only [Com.weight] at hWeight; omega)
      simp only [compile, compileCond, argumentsFit_append]
      refine ⟨⟨⟨⟨hb, ?_⟩, hq⟩, ?_⟩, hp⟩
      all_goals simp [ArgumentsFit, dataArgument]
  | «while» b c hc =>
      have hb := compileExpr_arguments L (condExpr b) 0 K
        (by simp only [Com.literalBound, Cond.literalBound] at hLiteral; omega) hLayout
        (by simp only [Com.weight, Cond.weight] at hWeight; omega)
      have hp := hc (a + bsize L b + 2)
        (by simp only [Com.literalBound] at hLiteral; omega)
        (by simp only [Com.weight] at hWeight; omega)
      simp only [compile, compileCond, argumentsFit_append]
      refine ⟨⟨⟨hb, ?_⟩, hp⟩, ?_⟩
      all_goals simp [ArgumentsFit, dataArgument]
  | write e =>
      have he := compileExpr_arguments L e 0 K hLiteral hLayout (by
        simp only [Com.weight] at hWeight; omega)
      exact (argumentsFit_append K _ _).mpr ⟨he, by simp [ArgumentsFit, dataArgument]⟩

/-- Explicit source metadata bound for the complete actual current-RAM
program, including its final halt instruction. -/
theorem compileProgram_resources (c : Lax808846Proofs.Imp.Com) :
    let L := layout c
    (compileProgram L c).length ≤ 6 * Com.weight c + 1 ∧
      ArgumentsFit (Com.literalBound c + 3 * Com.weight c + 10) (compileProgram L c) ∧
      Lax109476Proofs.RamTransfer.layoutAllowance L ≤ 2 * Com.weight c + 6 := by
  dsimp
  refine ⟨?_, ?_, automatic_layoutAllowance c⟩
  · simpa [compileProgram] using Nat.add_le_add_right (Com.size_le_weight (layout c) c) 1
  · apply (argumentsFit_append (Com.literalBound c + 3 * Com.weight c + 10) _ _).mpr
    constructor
    · apply compile_arguments
      · omega
      · have h := automatic_layoutMagnitude c; omega
      · omega
    · simp [ArgumentsFit, dataArgument]

/-- Literal parameter changes preserve both the actual layout and the
compiled instruction count, provided the operations and names are the same. -/
theorem template_resources {c d : Lax808846Proofs.Imp.Com}
    (h : Com.template c = Com.template d) :
    layout c = layout d ∧ Com.weight c = Com.weight d ∧
      (compileProgram (layout c) c).length = (compileProgram (layout d) d).length := by
  have hLayout : layout c = layout d := by
    calc
      layout c = layout (Com.template c) := (Com.layout_template c).symm
      _ = layout (Com.template d) := congrArg layout h
      _ = layout d := Com.layout_template d
  have hWeight : Com.weight c = Com.weight d := by
    calc
      Com.weight c = Com.weight (Com.template c) := (Com.weight_template c).symm
      _ = Com.weight (Com.template d) := congrArg Com.weight h
      _ = Com.weight d := Com.weight_template d
  refine ⟨hLayout, hWeight, ?_⟩
  simp only [compileProgram, List.length_append, List.length_singleton, compile_length]
  rw [hLayout]
  congr 1
  calc
    size (layout d) c = size (layout d) (Com.template c) := (Com.size_template _ c).symm
    _ = size (layout d) (Com.template d) := congrArg (size (layout d)) h
    _ = size (layout d) d := Com.size_template _ d

end FairDivision.Optimization.ImpProgramResources
