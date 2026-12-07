import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerDirectFairness
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerRationalFlagTM2
import ArithmeticPrograms.Machines.NaturalWordFrameTM2
import ArithmeticPrograms.Machines.LaxFiniteSubstitution

/-!
# Actual direct fairness witness comparison machine

The source writes one literal zero followed by exactly four instructions
per item: its real valuation literal, a coefficient in [-3,3], their product,
and the running addition. Invalid membership/optional-swap choices emit the
single false literal -1. The shared exact rational evaluator and sign reader
supply the actual comparison bit. This is not a residual sufficient test.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerDirectFairnessScalarTM2

open FairDivision.Optimization FiniteTM2 RationalPostorderExpressions
open SpernerDirectFairness Lax759944.BinaryWordEncoding Lax109476.RationalEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Polynomial

private def seqs : List Com → Com :=List.foldr Com.seq .skip
private def V(s:String):Lax808846Proofs.Imp.Expr:=.var ("direct."++s)
private def A(s:String)(e:Lax808846Proofs.Imp.Expr):Com:=.assign ("direct."++s) e
private def C (n:ℕ):Lax808846Proofs.Imp.Expr:=.lit n
private def cell(e:Lax808846Proofs.Imp.Expr):Lax808846Proofs.Imp.Expr:=.get "direct.source" e
private def emit(xs:List Lax808846Proofs.Imp.Expr):Com:=seqs (xs.map Com.write)
private def smallLiteral(sign magnitude:ℕ):Com:=emit [C 0,C 0,C 0,C sign,C magnitude,C 1]
private def instruction(tag:ℕ)(left right:Lax808846Proofs.Imp.Expr):Com:=emit [C tag,left,right,C 0,C 0,C 1]

private def checkChoice(choice agent:String):Com:=.ite (.eq (V choice) (C 0)) .skip
  (.ite (.eq (cell (.add (V "owners") (.sub (V choice) (C 1)))) (V agent)) .skip (A "valid" (C 0)))

def prepare:Com:=seqs [A "mode" (cell (C 0)),A "i" (cell (C 1)),A "j" (cell (C 2)),
  A "h" (cell (C 3)),A "g" (cell (C 4)),A "n" (cell (C 5)),A "m" (cell (C 6)),
  A "owners" (.add (C 7) (.mul (C 3) (.mul (V "n") (V "m")))),
  A "valid" (C 1),checkChoice "h" "i",checkChoice "g" "j",
  .ite (.eq (V "mode") (C 0)) (A "factor" (C 1))
    (seqs [A "factor" (C 2),
      .ite (.eq (V "h") (C 0))
        (.ite (.eq (V "g") (C 0)) .skip (A "valid" (C 0)))
        (.ite (.eq (V "g") (C 0)) (A "valid" (C 0)) .skip)])]

private def valuationLiteral:Com:=
  .seq (A "valuation" (.add (C 7) (.mul (C 3) (.add (.mul (V "m") (V "i")) (V "t")))))
    (emit [C 0,C 0,C 0,cell (V "valuation"),cell (.add (V "valuation") (C 1)),
      cell (.add (V "valuation") (C 2))])

private def coefficientLiteral:Com:=seqs [
  .ite (.eq (cell (.add (V "owners") (V "t"))) (V "i")) (A "positive" (C 1)) (A "positive" (C 0)),
  .ite (.eq (cell (.add (V "owners") (V "t"))) (V "j")) (A "negative" (C 1)) (A "negative" (C 0)),
  .ite (.eq (V "g") (.add (V "t") (C 1))) (A "positive" (.add (V "positive") (V "factor"))) .skip,
  .ite (.eq (V "h") (.add (V "t") (C 1))) (A "negative" (.add (V "negative") (V "factor"))) .skip,
  emit [C 0,C 0,C 0],
  .ite (.lt (V "positive") (V "negative"))
    (emit [C 1,.sub (V "negative") (V "positive"),C 1])
    (emit [C 0,.sub (V "positive") (V "negative"),C 1])]

private def term:Com:=seqs [valuationLiteral,coefficientLiteral,
  instruction 5 (.add (.mul (C 4) (V "t")) (C 1)) (.add (.mul (C 4) (V "t")) (C 2)),
  instruction 3 (.mul (C 4) (V "t")) (.add (.mul (C 4) (V "t")) (C 3)),
  A "t" (.add (V "t") (C 1))]

def program:Com:=seqs [CandidateFrameSliceRAM.loadFrame "direct.source",prepare,
  .ite (.eq (V "valid") (C 1))
    (seqs [emit [C 0,.add (C 1) (.mul (C 4) (V "m"))],smallLiteral 0 0,A "t" (C 0),
      .while (.lt (V "t") (V "m")) term])
    (seqs [emit [C 0,C 1],smallLiteral 1 1])]

private def extent(a:Case)(name:String):ℕ:=if name="direct.source" then (caseWords a).length else 0

noncomputable def exponent:Polynomial ℕ:=Polynomial.C 10000*(X+1)^4

noncomputable def instructions:Polynomial ℕ:=Polynomial.C 100000*(X+1)^4

private def «prefix»(a:Case)(k:ℕ):RationalPostorderExpressions.Expr:=
  ((List.ofFn fun item:Fin a.data.m=>Expr.mul (.literal (a.data.values a.left item))
    (.literal (coefficient a.data a.mode a.left a.right a.own a.target item))).take k).foldl Expr.add (.literal 0)

private theorem prefix_size(a:Case)(k:ℕ)(hk:k≤a.data.m):(«prefix» a k).size=1+4*k:=by
  let terms := List.ofFn fun item : Fin a.data.m =>
    RationalPostorderExpressions.Expr.mul (.literal (a.data.values a.left item))
      (.literal (coefficient a.data a.mode a.left a.right a.own a.target item))
  have hTermsLength : terms.length = a.data.m := by simp [terms]
  have hFold : ∀ (xs : List RationalPostorderExpressions.Expr)
      (hxs : ∀ e ∈ xs, e.size = 3) (initial : RationalPostorderExpressions.Expr),
      (xs.foldl RationalPostorderExpressions.Expr.add initial).size = initial.size + 4 * xs.length := by
    intro xs
    induction xs with
    | nil => intro hxs initial; simp
    | cons e es ih =>
        intro hxs initial
        rw [List.foldl_cons, ih (by intro x hx; exact hxs x (by simp [hx]))]
        have he := hxs e (by simp)
        simp only [RationalPostorderExpressions.Expr.size, List.length_cons]
        omega
  change ((terms.take k).foldl RationalPostorderExpressions.Expr.add (.literal 0)).size = _
  rw [hFold (terms.take k) (by
    intro e he
    have he' : e ∈ terms := List.mem_of_mem_take he
    obtain ⟨item, rfl⟩ := List.mem_ofFn.mp he'
    simp only [RationalPostorderExpressions.Expr.size])]
  simp only [RationalPostorderExpressions.Expr.size, List.length_take, hTermsLength,
    Nat.min_eq_left hk]

private theorem prefix_succ(a:Case)(k:Fin a.data.m):
    «prefix» a (k.val+1)=.add («prefix» a k.val)
      (.mul (.literal (a.data.values a.left k))
        (.literal (coefficient a.data a.mode a.left a.right a.own a.target k))):=by
  let terms := List.ofFn fun item : Fin a.data.m =>
    RationalPostorderExpressions.Expr.mul (.literal (a.data.values a.left item))
      (.literal (coefficient a.data a.mode a.left a.right a.own a.target item))
  have hk : k.val < terms.length := by simpa [terms] using k.isLt
  change ((terms.take (k.val+1)).foldl RationalPostorderExpressions.Expr.add (.literal 0)) = _
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have hItem : terms[k.val] =
      RationalPostorderExpressions.Expr.mul (.literal (a.data.values a.left k))
        (.literal (coefficient a.data a.mode a.left a.right a.own a.target k)) := by
    simp [terms]
  rw [hItem] <;> rfl

/-- Source-level coefficient words are exactly the canonical triple of the
literal integer coefficient, including the sign of zero. -/
private theorem coefficient_fields(a:Case)(g:Fin a.data.m):
    let f:ℕ:=if a.mode.val=0 then 1 else 2
    let p:ℕ:=(if a.data.allocation g=a.left then 1 else 0)+(if a.target.val=g.val+1 then f else 0)
    let n:ℕ:=(if a.data.allocation g=a.right then 1 else 0)+(if a.own.val=g.val+1 then f else 0)
    encodeRational (coefficient a.data a.mode a.left a.right a.own a.target g)=
      [if p<n then 1 else 0,if p<n then n-p else p-n,1] := by
  simp only [coefficient]
  split_ifs <;> norm_num [encodeRational] <;> omega

-- Isolate the literal writer's tiny arithmetic context from the enclosing
-- preparation, ownership and mode proofs; keep the existing one-million
-- heartbeat ceiling separately for this logical block.
set_option maxHeartbeats 1000000 in
private theorem valuationLiteral_spec_of_fields
    (B m i t : ℕ) (q : ℚ) (σ : Env)
    (hm : σ.vars "direct.m" = m) (hi : σ.vars "direct.i" = i)
    (ht : σ.vars "direct.t" = t)
    (hmB : m < B) (hiB : i < B) (htB : t < B)
    (hEndB : 7+3*(m*i+t)+3 < B)
    (hEnd : 7+3*(m*i+t)+3 ≤ (σ.arrs "direct.source").length)
    (hFields : ∀ j : Fin 3,
      (σ.arrs "direct.source").getD (7+3*(m*i+t)+j.val) 0 =
        (encodeRational q).getD j.val 0)
    (hWords : ∀ j : Fin 3, (encodeRational q).getD j.val 0 < B) :
    Spec B (fun υ => υ = σ) valuationLiteral
      (fun _ τ => τ.out = σ.out ++ (Instruction.literal q).words) 30 := by
  have h0 : (σ.arrs "direct.source").getD (7+3*(m*i+t)) 0 =
      (encodeRational q).getD 0 0 := by
    simpa only [Nat.add_zero] using hFields ⟨0,by decide⟩
  have h1 := hFields ⟨1,by decide⟩
  have h2 := hFields ⟨2,by decide⟩
  have h0Opt : ((σ.arrs "direct.source")[7+3*(m*i+t)]?).getD 0 =
      (encodeRational q).getD 0 0 := by
    simpa only [List.getD_eq_getElem?_getD] using h0
  have h1Opt : ((σ.arrs "direct.source")[7+3*(m*i+t)+1]?).getD 0 =
      (encodeRational q).getD 1 0 := by
    simpa only [List.getD_eq_getElem?_getD] using h1
  have h2Opt : ((σ.arrs "direct.source")[7+3*(m*i+t)+2]?).getD 0 =
      (encodeRational q).getD 2 0 := by
    simpa only [List.getD_eq_getElem?_getD] using h2
  have hb0 := hWords ⟨0,by decide⟩
  have hb1 := hWords ⟨1,by decide⟩
  have hb2 := hWords ⟨2,by decide⟩
  simp only [encodeRational, List.getD_cons_zero, List.getD_cons_succ]
    at hb0 hb1 hb2
  have hSignFlag : (if q < 0 then 1 else 0 : ℕ) < B := by
    split_ifs <;> omega
  intro υ hυ
  subst υ
  unfold valuationLiteral emit seqs V A C cell
  run_vcg
  all_goals simp (config := { failIfUnchanged := false })
    [Env.setVar,hm,hi,ht,h0,h1,h2,h0Opt,h1Opt,h2Opt,
      Instruction.words,encodeRational,List.append_assoc]
  all_goals first | omega | nlinarith

-- Literal prefix and suffix of coefficientLiteral, with no added skip in
-- the prefix. Their SeqSplit proof below certifies the unchanged command AST.
private def coefficientPrefix : Com :=
  [.ite (.eq (cell (.add (V "owners") (V "t"))) (V "i")) (A "positive" (C 1)) (A "positive" (C 0)),
   .ite (.eq (cell (.add (V "owners") (V "t"))) (V "j")) (A "negative" (C 1)) (A "negative" (C 0)),
   .ite (.eq (V "g") (.add (V "t") (C 1))) (A "positive" (.add (V "positive") (V "factor"))) .skip].foldr Com.seq
    (.ite (.eq (V "h") (.add (V "t") (C 1)))
      (A "negative" (.add (V "negative") (V "factor"))) .skip)

private def coefficientFinish : Com := seqs [emit [C 0,C 0,C 0],
  .ite (.lt (V "positive") (V "negative"))
    (emit [C 1,.sub (V "negative") (V "positive"),C 1])
    (emit [C 0,.sub (V "positive") (V "negative"),C 1])]

-- Only two natural registers occur in this writer; the source-selection
-- contracts and their intermediate states do not enter its VCG context.
set_option maxHeartbeats 1000000 in
private theorem coefficientFinish_spec (B P N : ℕ)
    (h1 : 1 < B) (hP : P < B) (hN : N < B) :
    Spec B (fun σ => σ.vars "direct.positive" = P ∧ σ.vars "direct.negative" = N)
      coefficientFinish
      (fun σ τ => τ.out = σ.out ++ ([0,0,0] ++
        [if P<N then 1 else 0,if P<N then N-P else P-N,1])) 21 := by
  intro σ ⟨hp,hn⟩
  unfold coefficientFinish emit seqs V C
  run_vcg
  all_goals simp_all (config := { failIfUnchanged := false }) [Env.setVar,List.append_assoc]
  all_goals omega

-- The coefficient writer uses only four already proved command contracts.
-- Keep its finite VCG context independent of the full source-decoding proof,
-- with the same one-million-heartbeat ceiling used by program_spec.
set_option maxHeartbeats 1000000 in
private theorem coefficientLiteral_spec_of_selectors
    (a : Case) (g : Fin a.data.m) (B : ℕ) (h3 : 3 < B)
    (hPositive : Spec B
      (fun σ => σ.arrs "direct.source" = caseWords a ∧
        σ.vars "direct.owners" = 7+3*a.data.n*a.data.m ∧
        σ.vars "direct.t" = g.val ∧ σ.vars "direct.i" = a.left.val)
      (.ite (.eq (cell (.add (V "owners") (V "t"))) (V "i"))
        (A "positive" (C 1)) (A "positive" (C 0)))
      (fun σ τ => τ = σ.setVar "direct.positive"
        (if a.data.allocation g = a.left then 1 else 0)) 9)
    (hNegative : Spec B
      (fun σ => σ.arrs "direct.source" = caseWords a ∧
        σ.vars "direct.owners" = 7+3*a.data.n*a.data.m ∧
        σ.vars "direct.t" = g.val ∧ σ.vars "direct.j" = a.right.val)
      (.ite (.eq (cell (.add (V "owners") (V "t"))) (V "j"))
        (A "negative" (C 1)) (A "negative" (C 0)))
      (fun σ τ => τ = σ.setVar "direct.negative"
        (if a.data.allocation g = a.right then 1 else 0)) 9)
    (hPositiveAdd : Spec B
      (fun σ => σ.vars "direct.positive" =
          (if a.data.allocation g = a.left then 1 else 0) ∧
        σ.vars "direct.g" = a.target.val ∧
        σ.vars "direct.factor" = (if a.mode.val=0 then 1 else 2) ∧
        σ.vars "direct.t" = g.val)
      (.ite (.eq (V "g") (.add (V "t") (C 1)))
        (A "positive" (.add (V "positive") (V "factor"))) .skip)
      (fun σ τ => τ = if a.target.val=g.val+1 then
        σ.setVar "direct.positive" ((if a.data.allocation g = a.left then 1 else 0)+
          (if a.mode.val=0 then 1 else 2)) else σ) 10)
    (hNegativeAdd : Spec B
      (fun σ => σ.vars "direct.negative" =
          (if a.data.allocation g = a.right then 1 else 0) ∧
        σ.vars "direct.h" = a.own.val ∧
        σ.vars "direct.factor" = (if a.mode.val=0 then 1 else 2) ∧
        σ.vars "direct.t" = g.val)
      (.ite (.eq (V "h") (.add (V "t") (C 1)))
        (A "negative" (.add (V "negative") (V "factor"))) .skip)
      (fun σ τ => τ = if a.own.val=g.val+1 then
        σ.setVar "direct.negative" ((if a.data.allocation g = a.right then 1 else 0)+
          (if a.mode.val=0 then 1 else 2)) else σ) 10) :
    Spec B (fun σ => σ.arrs "direct.source" = caseWords a ∧
      σ.vars "direct.owners" = 7+3*a.data.n*a.data.m ∧
      σ.vars "direct.i" = a.left.val ∧ σ.vars "direct.j" = a.right.val ∧
      σ.vars "direct.g" = a.target.val ∧ σ.vars "direct.h" = a.own.val ∧
      σ.vars "direct.factor" = (if a.mode.val=0 then 1 else 2) ∧
      σ.vars "direct.t" = g.val) coefficientLiteral
      (fun σ τ => τ.out = σ.out ++ (Instruction.literal
        (coefficient a.data a.mode a.left a.right a.own a.target g)).words) 70 := by
  let p : ℕ := if a.data.allocation g = a.left then 1 else 0
  let n : ℕ := if a.data.allocation g = a.right then 1 else 0
  let f : ℕ := if a.mode.val=0 then 1 else 2
  let P := p + (if a.target.val=g.val+1 then f else 0)
  let N := n + (if a.own.val=g.val+1 then f else 0)
  have hp : p ≤ 1 := by dsimp [p]; split_ifs <;> omega
  have hn : n ≤ 1 := by dsimp [n]; split_ifs <;> omega
  have hf : f ≤ 2 := by dsimp [f]; split_ifs <;> omega
  have hP : P ≤ 3 := by dsimp only [P]; split_ifs <;> omega
  have hN : N ≤ 3 := by dsimp only [N]; split_ifs <;> omega
  have hFields : encodeRational
      (coefficient a.data a.mode a.left a.right a.own a.target g) =
      [if P<N then 1 else 0,if P<N then N-P else P-N,1] :=
    coefficient_fields a g
  intro σ ⟨hSource,hOwners,hI,hJ,hG,hH,hFactor,ht⟩
  obtain ⟨σ₁,hr₁,hσ₁⟩ := hPositive σ ⟨hSource,hOwners,ht,hI⟩
  obtain ⟨σ₂,hr₂,hσ₂⟩ := hNegative σ₁
    ⟨(hr₁.frame_arr "direct.source" (by decide)).trans hSource,
      (hr₁.frame_var "direct.owners" (by decide)).trans hOwners,
      (hr₁.frame_var "direct.t" (by decide)).trans ht,
      (hr₁.frame_var "direct.j" (by decide)).trans hJ⟩
  have hP₁ : σ₁.vars "direct.positive" = p := by
    rw [hσ₁]
    simp only [Env.setVar,ite_true,p]
  have hP₂ : σ₂.vars "direct.positive" = p :=
    (hr₂.frame_var "direct.positive" (by decide)).trans hP₁
  have hN₂ : σ₂.vars "direct.negative" = n := by
    rw [hσ₂]
    simp only [Env.setVar,ite_true,n]
  have hr₁₂ := hr₁.seq hr₂
  obtain ⟨σ₃,hr₃,hσ₃⟩ := hPositiveAdd σ₂
    ⟨hP₂,(hr₁₂.frame_var "direct.g" (by decide)).trans hG,
      (hr₁₂.frame_var "direct.factor" (by decide)).trans hFactor,
      (hr₁₂.frame_var "direct.t" (by decide)).trans ht⟩
  have hP₃ : σ₃.vars "direct.positive" = P := by
    by_cases hChoice : a.target.val=g.val+1 <;>
      simp [hσ₃,P,p,f,hChoice,Env.setVar,hP₂]
  have hN₃ : σ₃.vars "direct.negative" = n :=
    (hr₃.frame_var "direct.negative" (by decide)).trans hN₂
  have hr₁₂₃ := hr₁₂.seq hr₃
  obtain ⟨σ₄,hr₄,hσ₄⟩ := hNegativeAdd σ₃
    ⟨hN₃,(hr₁₂₃.frame_var "direct.h" (by decide)).trans hH,
      (hr₁₂₃.frame_var "direct.factor" (by decide)).trans hFactor,
      (hr₁₂₃.frame_var "direct.t" (by decide)).trans ht⟩
  have hP₄ : σ₄.vars "direct.positive" = P :=
    (hr₄.frame_var "direct.positive" (by decide)).trans hP₃
  have hN₄ : σ₄.vars "direct.negative" = N := by
    by_cases hChoice : a.own.val=g.val+1 <;>
      simp [hσ₄,N,n,f,hChoice,Env.setVar,hN₃]
  have hPrefix : Run B coefficientPrefix σ σ₄ 38 := by
    simpa only [coefficientPrefix,List.foldr] using hr₁.seq (hr₂.seq (hr₃.seq hr₄))
  obtain ⟨τ,hFinish,hOut⟩ :=
    coefficientFinish_spec B P N (by omega) (hP.trans_lt h3) (hN.trans_lt h3)
      σ₄ ⟨hP₄,hN₄⟩
  have hSplit : RunStep.SeqSplit coefficientPrefix coefficientFinish coefficientLiteral := by
    dsimp only [coefficientPrefix,coefficientFinish,coefficientLiteral,seqs,List.foldr]
    repeat' first | apply RunStep.SeqSplit.cons | exact RunStep.SeqSplit.one _ _
  have hRun : Run B coefficientLiteral σ τ (38+21) :=
    RunStep.seq_split B _ _ _ hSplit σ σ₄ τ 38 21 hPrefix hFinish
  refine ⟨τ,hRun.mono (by decide),?_⟩
  simpa only [hPrefix.out_eq (by decide),Instruction.words,hFields,List.append_assoc] using hOut

set_option maxHeartbeats 1000000 in
theorem program_spec(a:Case):
    Spec (PolynomialBaseProgramTM2.base exponent (caseWords a))
      (fun σ=>σ=initEnv (extent a) ((caseWords a).length::caseWords a)) program
      (fun _ τ=>τ.out=RationalPostorderRAM.words (request a))
      (200*(caseWords a).length+1000) := by
  let B := PolynomialBaseProgramTM2.base exponent (caseWords a)
  have hL := Lax109476Proofs.WordSolverSize.length_le_bitSize (caseWords a)
  have hPower : bitSize (caseWords a) + 1 ≤ (bitSize (caseWords a) + 1)^4 :=
    Nat.le_pow (by decide)
  have hBig : 100*(caseWords a).length+100 < B := by
    apply (Nat.lt_two_pow_self (n := 100*(caseWords a).length+100)).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp only [B, PolynomialBaseProgramTM2.base, exponent, eval_mul, eval_C,
      eval_pow, eval_add, eval_X, eval_one]
    omega
  have hW : ∀ w ∈ caseWords a, w < B := by
    intro w hw
    apply (Nat.lt_size_self w).trans_le
    apply Nat.pow_le_pow_right (by decide)
    have h := Lax109476Proofs.WordSolverSize.member_size_le hw
    simp only [B, PolynomialBaseProgramTM2.base, exponent, eval_mul, eval_C,
      eval_pow, eval_add, eval_X, eval_one]
    omega
  have hLength : (caseWords a).length = 7+3*a.data.n*a.data.m+a.data.m := by
    simp only [caseWords, words, List.length_append, List.length_cons, List.length_nil,
      List.length_ofFn, Lax109476Proofs.WordDecoding.encodeRows_length]
    omega
  have hmL : a.data.m ≤ (caseWords a).length := by rw [hLength]; omega
  have hProducts : a.data.n*a.data.m < B ∧ 3*(a.data.n*a.data.m) < B ∧
      7+3*(a.data.n*a.data.m) < B := by
    have hLength' := hLength
    rw [Nat.mul_assoc] at hLength'
    omega
  have hmB : a.data.m < B := by omega
  have hReadBound (j : ℕ) (hj : j < (caseWords a).length) :
      (caseWords a).getD j 0 < B := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hW _ (List.getElem_mem hj)
  have hReadBoundOpt (j : ℕ) (hj : j < (caseWords a).length) :
      ((caseWords a)[j]?).getD 0 < B := by
    simpa only [List.getD_eq_getElem?_getD] using hReadBound j hj
  have hNameMode : ("direct." ++ "mode") = "direct.mode" := by decide
  have hNameI : ("direct." ++ "i") = "direct.i" := by decide
  have hNameJ : ("direct." ++ "j") = "direct.j" := by decide
  have hNameH : ("direct." ++ "h") = "direct.h" := by decide
  have hNameG : ("direct." ++ "g") = "direct.g" := by decide
  have hNameN : ("direct." ++ "n") = "direct.n" := by decide
  have hNameM : ("direct." ++ "m") = "direct.m" := by decide
  have hNameOwners : ("direct." ++ "owners") = "direct.owners" := by decide
  have hNameValid : ("direct." ++ "valid") = "direct.valid" := by decide
  have hNameFactor : ("direct." ++ "factor") = "direct.factor" := by decide
  have hNameValuation : ("direct." ++ "valuation") = "direct.valuation" := by decide
  have hNamePositive : ("direct." ++ "positive") = "direct.positive" := by decide
  have hNameNegative : ("direct." ++ "negative") = "direct.negative" := by decide
  have hNameT : ("direct." ++ "t") = "direct.t" := by decide
  have hHead0 : (caseWords a).getD 0 0 = a.mode.val := by rfl
  have hHead1 : (caseWords a).getD 1 0 = a.left.val := by rfl
  have hHead2 : (caseWords a).getD 2 0 = a.right.val := by rfl
  have hHead3 : (caseWords a).getD 3 0 = a.own.val := by rfl
  have hHead4 : (caseWords a).getD 4 0 = a.target.val := by rfl
  have hHead5 : (caseWords a).getD 5 0 = a.data.n := by rfl
  have hHead6 : (caseWords a).getD 6 0 = a.data.m := by rfl
  have hHead0Opt : ((caseWords a)[0]?).getD 0 = a.mode.val := by
    simpa only [List.getD_eq_getElem?_getD] using hHead0
  have hHead1Opt : ((caseWords a)[1]?).getD 0 = a.left.val := by
    simpa only [List.getD_eq_getElem?_getD] using hHead1
  have hHead2Opt : ((caseWords a)[2]?).getD 0 = a.right.val := by
    simpa only [List.getD_eq_getElem?_getD] using hHead2
  have hHead3Opt : ((caseWords a)[3]?).getD 0 = a.own.val := by
    simpa only [List.getD_eq_getElem?_getD] using hHead3
  have hHead4Opt : ((caseWords a)[4]?).getD 0 = a.target.val := by
    simpa only [List.getD_eq_getElem?_getD] using hHead4
  have hHead5Opt : ((caseWords a)[5]?).getD 0 = a.data.n := by
    simpa only [List.getD_eq_getElem?_getD] using hHead5
  have hHead6Opt : ((caseWords a)[6]?).getD 0 = a.data.m := by
    simpa only [List.getD_eq_getElem?_getD] using hHead6
  have hHeaderBounds : a.mode.val < B ∧ a.left.val < B ∧ a.right.val < B ∧
      a.own.val < B ∧ a.target.val < B ∧ a.data.n < B := by
    refine ⟨hW _ ?_, hW _ ?_, hW _ ?_, hW _ ?_, hW _ ?_, hW _ ?_⟩ <;>
      simp [caseWords, words]
  obtain ⟨hModeB,hLeftB,hRightB,hOwnB,hTargetB,hnB⟩ := hHeaderBounds
  let head : List ℕ := [a.mode.val,a.left.val,a.right.val,a.own.val,a.target.val,a.data.n,a.data.m]
  let rows := Lax109476Proofs.WordDecoding.encodeRows a.data.values
  let owners := List.ofFn fun g => (a.data.allocation g).val
  have hLayout : caseWords a = (head ++ rows) ++ owners := by
    simp only [caseWords, words, head, rows, owners, List.append_assoc,
      List.cons_append, List.nil_append]
  have hHeadLength : head.length = 7 := rfl
  have hRowsLength : rows.length = 3*a.data.n*a.data.m := by
    exact Lax109476Proofs.WordDecoding.encodeRows_length a.data.n a.data.m a.data.values
  have hOwnersLength : owners.length = a.data.m := by simp [owners]
  have hOwnerField (g : Fin a.data.m) :
      (caseWords a).getD (7+3*a.data.n*a.data.m+g.val) 0 = (a.data.allocation g).val := by
    rw [hLayout, List.getD_append_right (head ++ rows) owners 0 _ (by
      simp only [List.length_append, hHeadLength, hRowsLength]
      omega)]
    simp only [List.length_append, hHeadLength, hRowsLength, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ (by simpa only [hOwnersLength] using g.isLt)]
    simp [owners]
  have hOwnerFieldOpt (g : Fin a.data.m) :
      ((caseWords a)[7+3*a.data.n*a.data.m+g.val]?).getD 0 =
        (a.data.allocation g).val := by
    simpa only [List.getD_eq_getElem?_getD] using hOwnerField g
  have hRowEnd (g : Fin a.data.m) :
      3*(a.data.m*a.left.val+g.val)+3 ≤ rows.length := by
    have hAgent := Nat.mul_le_mul_right a.data.m (Nat.succ_le_iff.mpr a.left.isLt)
    have hg := g.isLt
    rw [hRowsLength]
    nlinarith
  have hValueField (g : Fin a.data.m) (j : Fin 3) :
      (caseWords a).getD (7+3*(a.data.m*a.left.val+g.val)+j.val) 0 =
        (encodeRational (a.data.values a.left g)).getD j.val 0 := by
    have hSlice := FixedBlockWordSlices.append_slice head rows owners
      (3*(a.data.m*a.left.val+g.val)) 3 (hRowEnd g)
    have hRow := FixedBlockWordSlices.rows_slice a.data.values a.left g
    have hSlice' : ((caseWords a).drop (7+3*(a.data.m*a.left.val+g.val))).take 3 =
        encodeRational (a.data.values a.left g) := by
      rw [hLayout]
      simpa only [hHeadLength, rows] using hSlice.trans hRow
    have h := congrArg (fun xs : List ℕ => xs.getD j.val 0) hSlice'
    change (((caseWords a).drop (7+3*(a.data.m*a.left.val+g.val))).take 3)[j.val]?.getD 0 =
      (encodeRational (a.data.values a.left g))[j.val]?.getD 0 at h
    rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop] at h
    simpa only [List.getD_eq_getElem?_getD] using h
  have hValueFieldOpt (g : Fin a.data.m) (j : Fin 3) :
      ((caseWords a)[7+3*(a.data.m*a.left.val+g.val)+j.val]?).getD 0 =
        ((encodeRational (a.data.values a.left g))[j.val]?).getD 0 := by
    simpa only [List.getD_eq_getElem?_getD] using hValueField g j
  let Header : Env → Prop := fun σ =>
    σ.arrs "direct.source" = caseWords a ∧ σ.vars "direct.mode" = a.mode.val ∧
    σ.vars "direct.n" = a.data.n ∧ σ.vars "direct.m" = a.data.m ∧
    σ.vars "direct.i" = a.left.val ∧ σ.vars "direct.j" = a.right.val ∧
    σ.vars "direct.h" = a.own.val ∧ σ.vars "direct.g" = a.target.val ∧
    σ.vars "direct.factor" = (if a.mode.val=0 then 1 else 2) ∧
    σ.vars "direct.owners" = 7+3*a.data.n*a.data.m
  have hChoice (choice agent : String) (h : Deletion a.data) (i : Fin a.data.n) :
      Spec B (fun σ => σ.arrs "direct.source" = caseWords a ∧
        σ.vars ("direct."++choice) = h.val ∧ σ.vars ("direct."++agent) = i.val ∧
        σ.vars "direct.owners" = 7+3*a.data.n*a.data.m)
        (checkChoice choice agent)
        (fun σ τ => τ = if allowed a.data i h then σ else σ.setVar "direct.valid" 0) 15 := by
    intro σ ⟨hSource,hChoice,hAgent,hOwners⟩
    have hiB : i.val < B := by have hi := i.isLt; omega
    have hhB : h.val < B := by have hh := h.isLt; omega
    have hZeroB : 0 < B := by omega
    have hOneB : 1 < B := by omega
    have hChoiceEval : (V choice).evalB B σ = some h.val := by
      exact evalB_var_iff.mpr ⟨hChoice.symm,by simpa only [hChoice] using hhB⟩
    have hZeroEval : (C 0).evalB B σ = some 0 := evalB_lit hZeroB
    have hFirst : (Cond.eq (V choice) (C 0)).evalB B σ = some (h.val == 0) :=
      evalB_condEq hChoiceEval hZeroEval
    by_cases hz : h.val = 0
    · have hGuard : (Cond.eq (V choice) (C 0)).evalB B σ = some true := by
        simpa only [hz,beq_self_eq_true] using hFirst
      have hRun : Run B (checkChoice choice agent) σ σ 5 := by
        unfold checkChoice
        exact Run.ite_true hGuard Run.skip
      have hAllowed : allowed a.data i h := Or.inl hz
      exact ⟨σ,hRun.mono (by decide),by simp only [hAllowed,if_true]⟩
    · let selected : Fin a.data.m := ⟨h.val-1,by have hh := h.isLt; omega⟩
      have hAllowed : allowed a.data i h ↔ a.data.allocation selected = i := by
        simp only [allowed,hz,false_or]
        constructor
        · rintro ⟨g,hCode,hOwner⟩
          have hg : g = selected := by apply Fin.ext; change g.val = h.val-1; omega
          simpa only [hg] using hOwner
        · intro hOwner
          refine ⟨selected,?_,hOwner⟩
          change h.val = (h.val-1)+1
          omega
      have hField : (caseWords a).getD (7+3*a.data.n*a.data.m+(h.val-1)) 0 =
          (a.data.allocation selected).val := hOwnerField selected
      have hIndex : 7+3*a.data.n*a.data.m+(h.val-1) < (caseWords a).length := by
        have hh := h.isLt
        rw [hLength]
        omega
      have hIndexB : 7+3*a.data.n*a.data.m+(h.val-1) < B := by omega
      have hOwnersB : 7+3*a.data.n*a.data.m < B := by omega
      have hSubB : h.val-1 < B := by omega
      have hOwnerB : (a.data.allocation selected).val < B :=
        (a.data.allocation selected).isLt.trans hnB
      have hOneEval : (C 1).evalB B σ = some 1 := evalB_lit hOneB
      have hSubEval : (Lax808846Proofs.Imp.Expr.sub (V choice) (C 1)).evalB B σ =
          some (h.val-1) := by
        exact evalB_bin_iff.mpr ⟨h.val,1,hChoiceEval,hOneEval,rfl,hSubB⟩
      have hOwnersEval : (V "owners").evalB B σ = some (7+3*a.data.n*a.data.m) := by
        exact evalB_var_iff.mpr ⟨hOwners.symm,by simpa only [hNameOwners,hOwners] using hOwnersB⟩
      have hIndexEval :
          (Lax808846Proofs.Imp.Expr.add (V "owners")
            (.sub (V choice) (C 1))).evalB B σ =
              some (7+3*a.data.n*a.data.m+(h.val-1)) := by
        exact evalB_bin_iff.mpr
          ⟨7+3*a.data.n*a.data.m,h.val-1,hOwnersEval,hSubEval,rfl,hIndexB⟩
      have hFieldSome :
          (σ.arrs "direct.source")[7+3*a.data.n*a.data.m+(h.val-1)]? =
            some (a.data.allocation selected).val := by
        rw [hSource,List.getElem?_eq_getElem hIndex]
        exact congrArg some ((List.getD_eq_getElem (caseWords a) 0 hIndex).symm.trans hField)
      have hRead : (cell (.add (V "owners") (.sub (V choice) (C 1)))).evalB B σ =
          some (a.data.allocation selected).val :=
        evalB_get hIndexEval hFieldSome hOwnerB
      have hAgentEval : (V agent).evalB B σ = some i.val := by
        exact evalB_var_iff.mpr ⟨hAgent.symm,by simpa only [hAgent] using hiB⟩
      let sameOwner : Cond := .eq (cell (.add (V "owners") (.sub (V choice) (C 1))))
        (V agent)
      have hSecond : sameOwner.evalB B σ = some ((a.data.allocation selected).val == i.val) :=
        evalB_condEq hRead hAgentEval
      have hOuter : (Cond.eq (V choice) (C 0)).evalB B σ = some false := by
        simpa only [beq_eq_false_iff_ne.mpr hz] using hFirst
      by_cases hOwned : a.data.allocation selected = i
      · have hGuard : sameOwner.evalB B σ = some true := by
          simpa only [hOwned,beq_self_eq_true] using hSecond
        have hInner : Run B (.ite sameOwner .skip (A "valid" (C 0))) σ σ 10 :=
          Run.ite_true hGuard Run.skip
        have hRun : Run B (checkChoice choice agent) σ σ 14 := by
          unfold checkChoice
          exact Run.ite_false hOuter hInner
        have hYes : allowed a.data i h := hAllowed.mpr hOwned
        exact ⟨σ,hRun.mono (by decide),by simp only [hYes,if_true]⟩
      · have hDifferent : (a.data.allocation selected).val ≠ i.val :=
          fun hv => hOwned (Fin.ext hv)
        have hGuard : sameOwner.evalB B σ = some false := by
          simpa only [beq_eq_false_iff_ne.mpr hDifferent] using hSecond
        have hSet : Run B (A "valid" (C 0)) σ (σ.setVar "direct.valid" 0) 2 :=
          Run.assign hZeroEval
        have hInner : Run B (.ite sameOwner .skip (A "valid" (C 0)))
            σ (σ.setVar "direct.valid" 0) 11 := Run.ite_false hGuard hSet
        have hRun : Run B (checkChoice choice agent) σ (σ.setVar "direct.valid" 0) 15 := by
          unfold checkChoice
          exact Run.ite_false hOuter hInner
        have hNo : ¬ allowed a.data i h := fun hy => hOwned (hAllowed.mp hy)
        exact ⟨σ.setVar "direct.valid" 0,hRun,by simp only [hNo,if_false]⟩
  have hPrepare : Spec B (fun σ => σ.arrs "direct.source" = caseWords a) prepare
      (fun σ τ => Header τ ∧
        τ.vars "direct.valid" = (if valid a.data a.mode a.left a.right a.own a.target then 1 else 0) ∧
        τ.out = σ.out) 100 := by
    let Loaded : Env → Prop := fun σ =>
      σ.arrs "direct.source" = caseWords a ∧ σ.vars "direct.mode" = a.mode.val ∧
      σ.vars "direct.n" = a.data.n ∧ σ.vars "direct.m" = a.data.m ∧
      σ.vars "direct.i" = a.left.val ∧ σ.vars "direct.j" = a.right.val ∧
      σ.vars "direct.h" = a.own.val ∧ σ.vars "direct.g" = a.target.val ∧
      σ.vars "direct.owners" = 7+3*a.data.n*a.data.m
    let Compatible : Prop := a.mode.val=0 ∨
      (a.own.val=0 ∧ a.target.val=0) ∨ (0<a.own.val ∧ 0<a.target.val)
    have hLoadedSetValid (σ : Env) (v : ℕ) (hLoaded : Loaded σ) :
        Loaded (σ.setVar "direct.valid" v) := by
      simpa [Loaded,Env.setVar] using hLoaded
    have hHeaderSetValid (σ : Env) (v : ℕ) (hHeader : Header σ) :
        Header (σ.setVar "direct.valid" v) := by
      simpa [Header,Env.setVar] using hHeader
    have hFactorHeader (σ : Env) (hLoaded : Loaded σ) :
        Header (σ.setVar "direct.factor" (if a.mode.val=0 then 1 else 2)) := by
      simpa [Header,Loaded,Env.setVar] using hLoaded
    have hSetup : Spec B (fun σ => σ.arrs "direct.source" = caseWords a)
        (List.foldr Com.seq (A "valid" (C 1))
          [A "mode" (cell (C 0)),A "i" (cell (C 1)),A "j" (cell (C 2)),
            A "h" (cell (C 3)),A "g" (cell (C 4)),A "n" (cell (C 5)),A "m" (cell (C 6)),
            A "owners" (.add (C 7) (.mul (C 3) (.mul (V "n") (V "m"))))])
        (fun σ τ => Loaded τ ∧ τ.vars "direct.valid" = 1 ∧ τ.out = σ.out) 35 := by
      intro σ hSource
      have hReadHeader (ρ : Env)
          (hρ : ρ.arrs "direct.source" = caseWords a)
          (j : ℕ) (hj : j < 7) :
          (cell (C j)).evalB B ρ = some ((caseWords a).getD j 0) := by
        have hIndex : j < (caseWords a).length := by rw [hLength]; omega
        have hIndexB : j < B := by omega
        apply evalB_get (evalB_lit hIndexB) ?_ (hReadBound j hIndex)
        rw [hρ,List.getElem?_eq_getElem hIndex]
        exact congrArg some (List.getD_eq_getElem (caseWords a) 0 hIndex).symm
      let σ1 := σ.setVar "direct.mode" a.mode.val
      let σ2 := σ1.setVar "direct.i" a.left.val
      let σ3 := σ2.setVar "direct.j" a.right.val
      let σ4 := σ3.setVar "direct.h" a.own.val
      let σ5 := σ4.setVar "direct.g" a.target.val
      let σ6 := σ5.setVar "direct.n" a.data.n
      let σ7 := σ6.setVar "direct.m" a.data.m
      let σ8 := σ7.setVar "direct.owners" (7+3*(a.data.n*a.data.m))
      let σ9 := σ8.setVar "direct.valid" 1
      have h0 : Run B (A "mode" (cell (C 0))) σ σ1 3 := by
        apply Run.assign
        simpa only [hHead0] using hReadHeader σ hSource 0 (by decide)
      have h1 : Run B (A "i" (cell (C 1))) σ1 σ2 3 := by
        apply Run.assign
        simpa only [hHead1] using hReadHeader σ1 (by exact hSource) 1 (by decide)
      have h2 : Run B (A "j" (cell (C 2))) σ2 σ3 3 := by
        apply Run.assign
        simpa only [hHead2] using hReadHeader σ2 (by exact hSource) 2 (by decide)
      have h3 : Run B (A "h" (cell (C 3))) σ3 σ4 3 := by
        apply Run.assign
        simpa only [hHead3] using hReadHeader σ3 (by exact hSource) 3 (by decide)
      have h4 : Run B (A "g" (cell (C 4))) σ4 σ5 3 := by
        apply Run.assign
        simpa only [hHead4] using hReadHeader σ4 (by exact hSource) 4 (by decide)
      have h5 : Run B (A "n" (cell (C 5))) σ5 σ6 3 := by
        apply Run.assign
        simpa only [hHead5] using hReadHeader σ5 (by exact hSource) 5 (by decide)
      have h6 : Run B (A "m" (cell (C 6))) σ6 σ7 3 := by
        apply Run.assign
        simpa only [hHead6] using hReadHeader σ6 (by exact hSource) 6 (by decide)
      have hNValue : σ7.vars "direct.n" = a.data.n := by
        simp [σ7,σ6,Env.setVar]
      have hMValue : σ7.vars "direct.m" = a.data.m := by
        simp [σ7,Env.setVar]
      have hNValueB : (V "n").evalB B σ7 = some a.data.n :=
        evalB_var_iff.mpr ⟨hNValue.symm,by simpa only [hNameN,hNValue] using hnB⟩
      have hMValueB : (V "m").evalB B σ7 = some a.data.m :=
        evalB_var_iff.mpr ⟨hMValue.symm,by simpa only [hNameM,hMValue] using hmB⟩
      have hProductValue : (Lax808846Proofs.Imp.Expr.mul (V "n") (V "m")).evalB B σ7 =
          some (a.data.n*a.data.m) :=
        evalB_bin_iff.mpr ⟨a.data.n,a.data.m,hNValueB,hMValueB,rfl,hProducts.1⟩
      have hThree : (C 3).evalB B σ7 = some 3 := evalB_lit (by omega)
      have hSeven : (C 7).evalB B σ7 = some 7 := evalB_lit (by omega)
      have hTripleValue :
          (Lax808846Proofs.Imp.Expr.mul (C 3) (.mul (V "n") (V "m"))).evalB B σ7 =
            some (3*(a.data.n*a.data.m)) :=
        evalB_bin_iff.mpr ⟨3,a.data.n*a.data.m,hThree,hProductValue,rfl,hProducts.2.1⟩
      have hOwnersValue :
          (Lax808846Proofs.Imp.Expr.add (C 7) (.mul (C 3) (.mul (V "n") (V "m")))).evalB B σ7 =
            some (7+3*(a.data.n*a.data.m)) :=
        evalB_bin_iff.mpr ⟨7,3*(a.data.n*a.data.m),hSeven,hTripleValue,rfl,hProducts.2.2⟩
      have h7 : Run B (A "owners" (.add (C 7) (.mul (C 3) (.mul (V "n") (V "m")))))
          σ7 σ8 8 := Run.assign hOwnersValue
      have h8 : Run B (A "valid" (C 1)) σ8 σ9 2 := Run.assign (evalB_lit (by omega))
      refine ⟨σ9,?_,?_,?_,rfl⟩
      · exact (h0.seq (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8)))))))).mono
          (by decide)
      · dsimp only [Loaded]
        refine ⟨hSource,?_⟩
        simp [σ9,σ8,σ7,σ6,σ5,σ4,σ3,σ2,σ1,Env.setVar,Nat.mul_assoc]
      · simp [σ9,Env.setVar]
    have hOwnCheck (v : ℕ) : Spec B (fun σ => Loaded σ ∧ σ.vars "direct.valid" = v)
        (checkChoice "h" "i")
        (fun σ τ => Loaded τ ∧
          τ.vars "direct.valid" = (if allowed a.data a.left a.own then v else 0) ∧
          τ.out = σ.out) 15 := by
      intro σ ⟨hLoaded,hValid⟩
      obtain ⟨τ,hRun,hτ⟩ := hChoice "h" "i" a.own a.left σ
        ⟨hLoaded.1,by simpa only [hNameH] using hLoaded.2.2.2.2.2.2.1,
          by simpa only [hNameI] using hLoaded.2.2.2.2.1,hLoaded.2.2.2.2.2.2.2.2⟩
      refine ⟨τ,hRun,?_⟩
      by_cases ha : allowed a.data a.left a.own
      · simp only [ha,if_true] at hτ
        subst τ
        exact ⟨hLoaded,by simpa only [ha,if_true] using hValid,rfl⟩
      · simp only [ha,if_false] at hτ
        subst τ
        exact ⟨hLoadedSetValid σ 0 hLoaded,by simp [Env.setVar,ha],rfl⟩
    have hTargetCheck (v : ℕ) : Spec B (fun σ => Loaded σ ∧ σ.vars "direct.valid" = v)
        (checkChoice "g" "j")
        (fun σ τ => Loaded τ ∧
          τ.vars "direct.valid" = (if allowed a.data a.right a.target then v else 0) ∧
          τ.out = σ.out) 15 := by
      intro σ ⟨hLoaded,hValid⟩
      obtain ⟨τ,hRun,hτ⟩ := hChoice "g" "j" a.target a.right σ
        ⟨hLoaded.1,by simpa only [hNameG] using hLoaded.2.2.2.2.2.2.2.1,
          by simpa only [hNameJ] using hLoaded.2.2.2.2.2.1,hLoaded.2.2.2.2.2.2.2.2⟩
      refine ⟨τ,hRun,?_⟩
      by_cases ha : allowed a.data a.right a.target
      · simp only [ha,if_true] at hτ
        subst τ
        exact ⟨hLoaded,by simpa only [ha,if_true] using hValid,rfl⟩
      · simp only [ha,if_false] at hτ
        subst τ
        exact ⟨hLoadedSetValid σ 0 hLoaded,by simp [Env.setVar,ha],rfl⟩
    let modeCommand : Com :=
        .ite (.eq (V "mode") (C 0)) (A "factor" (C 1))
          (seqs [A "factor" (C 2),
            .ite (.eq (V "h") (C 0))
              (.ite (.eq (V "g") (C 0)) .skip (A "valid" (C 0)))
              (.ite (.eq (V "g") (C 0)) (A "valid" (C 0)) .skip)])
    have hMode : Spec B Loaded modeCommand
        (fun σ τ => Header τ ∧
          τ.vars "direct.valid" = (if Compatible then σ.vars "direct.valid" else 0) ∧
          τ.out = σ.out) 20 := by
      intro σ hLoaded
      have hHeaderFactor := hFactorHeader σ hLoaded
      rcases hLoaded with ⟨hSource,hMode,hN,hM,hI,hJ,hH,hG,hOwners⟩
      have hZero : (C 0).evalB B σ = some 0 := evalB_lit (by omega)
      have hModeValue : (V "mode").evalB B σ = some a.mode.val :=
        evalB_var_iff.mpr ⟨hMode.symm,by simpa only [hNameMode,hMode] using hModeB⟩
      have hModeTest := evalB_condEq hModeValue hZero
      by_cases hm : a.mode.val = 0
      · have hGuard : (Cond.eq (V "mode") (C 0)).evalB B σ = some true := by
          simpa only [hm,beq_self_eq_true] using hModeTest
        have hOne : (C 1).evalB B σ = some 1 := evalB_lit (by omega)
        have hRun : Run B modeCommand σ (σ.setVar "direct.factor" 1) 6 :=
          Run.ite_true hGuard (Run.assign hOne)
        refine ⟨_,hRun.mono (by decide),?_,?_,rfl⟩
        · simpa only [hm,if_true] using hHeaderFactor
        · simp [Compatible,hm,Env.setVar]
      · have hGuard : (Cond.eq (V "mode") (C 0)).evalB B σ = some false := by
          simpa only [beq_eq_false_iff_ne.mpr hm] using hModeTest
        let ρ : Env := σ.setVar "direct.factor" 2
        let inner : Com := .ite (.eq (V "h") (C 0))
          (.ite (.eq (V "g") (C 0)) .skip (A "valid" (C 0)))
          (.ite (.eq (V "g") (C 0)) (A "valid" (C 0)) .skip)
        have hρHeader : Header ρ := by simpa only [hm,if_false,ρ] using hHeaderFactor
        have hTwo : (C 2).evalB B σ = some 2 := evalB_lit (by omega)
        have hZeroρ : (C 0).evalB B ρ = some 0 := evalB_lit (by omega)
        have hHValue : (V "h").evalB B ρ = some a.own.val := by
          apply evalB_var_iff.mpr
          constructor
          · simp [ρ,Env.setVar,hNameH,hH]
          · simpa [ρ,Env.setVar,hNameH,hH] using hOwnB
        have hGValue : (V "g").evalB B ρ = some a.target.val := by
          apply evalB_var_iff.mpr
          constructor
          · simp [ρ,Env.setVar,hNameG,hG]
          · simpa [ρ,Env.setVar,hNameG,hG] using hTargetB
        have hHTest := evalB_condEq hHValue hZeroρ
        have hGTest := evalB_condEq hGValue hZeroρ
        have hInner : ∃ τ, Run B inner ρ τ 10 ∧ Header τ ∧
            τ.vars "direct.valid" = (if Compatible then σ.vars "direct.valid" else 0) ∧
            τ.out = σ.out := by
          by_cases hh : a.own.val = 0 <;> by_cases hg : a.target.val = 0
          · have hHG : (Cond.eq (V "h") (C 0)).evalB B ρ = some true := by
              simpa only [hh,beq_self_eq_true] using hHTest
            have hGG : (Cond.eq (V "g") (C 0)).evalB B ρ = some true := by
              simpa only [hg,beq_self_eq_true] using hGTest
            have hr : Run B inner ρ ρ 9 := Run.ite_true hHG (Run.ite_true hGG Run.skip)
            refine ⟨ρ,hr.mono (by decide),hρHeader,?_,rfl⟩
            simp [Compatible,hm,hh,hg,ρ,Env.setVar]
          · have hHG : (Cond.eq (V "h") (C 0)).evalB B ρ = some true := by
              simpa only [hh,beq_self_eq_true] using hHTest
            have hGG : (Cond.eq (V "g") (C 0)).evalB B ρ = some false := by
              simpa only [beq_eq_false_iff_ne.mpr hg] using hGTest
            have hr : Run B inner ρ (ρ.setVar "direct.valid" 0) 10 :=
              Run.ite_true hHG (Run.ite_false hGG (Run.assign hZeroρ))
            refine ⟨_,hr,hHeaderSetValid ρ 0 hρHeader,?_,rfl⟩
            simp [Compatible,hm,hh,hg,ρ,Env.setVar]
          · have hHG : (Cond.eq (V "h") (C 0)).evalB B ρ = some false := by
              simpa only [beq_eq_false_iff_ne.mpr hh] using hHTest
            have hGG : (Cond.eq (V "g") (C 0)).evalB B ρ = some true := by
              simpa only [hg,beq_self_eq_true] using hGTest
            have hr : Run B inner ρ (ρ.setVar "direct.valid" 0) 10 :=
              Run.ite_false hHG (Run.ite_true hGG (Run.assign hZeroρ))
            refine ⟨_,hr,hHeaderSetValid ρ 0 hρHeader,?_,rfl⟩
            simp [Compatible,hm,hh,hg,ρ,Env.setVar]
          · have hHG : (Cond.eq (V "h") (C 0)).evalB B ρ = some false := by
              simpa only [beq_eq_false_iff_ne.mpr hh] using hHTest
            have hGG : (Cond.eq (V "g") (C 0)).evalB B ρ = some false := by
              simpa only [beq_eq_false_iff_ne.mpr hg] using hGTest
            have hr : Run B inner ρ ρ 9 := Run.ite_false hHG (Run.ite_false hGG Run.skip)
            have hCompatible : Compatible := Or.inr (Or.inr ⟨by omega,by omega⟩)
            refine ⟨ρ,hr.mono (by decide),hρHeader,?_,rfl⟩
            simp [hCompatible,ρ,Env.setVar]
        obtain ⟨τ,hInner,hPost⟩ := hInner
        have hTail : Run B (seqs [A "factor" (C 2),inner]) σ τ 13 := by
          unfold seqs
          exact (Run.assign hTwo).seq (hInner.seq Run.skip)
        have hRun : Run B modeCommand σ τ 17 := Run.ite_false hGuard hTail
        exact ⟨τ,hRun.mono (by decide),hPost⟩
    have hValidBit :
        (if Compatible then
          (if allowed a.data a.right a.target then
            (if allowed a.data a.left a.own then 1 else 0) else 0) else 0) =
          (if valid a.data a.mode a.left a.right a.own a.target then 1 else 0) := by
      by_cases hh : allowed a.data a.left a.own <;>
        by_cases hg : allowed a.data a.right a.target <;>
        simp [valid,Compatible,hh,hg]
    have hOwn := hOwnCheck 1
    have hTarget := hTargetCheck (if allowed a.data a.left a.own then 1 else 0)
    intro σ hSource
    obtain ⟨ρ,hSetupRun,hLoadedρ,hValidρ,hOutρ⟩ := hSetup σ hSource
    obtain ⟨ν,hOwnRun,hLoadedν,hValidν,hOutν⟩ := hOwn ρ ⟨hLoadedρ,hValidρ⟩
    obtain ⟨η,hTargetRun,hLoadedη,hValidη,hOutη⟩ := hTarget ν ⟨hLoadedν,hValidν⟩
    obtain ⟨τ,hModeRun,hHeaderτ,hValidτ,hOutτ⟩ := hMode η hLoadedη
    have hTail : Run B
        (seqs [checkChoice "h" "i",checkChoice "g" "j",modeCommand]) ρ τ 51 := by
      unfold seqs
      exact hOwnRun.seq (hTargetRun.seq (hModeRun.seq Run.skip))
    have hSplit : RunStep.SeqSplit
        (List.foldr Com.seq (A "valid" (C 1))
          [A "mode" (cell (C 0)),A "i" (cell (C 1)),A "j" (cell (C 2)),
            A "h" (cell (C 3)),A "g" (cell (C 4)),A "n" (cell (C 5)),A "m" (cell (C 6)),
            A "owners" (.add (C 7) (.mul (C 3) (.mul (V "n") (V "m"))))])
        (seqs [checkChoice "h" "i",checkChoice "g" "j",modeCommand]) prepare := by
      dsimp only [prepare,seqs,List.foldr,modeCommand]
      repeat' first | apply RunStep.SeqSplit.cons | exact RunStep.SeqSplit.one _ _
    have hRun : Run B prepare σ τ (35+51) :=
      RunStep.seq_split B _ _ _ hSplit σ ρ τ 35 51 hSetupRun hTail
    rw [hValidη,hValidBit] at hValidτ
    exact ⟨τ,hRun.mono (by decide),hHeaderτ,hValidτ,
      hOutτ.trans (hOutη.trans (hOutν.trans hOutρ))⟩
  have hSelect (g : Fin a.data.m) (dest agent : String) (i : Fin a.data.n) :
      Spec B (fun σ => σ.arrs "direct.source" = caseWords a ∧
        σ.vars "direct.owners" = 7+3*a.data.n*a.data.m ∧
        σ.vars "direct.t" = g.val ∧ σ.vars ("direct."++agent) = i.val)
        (.ite (.eq (cell (.add (V "owners") (V "t"))) (V agent))
          (A dest (C 1)) (A dest (C 0)))
        (fun σ τ => τ = σ.setVar ("direct."++dest)
          (if a.data.allocation g = i then 1 else 0)) 9 := by
    intro σ ⟨hSource,hOwners,hIndex,hAgent⟩
    have hCell := hOwnerField g
    have hEnd : 7+3*a.data.n*a.data.m+g.val < (caseWords a).length := by
      rw [hLength]
      have hg := g.isLt
      omega
    have hCellB := hReadBound _ hEnd
    have hCellOptB := hReadBoundOpt _ hEnd
    have hCellOpt := hOwnerFieldOpt g
    have hiB : i.val < B := by have hi := i.isLt; omega
    unfold V A C cell
    run_vcg
    all_goals simp_all (config := { failIfUnchanged := false }) [hCell, hCellOpt, Fin.val_inj, Env.setVar]
    all_goals omega
  have hIncrement (dest choice : String) (p c f k : ℕ)
      (hpB : p+f < B) (hcB : c < B) (hfB : f < B) (hkB : k+1 < B) :
      Spec B (fun σ => σ.vars ("direct."++dest) = p ∧
        σ.vars ("direct."++choice) = c ∧ σ.vars "direct.factor" = f ∧
        σ.vars "direct.t" = k)
        (.ite (.eq (V choice) (.add (V "t") (C 1)))
          (A dest (.add (V dest) (V "factor"))) .skip)
        (fun σ τ => τ = if c=k+1 then σ.setVar ("direct."++dest) (p+f) else σ) 10 := by
    intro σ ⟨hP,hC,hF,hK⟩
    unfold V A C
    run_vcg
    all_goals simp_all (config := { failIfUnchanged := false }) [Env.setVar]
    all_goals omega
  have hValuation (g : Fin a.data.m) :
      Spec B (fun σ => Header σ ∧ σ.vars "direct.t" = g.val) valuationLiteral
        (fun σ τ => Header τ ∧ τ.vars "direct.t" = g.val ∧
          τ.out = σ.out ++ (Instruction.literal (a.data.values a.left g)).words) 30 := by
    have hEnd : 7+3*(a.data.m*a.left.val+g.val)+3 ≤ (caseWords a).length := by
      have h := hRowEnd g
      rw [hRowsLength] at h
      rw [hLength]
      omega
    intro σ ⟨hH,ht⟩
    rcases hH with ⟨hSourceσ,hModeσ,hNσ,hMσ,hIσ,hJσ,hHσ,hGσ,hFσ,hOwnersσ⟩
    have hLiteral := valuationLiteral_spec_of_fields B a.data.m a.left.val g.val
      (a.data.values a.left g) σ hMσ hIσ ht hmB hLeftB (g.isLt.trans hmB)
      (by omega)
      (by simpa only [hSourceσ] using hEnd)
      (by intro j; rw [hSourceσ]; exact hValueField g j)
      (by
        intro j
        rw [← hValueField g j]
        apply hReadBound
        have hj := j.isLt
        omega)
    obtain ⟨τ,hRun,hOut⟩ := hLiteral σ rfl
    refine ⟨τ,hRun,?_,?_,hOut⟩
    · change Header τ
      exact ⟨(hRun.frame_arr "direct.source" (by decide)).trans hSourceσ,
        (hRun.frame_var "direct.mode" (by decide)).trans hModeσ,
        (hRun.frame_var "direct.n" (by decide)).trans hNσ,
        (hRun.frame_var "direct.m" (by decide)).trans hMσ,
        (hRun.frame_var "direct.i" (by decide)).trans hIσ,
        (hRun.frame_var "direct.j" (by decide)).trans hJσ,
        (hRun.frame_var "direct.h" (by decide)).trans hHσ,
        (hRun.frame_var "direct.g" (by decide)).trans hGσ,
        (hRun.frame_var "direct.factor" (by decide)).trans hFσ,
        (hRun.frame_var "direct.owners" (by decide)).trans hOwnersσ⟩
    · exact (hRun.frame_var "direct.t" (by decide)).trans ht
  have hCoefficient (g : Fin a.data.m) :
      Spec B (fun σ => Header σ ∧ σ.vars "direct.t" = g.val) coefficientLiteral
        (fun σ τ => Header τ ∧ τ.vars "direct.t" = g.val ∧
          τ.out = σ.out ++ (Instruction.literal
            (coefficient a.data a.mode a.left a.right a.own a.target g)).words) 70 := by
    let p : ℕ := if a.data.allocation g = a.left then 1 else 0
    let n : ℕ := if a.data.allocation g = a.right then 1 else 0
    let f : ℕ := if a.mode.val=0 then 1 else 2
    have hp : p ≤ 1 := by dsimp [p]; split_ifs <;> omega
    have hn : n ≤ 1 := by dsimp [n]; split_ifs <;> omega
    have hf : f ≤ 2 := by dsimp [f]; split_ifs <;> omega
    have hg := g.isLt
    have hPositive := hSelect g "positive" "i" a.left
    have hNegative := hSelect g "negative" "j" a.right
    have hPositiveAdd := hIncrement "positive" "g" p a.target.val f g.val
      (by omega) (by omega) (by omega) (by omega)
    have hNegativeAdd := hIncrement "negative" "h" n a.own.val f g.val
      (by omega) (by omega) (by omega) (by omega)
    intro σ ⟨hH,ht⟩
    rcases hH with ⟨hSourceσ,hModeσ,hNσ,hMσ,hIσ,hJσ,hHσ,hGσ,hFσ,hOwnersσ⟩
    have hLiteral := coefficientLiteral_spec_of_selectors a g B (by omega)
      hPositive hNegative hPositiveAdd hNegativeAdd
    obtain ⟨τ,hRun,hOut⟩ := hLiteral σ
      ⟨hSourceσ,hOwnersσ,hIσ,hJσ,hGσ,hHσ,hFσ,ht⟩
    refine ⟨τ,hRun,?_,?_,hOut⟩
    · change Header τ
      exact ⟨(hRun.frame_arr "direct.source" (by decide)).trans hSourceσ,
        (hRun.frame_var "direct.mode" (by decide)).trans hModeσ,
        (hRun.frame_var "direct.n" (by decide)).trans hNσ,
        (hRun.frame_var "direct.m" (by decide)).trans hMσ,
        (hRun.frame_var "direct.i" (by decide)).trans hIσ,
        (hRun.frame_var "direct.j" (by decide)).trans hJσ,
        (hRun.frame_var "direct.h" (by decide)).trans hHσ,
        (hRun.frame_var "direct.g" (by decide)).trans hGσ,
        (hRun.frame_var "direct.factor" (by decide)).trans hFσ,
        (hRun.frame_var "direct.owners" (by decide)).trans hOwnersσ⟩
    · exact (hRun.frame_var "direct.t" (by decide)).trans ht
  have hMultiply (g : Fin a.data.m) :
      Spec B (fun σ => Header σ ∧ σ.vars "direct.t" = g.val)
        (instruction 5 (.add (.mul (C 4) (V "t")) (C 1))
          (.add (.mul (C 4) (V "t")) (C 2)))
        (fun σ τ => Header τ ∧ τ.vars "direct.t" = g.val ∧
          τ.out = σ.out ++ [5,4*g.val+1,4*g.val+2,0,0,1]) 21 := by
    have hg := g.isLt
    intro σ ⟨hH,ht⟩
    unfold instruction emit seqs V C
    run_vcg
    all_goals simp_all (config := { failIfUnchanged := false }) [Header, Env.setVar, List.append_assoc]
    all_goals omega
  have hAddition (g : Fin a.data.m) :
      Spec B (fun σ => Header σ ∧ σ.vars "direct.t" = g.val)
        (instruction 3 (.mul (C 4) (V "t")) (.add (.mul (C 4) (V "t")) (C 3)))
        (fun σ τ => Header τ ∧ τ.vars "direct.t" = g.val ∧
          τ.out = σ.out ++ [3,4*g.val,4*g.val+3,0,0,1]) 19 := by
    have hg := g.isLt
    intro σ ⟨hH,ht⟩
    unfold instruction emit seqs V C
    run_vcg
    all_goals simp_all (config := { failIfUnchanged := false }) [Header, Env.setVar, List.append_assoc]
    all_goals omega
  let I : Env → Prop := fun σ => Header σ ∧ σ.vars "direct.t" ≤ a.data.m ∧
    σ.out = [0,1+4*a.data.m] ++ code ((«prefix» a (σ.vars "direct.t")).instructions 0)
  have hStep : Spec B (fun σ => I σ ∧ σ.vars "direct.t" < a.data.m) term
      (fun σ τ => I τ ∧ τ.vars "direct.t" = σ.vars "direct.t"+1) 160 := by
    intro σ ⟨hI,ht⟩
    rcases hI with ⟨hHeader,hIndex,hOut⟩
    let g : Fin a.data.m := ⟨σ.vars "direct.t",ht⟩
    have hg := g.isLt
    have hVal := hValuation g
    have hCoef := hCoefficient g
    have hNext := prefix_succ a g
    have hSize := prefix_size a g.val g.isLt.le
    have hSize' : (SpernerDirectFairnessScalarTM2.«prefix» a g.val).size = 4*g.val+1 := by omega
    have hCode : code ((SpernerDirectFairnessScalarTM2.«prefix» a (g.val+1)).instructions 0) =
        code ((SpernerDirectFairnessScalarTM2.«prefix» a g.val).instructions 0) ++
          (Instruction.literal (a.data.values a.left g)).words ++
          (Instruction.literal (coefficient a.data a.mode a.left a.right a.own a.target g)).words ++
          [5,4*g.val+1,4*g.val+2,0,0,1] ++ [3,4*g.val,4*g.val+3,0,0,1] := by
      rw [hNext]
      simp [code, RationalPostorderExpressions.Expr.instructions,
        RationalPostorderExpressions.Expr.size, hSize', Instruction.words,
        List.flatMap_append, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] <;> omega
    have hMul := hMultiply g
    have hAdd := hAddition g
    clear * - a B Header I σ ht hHeader hIndex hOut g hg hVal hCoef hMul hAdd hCode hmB
    unfold term seqs V A C
    run_vcg [hVal,hCoef,hMul,hAdd]
    all_goals try clear hVal hCoef hMul hAdd
    all_goals run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let ids ← goal.withContext do
        let mut ids : Array Lean.FVarId := #[]
        for decl in (← Lean.getLCtx) do
          if decl.type.consumeMData.isAppOf ``Lax808846Proofs.Reasoning.Run then
            ids := ids.push decl.fvarId
        pure ids
      let mut goal := goal
      for id in ids do
        goal ← Lax808846Proofs.Reasoning.RunVCG.dropRun goal (Lean.mkFVar id)
      Lean.Elab.Tactic.replaceMainGoal [goal]
    all_goals simp_all (config := { failIfUnchanged := false }) [I, Header, Env.setVar, g, hCode, List.append_assoc]
    all_goals omega
  have hLoop := Spec.forRangeZero "direct.t" "direct.m" I a.data.m 160 hmB
    (fun σ h => h.2.1) (fun σ h => h.1.2.2.2.1) hStep
  have hLoad := CandidateFrameSliceRAM.loadFrame_spec B "direct.source" (caseWords a) (by omega) hW
  have hInitial : code ((«prefix» a 0).instructions 0) = [0,0,0,0,0,1] := by
    simp [«prefix»,code,RationalPostorderExpressions.Expr.instructions,Instruction.words,encodeRational]
  have hFinal : expression a.data a.mode a.left a.right a.own a.target =
      if valid a.data a.mode a.left a.right a.own a.target then «prefix» a a.data.m else .literal (-1) := by
    have hTake : (List.ofFn (fun item : Fin a.data.m =>
        RationalPostorderExpressions.Expr.mul (.literal (a.data.values a.left item))
          (.literal (coefficient a.data a.mode a.left a.right a.own a.target item)))).take a.data.m =
        List.ofFn (fun item : Fin a.data.m =>
          RationalPostorderExpressions.Expr.mul (.literal (a.data.values a.left item))
            (.literal (coefficient a.data a.mode a.left a.right a.own a.target item))) :=
      List.take_of_length_le (by simpa only [List.length_ofFn] using (Nat.le_refl a.data.m))
    simp only [expression,«prefix»,hTake]
  have hFinalSize := prefix_size a a.data.m (Nat.le_refl _)
  clear * - a B Header I hLoop hLoad hPrepare hInitial hFinal hFinalSize hBig hmB hmL
  intro σ hσ
  subst σ
  unfold program seqs emit smallLiteral V A C
  run_vcg [hLoad,hPrepare,hLoop]
  all_goals try clear hLoad hPrepare hLoop
  all_goals run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let ids ← goal.withContext do
      let mut ids : Array Lean.FVarId := #[]
      for decl in (← Lean.getLCtx) do
        if decl.type.consumeMData.isAppOf ``Lax808846Proofs.Reasoning.Run then
          ids := ids.push decl.fvarId
      pure ids
    let mut goal := goal
    for id in ids do
      goal ← Lax808846Proofs.Reasoning.RunVCG.dropRun goal (Lean.mkFVar id)
    Lean.Elab.Tactic.replaceMainGoal [goal]
  all_goals simp_all (config := { failIfUnchanged := false }) [I, Header, extent, initEnv, Env.setVar, hInitial, hFinal,
    request, RationalPostorderRAM.words, RationalPostorderExpressions.Expr.inputWords,
    inputWords, RationalPostorderExpressions.Expr.instructions, hFinalSize,
    code, Instruction.words, encodeRational, List.append_assoc]
  all_goals try split_ifs at *
  all_goals simp_all (config := { failIfUnchanged := false })
  all_goals omega

theorem prepare_finitePolytime:FinitePolytime (fun a:Case=>encode (caseWords a))
    (fun a:RationalPostorderRAM.TreeInput=>encode (RationalPostorderRAM.words a)) request := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec caseWords RationalPostorderRAM.words request
    program extent exponent instructions (fun a=>200*(caseWords a).length+1000)
  · intro a
    simp only [exponent, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    positivity
  · exact program_spec
  · intro a w hw
    have hL := Lax109476Proofs.WordSolverSize.length_le_bitSize (caseWords a)
    have hPower : bitSize (caseWords a) + 1 ≤ (bitSize (caseWords a) + 1)^4 :=
      Nat.le_pow (by decide)
    rcases List.mem_cons.mp hw with rfl | hw
    · apply hL.trans_lt
      apply (Nat.lt_two_pow_self (n := bitSize (caseWords a))).trans_le
      apply Nat.pow_le_pow_right (by decide)
      simp only [PolynomialBaseProgramTM2.base, exponent, eval_mul, eval_C,
        eval_pow, eval_add, eval_X, eval_one]
      omega
    · apply (Nat.lt_size_self w).trans_le
      apply Nat.pow_le_pow_right (by decide)
      have h := Lax109476Proofs.WordSolverSize.member_size_le hw
      simp only [PolynomialBaseProgramTM2.base, exponent, eval_mul, eval_C,
        eval_pow, eval_add, eval_X, eval_one]
      omega
  · intro a
    have hL := Lax109476Proofs.WordSolverSize.length_le_bitSize (caseWords a)
    have hPower : bitSize (caseWords a) + 1 ≤ (bitSize (caseWords a) + 1)^4 :=
      Nat.le_pow (by decide)
    simp only [instructions, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    omega

private def flagPlan:NaturalWordFrame.Plan:=[.emitWord (.literal 1),.emitSlice (.literal 0) .length]

/-- Actual exact scalar bit, equal to the original optional-witness test. -/
theorem finitePolytime:FinitePolytime (fun a:Case=>encode (caseWords a)) encode
    (fun a=>[if accepted a then 1 else 0]) := by
  have hv:=LaxFiniteSubstitution.comp prepare_finitePolytime RationalPostorderRAM.finitePolytime
  have hp:FinitePolytime (fun q:ℚ=>encode (encodeRational q))
      (fun a:SpernerRationalFlagTM2.Case=>encode (SpernerRationalFlagTM2.words a)) (fun q=>⟨1,q⟩):=by
    apply NaturalWordFrame.finitePolytime_of_valid encodeRational SpernerRationalFlagTM2.words _ flagPlan
    · intro q; simp [flagPlan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval]
    · intro q; simp [flagPlan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,
        NaturalWordFrame.Expr.eval,SpernerRationalFlagTM2.words]
  have h:=LaxFiniteSubstitution.comp (LaxFiniteSubstitution.comp hv hp) SpernerRationalFlagTM2.finitePolytime
  apply PolytimeDomainTransport.finiteChangeOutput h
  intro a
  change encode ([if 0 ≤ (request a).1.eval 0 then 1 else 0] : List ℕ) =
    encode [if accepted a then 1 else 0]
  have hBit := congrArg (fun b : Bool => encode ([if b then 1 else 0] : List ℕ))
    (expression_flag a)
  simpa only [decide_eq_true_eq] using hBit

end FairDivision.FE.SpernerDirectFairnessScalarTM2
