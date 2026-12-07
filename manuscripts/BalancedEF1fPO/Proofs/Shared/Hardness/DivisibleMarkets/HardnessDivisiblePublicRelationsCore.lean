import FairDivision.Markets.Matching.HardnessMatchingBasics
import ArithmeticPrograms.Rational.RationalTableReconstruction
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessIntegerWordPromises
import FairDivision.Computation.Optimization.Convexity.PromiseTotalization

/-!
# Intrinsic divisible search relations and their public promises

These are the single shared semantic definitions used by the reduction and
by promised-input existence. Their original namespaces and statements are
unchanged; the executable market constructor is imported separately.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.DivisiblePublicRelations

open ExpandedPublicSourcePromises

/-- Direct fractional envy comparison in the paper's goods/cost convention. -/
def fair {A : ℕ} (chores : Bool) (ε : ℝ)
    (v x : Fin A→Fin A→ℝ) : Prop :=
  if chores then ∀i j,crossValue (fun a g=>-v a g) x i i≤
    (1+ε)*crossValue (fun a g=>-v a g) x i j
  else ∀i j,crossValue v x i j≤(1+ε)*crossValue v x i i

/-- Intrinsic rational witness relation. Canonical rational matrix words
represent every rational matrix; their exact equality is the output codec. -/
def accepted (chores : Bool) (ε : ℝ) (input answer : List Bool) : Prop :=
  match FairDivision.FE.decodeRationalInstancePrefix input with
  | none=>False
  | some ⟨A,m,(v,suffix)⟩=>suffix=[] ∧ ∃(hA:0<A)(hSquare:m=A),
      ∃x:Fin A→Fin A→ℚ,
        answer=FairDivision.FE.rationalInstanceBits x ∧
        IsMatchingPO (fun i g=>(v i (Fin.cast hSquare.symm g):ℝ)) (fun i g=>(x i g:ℝ)) ∧
        fair chores ε (fun i g=>(v i (Fin.cast hSquare.symm g):ℝ)) (fun i g=>(x i g:ℝ))

def goodsEF (T : ℕ) (ε : ℝ) (input answer : List Bool) : Prop :=
  PositiveIntegerThreeValueWord T input ∧ accepted false ε input answer

def choresEF (T : ℕ) (ε : ℝ) (input answer : List Bool) : Prop :=
  NegativeIntegerThreeValueWord T input ∧ accepted true ε input answer

/-- A public divisible problem has equally many agents and unit-supply
items. The alphabet promise alone would also allow nonsquare tables. -/
def squareWord (input : List Bool) : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∃ v : Fin A → Fin A → ℚ,
    input = FairDivision.FE.rationalInstanceBits v

def goodsValid (T : ℕ) (ε : ℝ) (input : List Bool) : Prop :=
  0 < T ∧ 0 ≤ ε ∧ PositiveIntegerThreeValueWord T input ∧ squareWord input

def choresValid (T : ℕ) (ε : ℝ) (input : List Bool) : Prop :=
  0 < T ∧ 0 ≤ ε ∧ NegativeIntegerThreeValueWord T input ∧ squareWord input

/-- Only the off-promise behavior changes; every valid answer is still the
same rational fractional allocation with the same exact real PO predicate. -/
def publicGoodsEF (T : ℕ) (ε : ℝ) : List Bool → List Bool → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize (goodsValid T ε) (goodsEF T ε)

def publicChoresEF (T : ℕ) (ε : ℝ) : List Bool → List Bool → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize (choresValid T ε) (choresEF T ε)

theorem accepted_on_table {A : ℕ} (hA:0<A) (v:Fin A→Fin A→ℚ)
    (chores:Bool) (ε:ℝ) (answer:List Bool) :
    accepted chores ε (FairDivision.FE.rationalInstanceBits v) answer ↔
      ∃x:Fin A→Fin A→ℚ,answer=FairDivision.FE.rationalInstanceBits x ∧
        IsMatchingPO (fun i g=>(v i g:ℝ)) (fun i g=>(x i g:ℝ)) ∧
        fair chores ε (fun i g=>(v i g:ℝ)) (fun i g=>(x i g:ℝ)) := by
  unfold accepted
  rw [show FairDivision.FE.decodeRationalInstancePrefix (FairDivision.FE.rationalInstanceBits v)=
      some ⟨A,A,(v,[])⟩ by simpa using FairDivision.FE.decodeRationalInstancePrefix_append v []]
  constructor
  · rintro ⟨_,hA',hSquare,x,hWord,hPO,hFair⟩
    exact ⟨x,hWord,by simpa using hPO,by simpa using hFair⟩
  · rintro ⟨x,hWord,hPO,hFair⟩
    exact ⟨rfl,hA,rfl,x,hWord,hPO,hFair⟩

end FairDivision.FE.Hardness.DivisiblePublicRelations
