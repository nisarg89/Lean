import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericBlockDescriptors
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-!
# Ordered finite-sum descriptor lists

The market writer visits each local class consecutively.  These lemmas
make the order assertion precise: the list indexed by Mathlib's
`finSumFinEquiv` is the append of the two component lists.  They are
independent of the FE valuation and so can be reused for both row and
column descriptors.  Source staged under the no-build instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketDescriptorOrdinalList

universe u v w

/-- `finSumFinEquiv` is an *ordered* equivalence, not merely a cardinality
bijection: all left entries precede all right entries. -/
theorem ofFn_finSumFinEquiv {α : Type u} {m k : ℕ}
    (f : Fin m ⊕ Fin k → α) :
    List.ofFn (fun i : Fin (m + k) => f (finSumFinEquiv.symm i)) =
      List.ofFn (fun i : Fin m => f (.inl i)) ++
        List.ofFn (fun i : Fin k => f (.inr i)) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, finSumFinEquiv_symm_apply_castAdd]
  · simp only [Fin.append_right, finSumFinEquiv_symm_apply_natAdd]

/-- Ordered concatenation remains valid when the two finite classes are
represented by arbitrary equivalences with their ordinal ranges. -/
theorem ofFn_sumCongr {A : Type v} {B : Type w} {α : Type u}
    {m k : ℕ} (ea : A ≃ Fin m) (eb : B ≃ Fin k)
    (f : A ⊕ B → α) :
    List.ofFn (fun i : Fin (m + k) =>
      f (((ea.sumCongr eb).trans finSumFinEquiv).symm i)) =
      List.ofFn (fun i : Fin m => f (.inl (ea.symm i))) ++
        List.ofFn (fun i : Fin k => f (.inr (eb.symm i))) := by
  let e : (A ⊕ B) ≃ Fin (m + k) :=
    (ea.sumCongr eb).trans finSumFinEquiv
  change List.ofFn (fun i => f (e.symm i)) = _
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : e (Sum.inl (ea.symm j)) = Fin.castAdd k j := by
      simp [e, Equiv.sumCongr]
    rw [Fin.append_left, ← hj, e.symm_apply_apply]
  · have hj : e (Sum.inr (eb.symm j)) = Fin.natAdd m j := by
      simp [e, Equiv.sumCongr]
    rw [Fin.append_right, ← hj, e.symm_apply_apply]

/-- A constant local class gives the same descriptor at every ordinal. -/
theorem ofFn_const_block {α : Type u} (m : ℕ) (a : α) :
    List.ofFn (fun _ : Fin m => a) = List.replicate m a :=
  List.ofFn_const m a

/-- `finRange.map` and `ofFn` enumerate the identical ordinal table. -/
theorem map_finRange_eq_ofFn {α : Type u} {m : ℕ}
    (f : Fin m → α) :
    (List.finRange m).map f = List.ofFn f :=
  (List.ofFn_eq_map).symm

end MarketDescriptorOrdinalList
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness
namespace MarketDescriptorOrdinalList

/-- Right-associated ordinal concatenation of five finite classes. -/
def orderedSum5 {A B C D E : Type*}
    {a b c d e : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b)
    (ec : C ≃ Fin c) (ed : D ≃ Fin d) (ee : E ≃ Fin e) :
    (A ⊕ B ⊕ C ⊕ D ⊕ E) ≃
      Fin (a + (b + (c + (d + e)))) :=
  (ea.sumCongr
    ((eb.sumCongr
      ((ec.sumCongr ((ed.sumCongr ee).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv)).trans
    finSumFinEquiv

/-- Right-associated ordinal concatenation of six finite classes. -/
def orderedSum6 {A B C D E F : Type*}
    {a b c d e f : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b)
    (ec : C ≃ Fin c) (ed : D ≃ Fin d) (ee : E ≃ Fin e)
    (ef : F ≃ Fin f) :
    (A ⊕ B ⊕ C ⊕ D ⊕ E ⊕ F) ≃
      Fin (a + (b + (c + (d + (e + f))))) :=
  (ea.sumCongr (orderedSum5 eb ec ed ee ef)).trans finSumFinEquiv

/-- The five-way finite equivalence enumerates exact append order. -/
theorem ofFn_orderedSum5 {A B C D E : Type*} {α : Type*}
    {a b c d e : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b)
    (ec : C ≃ Fin c) (ed : D ≃ Fin d) (ee : E ≃ Fin e)
    (f : A ⊕ B ⊕ C ⊕ D ⊕ E → α) :
    List.ofFn (fun i => f ((orderedSum5 ea eb ec ed ee).symm i)) =
      List.ofFn (fun i : Fin a => f (.inl (ea.symm i))) ++
      List.ofFn (fun i : Fin b => f (.inr (.inl (eb.symm i)))) ++
      List.ofFn (fun i : Fin c => f (.inr (.inr (.inl (ec.symm i))))) ++
      List.ofFn (fun i : Fin d => f (.inr (.inr (.inr (.inl (ed.symm i)))))) ++
      List.ofFn (fun i : Fin e => f (.inr (.inr (.inr (.inr (ee.symm i)))))) := by
  unfold orderedSum5
  rw [ofFn_sumCongr ea
    ((eb.sumCongr
      ((ec.sumCongr ((ed.sumCongr ee).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv) f]
  rw [ofFn_sumCongr eb
    ((ec.sumCongr ((ed.sumCongr ee).trans finSumFinEquiv)).trans
      finSumFinEquiv) (fun x => f (.inr x))]
  rw [ofFn_sumCongr ec ((ed.sumCongr ee).trans finSumFinEquiv)
    (fun x => f (.inr (.inr x)))]
  rw [ofFn_sumCongr ed ee (fun x => f (.inr (.inr (.inr x))))]
  simp only [List.append_assoc]

/-- The six-way finite equivalence enumerates exact append order. -/
theorem ofFn_orderedSum6 {A B C D E F : Type*} {α : Type*}
    {a b c d e f : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b)
    (ec : C ≃ Fin c) (ed : D ≃ Fin d) (ee : E ≃ Fin e)
    (ef : F ≃ Fin f)
    (g : A ⊕ B ⊕ C ⊕ D ⊕ E ⊕ F → α) :
    List.ofFn (fun i => g ((orderedSum6 ea eb ec ed ee ef).symm i)) =
      List.ofFn (fun i : Fin a => g (.inl (ea.symm i))) ++
      List.ofFn (fun i : Fin b => g (.inr (.inl (eb.symm i)))) ++
      List.ofFn (fun i : Fin c => g (.inr (.inr (.inl (ec.symm i))))) ++
      List.ofFn (fun i : Fin d => g (.inr (.inr (.inr (.inl (ed.symm i)))))) ++
      List.ofFn (fun i : Fin e => g (.inr (.inr (.inr (.inr (.inl (ee.symm i))))))) ++
      List.ofFn (fun i : Fin f => g (.inr (.inr (.inr (.inr (.inr (ef.symm i))))))) := by
  unfold orderedSum6
  rw [ofFn_sumCongr ea (orderedSum5 eb ec ed ee ef) g]
  rw [ofFn_orderedSum5 eb ec ed ee ef (fun x => g (.inr x))]
  simp only [List.append_assoc]

/-- Transporting an ordered ordinal list across an equality of counts
cannot change its entries. -/
theorem ofFn_finCongr {A : Type*} {α : Type*}
    {m k : ℕ} (e : A ≃ Fin m) (h : m = k) (f : A → α) :
    List.ofFn (fun i : Fin k => f ((e.trans (finCongr h)).symm i)) =
      List.ofFn (fun i : Fin m => f (e.symm i)) := by
  subst k
  rfl

end MarketDescriptorOrdinalList
end FairDivision.FE.Hardness
