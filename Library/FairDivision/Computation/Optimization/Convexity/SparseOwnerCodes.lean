import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP

/-! A bounded list of explicit item/owner changes to an arbitrary default allocation. -/
set_option autoImplicit false
namespace FairDivision.Optimization.SparseOwnerCodes
open Complexity Complexity.Tactic.PolyTime
def digit (c b j : ℕ) := c/(min (b^j) (c+1))%b
def entry (n m code j : ℕ) := digit code (n*m+1) j
abbrev acceptsItem (n m c g j : ℕ) := 0<entry n m c j ∧ (entry n m c j-1)%m=g
def slot (n m k c g : ℕ) := (List.range k).findIdx fun j=>decide (acceptsItem n m c g j)
def owner (n m k c g default : ℕ) :=
  let j:=slot n m k c g
  if j<k then (entry n m c j-1)/m%n else default
private theorem digit_eq {b k : ℕ} (xs : Fin k→Fin b) (j : Fin k) :
    digit (finFunctionFinEquiv xs) b j=(xs j).val := by
  let c := (finFunctionFinEquiv xs).val
  have hd : c/(min (b^j.val) (c+1))=c/b^j.val := by
    by_cases h : b^j.val≤c+1
    · rw [min_eq_left h]
    · simp [min_eq_right (by omega : c+1≤b^j.val),Nat.div_eq_of_lt (by omega : c<b^j.val)]
  change c/(min (b^j.val) (c+1))%b=(xs j).val
  rw [hd]
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply xs) j)
theorem cover {n m k : ℕ} (target fallback : Fin m→Fin n)
    (few : (Finset.univ.filter (fun g=>target g≠fallback g)).card≤k) :
    ∃ c<(n*m+1)^k, ∀g : Fin m, owner n m k c g (fallback g)=target g := by
  classical
  let S := Finset.univ.filter (fun g=>target g≠fallback g)
  let E := Fintype.equivFin S
  let item (j : Fin k) (h : j.val<S.card) : Fin m := (E.symm ⟨j.val,by simpa using h⟩).val
  let encode (g : Fin m) : Fin (n*m+1) := ⟨1+(g.val+m*(target g).val),by
    have h := (finProdFinEquiv (target g,g)).isLt
    change g.val+m*(target g).val<n*m at h
    omega⟩
  let xs (j : Fin k) : Fin (n*m+1) := if h : j.val<S.card then encode (item j h) else 0
  let c := finFunctionFinEquiv xs
  have atj (j : Fin k) : entry n m c j=(xs j).val := digit_eq xs j
  have entryHit (j : Fin k) (h : j.val<S.card) :
      0<entry n m c j ∧ (entry n m c j-1)%m=(item j h).val ∧ (entry n m c j-1)/m=(target (item j h)).val := by
    rw [atj]
    simp only [xs,dif_pos h,encode,Nat.add_sub_cancel_left]
    have hg := (item j h).isLt
    have hm : 0<m := by omega
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hg,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hg]
  refine ⟨c,c.isLt,?_⟩
  intro g
  let u := slot n m k c g
  have chosen (h : u<k) : acceptsItem n m c g u := by
    have ht : (List.range k).findIdx (fun j=>decide (acceptsItem n m c g j))<(List.range k).length := by simpa [u,slot] using h
    simpa [u,slot] using (List.findIdx_getElem (w:=ht))
  by_cases hu : u<k
  · let j : Fin k := ⟨u,hu⟩
    have h := chosen hu
    change 0<entry n m c j ∧ (entry n m c j-1)%m=g.val at h
    have hj : j.val<S.card := by
      by_contra hn
      have z : entry n m c j=0 := by rw [atj]; simp [xs,hn]
      omega
    have e := entryHit j hj
    have eq : item j hj=g := Fin.ext (e.2.1.symm.trans h.2)
    change (if u<k then (entry n m c j-1)/m%n else (fallback g).val)=(target g).val
    rw [if_pos hu,e.2.2,eq,Nat.mod_eq_of_lt (target g).isLt]
  · have eq : target g=fallback g := by
      by_contra diff
      have mem : g∈S := by simp [S,diff]
      let idx := E ⟨g,mem⟩
      have hidx : idx.val<S.card := by simpa using idx.isLt
      let j : Fin k := ⟨idx.val,lt_of_lt_of_le hidx few⟩
      have eg : item j hidx=g := by exact congrArg Subtype.val (E.symm_apply_apply ⟨g,mem⟩)
      have e := entryHit j hidx
      have ok : acceptsItem n m c g j := ⟨e.1,eg ▸ e.2.1⟩
      have present : ∃ j∈List.range k, decide (acceptsItem n m c g j)=true := ⟨j,List.mem_range.mpr j.isLt,by simpa using ok⟩
      exact hu (by simpa [u,slot] using List.findIdx_lt_length_of_exists present)
    change (if u<k then _ else (fallback g).val)=(target g).val
    rw [if_neg hu,eq]

theorem extra {n m : ℕ} (target fallback : Fin m→Fin n) (winners : Fin m→Finset (Fin n))
    (ht : ∀g,target g∈winners g) (hf : ∀g,fallback g∈winners g) :
    (Finset.univ.filter (fun g=>target g≠fallback g)).card≤∑g,((winners g).card-1) := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro g _
  by_cases h : target g=fallback g
  · simp [h]
  · have card := Finset.one_lt_card.mpr ⟨target g,ht g,fallback g,hf g,h⟩
    simp [h]
    omega

theorem owner_unary {n m k c g d : List Bool→ℕ}
    (hn : UnaryFn n) (hm : UnaryFn m) (hk : UnaryFn k) (hc : UnaryFn c) (hg : UnaryFn g) (hd : UnaryFn d) :
    UnaryFn (fun z=>owner (n z) (m z) (k z) (c z) (g z) (d z)) := by
  have ent {n m c i : List Bool→ℕ} (hn : UnaryFn n) (hm : UnaryFn m) (hc : UnaryFn c) (hi : UnaryFn i) :
      UnaryFn (fun z=>entry (n z) (m z) (c z) (i z)) := by
    let B := (hn.mul hm).add (UnaryFn.const 1)
    exact (hc.div (B.powMin hi (hc.add (UnaryFn.const 1)))).mod B
  have f := Cobham.fstBlock_mem_FP
  have e := ent (hn.comp f) (hm.comp f) (hc.comp f) UnaryFn.index
  have hit := (FPPred.lt (UnaryFn.const 0) e).and (FPPred.eq ((e.sub (UnaryFn.const 1)).mod (hm.comp f)) (hg.comp f))
  have hs : UnaryFn (fun z=>slot (n z) (m z) (k z) (c z) (g z)) := by
    apply (hk.find hit).of_eq
    intro z
    simp [slot,acceptsItem]
  exact UnaryFn.ite (FPPred.lt hs hk) ((((ent hn hm hc hs).sub (UnaryFn.const 1)).div hm).mod hn) hd

end FairDivision.Optimization.SparseOwnerCodes
