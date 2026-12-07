import FairDivision.Definitions
import ArithmeticPrograms.Rational.RationalPostorderDenotation
import ArithmeticPrograms.Machines.RationalPostorderTM2
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices

/-!
# Exact finite witnesses for intrinsic EF11 and swap envy-freeness

This verifier checks the uncapped inequalities in the final theorem.
Optional deletion code zero means none and code g+1 means item g. EF11
allows the two deletions independently; a swap either uses neither item
(the original comparison already holds) or uses one actual item from each
bundle. No balance, residual cap, Pareto witness, or generic-position premise
is used in the equivalences below.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerDirectFairness

open FairDivision FairDivision.Optimization RationalPostorderExpressions
open Lax109476.RationalEncoding

structure Input where
  n : ℕ
  m : ℕ
  positive : 0<n
  values : Fin n→Fin m→ℚ
  allocation : Allocation n m

def words (a:Input):List ℕ:=[a.n,a.m]++Lax109476Proofs.WordDecoding.encodeRows a.values++
  (List.ofFn fun g=>(a.allocation g).val)

abbrev Deletion (a:Input):=Fin (a.m+1)

def deletionSet (a:Input) (h:Deletion a):Finset (Fin a.m):=
  if hz:h.val=0 then ∅ else {⟨h.val-1,by omega⟩}

def deleted (a:Input) (i:Fin a.n) (h:Deletion a):ℚ:=
  if hz:h.val=0 then 0 else a.values i ⟨h.val-1,by omega⟩

def allowed (a:Input) (i:Fin a.n) (h:Deletion a):Prop:=
  h.val=0 ∨ ∃g:Fin a.m,h.val=g.val+1 ∧ a.allocation g=i

instance (a:Input) (i:Fin a.n) (h:Deletion a):Decidable (allowed a i h):=by
  unfold allowed
  infer_instance

def value (a:Input) (i j:Fin a.n):ℚ:=∑g∈bundle a.allocation j,a.values i g

def coefficient (a:Input) (mode:Fin 2) (i j:Fin a.n) (h g:Deletion a) (item:Fin a.m):ℚ:=
  (if a.allocation item=i then 1 else 0)-(if a.allocation item=j then 1 else 0)+
    (if mode.val=0 then 1 else 2)*
      ((if g.val=item.val+1 then 1 else 0)-(if h.val=item.val+1 then 1 else 0))

def valid (a:Input) (mode:Fin 2) (i j:Fin a.n) (h g:Deletion a):Prop:=
  allowed a i h ∧ allowed a j g ∧
    (mode.val=0 ∨ (h.val=0 ∧ g.val=0) ∨ (0<h.val ∧ 0<g.val))

instance (a:Input) (mode:Fin 2) (i j:Fin a.n) (h g:Deletion a):Decidable (valid a mode i j h g):=by
  unfold valid
  infer_instance

def score (a:Input) (mode:Fin 2) (i j:Fin a.n) (h g:Deletion a):ℚ:=
  value a i i-value a i j+(if mode.val=0 then 1 else 2)*(deleted a i g-deleted a i h)

/-- Invalid optional deletions are encoded by the fixed false comparison -1. -/
def expression (a:Input) (mode:Fin 2) (i j:Fin a.n) (h g:Deletion a):RationalPostorderExpressions.Expr:=
  if valid a mode i j h g then
    (List.ofFn fun item:Fin a.m=>Expr.mul (.literal (a.values i item))
      (.literal (coefficient a mode i j h g item))).foldl Expr.add (.literal 0)
  else .literal (-1)

structure Case where
  data : Input
  mode : Fin 2
  left : Fin data.n
  right : Fin data.n
  own : Deletion data
  target : Deletion data

def caseWords (a:Case):List ℕ:=[a.mode.val,a.left.val,a.right.val,a.own.val,a.target.val]++words a.data

def request (a:Case):RationalPostorderRAM.TreeInput:=
  (expression a.data a.mode a.left a.right a.own a.target,0)

def accepted (a:Case):Bool:=decide (valid a.data a.mode a.left a.right a.own a.target ∧
  0 ≤ score a.data a.mode a.left a.right a.own a.target)

theorem allowed_iff_delete (a:Input) (i:Fin a.n) (h:Deletion a):
    allowed a i h↔CanDeleteOne (deletionSet a h) (bundle a.allocation i):=by
  by_cases hz : h.val = 0
  · simp [allowed, deletionSet, hz, CanDeleteOne]
  · let selected : Fin a.m := ⟨h.val - 1, by omega⟩
    have hSet : deletionSet a h = {selected} := by
      simp [deletionSet, hz, selected]
    have hAllowed : allowed a i h ↔ a.allocation selected = i := by
      simp only [allowed, hz, false_or]
      constructor
      · rintro ⟨g, hCode, hOwner⟩
        have hItem : g = selected := by
          apply Fin.ext
          change g.val = h.val - 1
          omega
        simpa only [hItem] using hOwner
      · intro hOwner
        refine ⟨selected, ?_, hOwner⟩
        change h.val = (h.val - 1) + 1
        omega
    rw [hAllowed, hSet]
    simp [CanDeleteOne, bundle]

theorem deletion_complete (a:Input) (D:Finset (Fin a.m)) (hD:D.card≤1):
    ∃h:Deletion a,deletionSet a h=D:=by
  by_cases hz:D=∅
  · exact ⟨0,by simp [deletionSet,hz]⟩
  · have hc:0<D.card:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
    obtain ⟨g,rfl⟩:=Finset.card_eq_one.mp (by omega : D.card=1)
    exact ⟨⟨g.val+1,by omega⟩,by simp [deletionSet]⟩

theorem deleted_sum (a:Input) (i:Fin a.n) (h:Deletion a):
    (∑g∈deletionSet a h,a.values i g)=deleted a i h:=by
  by_cases hz:h.val=0 <;> simp [deletionSet,deleted,hz]

theorem sdiff_value (a:Input) (i j:Fin a.n) (h:Deletion a) (hh:allowed a j h):
    (∑g∈bundle a.allocation j\deletionSet a h,a.values i g)=value a i j-deleted a i h:=by
  have hsubset:deletionSet a h⊆bundle a.allocation j:=(allowed_iff_delete a j h).mp hh |>.1
  apply eq_sub_iff_add_eq.mpr
  simpa only [value,deleted_sum] using
    (Finset.sum_sdiff (f := fun g => a.values i g) hsubset)

/-- Optional unary deletion codes select precisely their physical item. -/
private theorem deletion_indicator (a : Input) (i : Fin a.n) (h : Deletion a) :
    (∑ item : Fin a.m,if h.val = item.val+1 then a.values i item else 0) =
      deleted a i h := by
  by_cases hz : h.val = 0
  · simp [deleted,hz]
  · let selected : Fin a.m := ⟨h.val-1,by omega⟩
    have hSelected (item : Fin a.m) : h.val = item.val+1 ↔ item = selected := by
      constructor
      · intro hVal
        apply Fin.ext
        dsimp [selected]
        omega
      · intro hItem
        subst item
        dsimp [selected]
        omega
    simp_rw [hSelected]
    simp [deleted,hz,selected]

theorem score_sum (a:Input) (mode:Fin 2) (i j:Fin a.n) (h g:Deletion a):
    ∑item:Fin a.m,a.values i item*coefficient a mode i j h g item=score a mode i j h g:=by
  have hExpand (item : Fin a.m) :
      a.values i item * coefficient a mode i j h g item =
        (if a.allocation item = i then a.values i item else 0) -
        (if a.allocation item = j then a.values i item else 0) +
        (if mode.val = 0 then 1 else 2) *
          ((if g.val = item.val+1 then a.values i item else 0) -
            (if h.val = item.val+1 then a.values i item else 0)) := by
    unfold coefficient
    split_ifs <;> ring
  simp_rw [hExpand]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [deletion_indicator a i g,deletion_indicator a i h]
  simp only [score,value,bundle,Finset.sum_filter]

private theorem fold_eval (es:List RationalPostorderExpressions.Expr) (start:RationalPostorderExpressions.Expr):
    (es.foldl Expr.add start).eval 0=start.eval 0+(es.map (fun e=>e.eval 0)).sum:=by
  induction es generalizing start with
  | nil=>simp only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
  | cons e es ih=>
      rw [List.foldl_cons,ih]
      simp only [Expr.eval,List.map_cons,List.sum_cons,add_assoc]

theorem expression_flag (a:Case):
    decide (0≤(request a).1.eval 0)=accepted a:=by
  have hEval : (request a).1.eval 0 =
      if valid a.data a.mode a.left a.right a.own a.target then
        score a.data a.mode a.left a.right a.own a.target else -1 := by
    unfold request expression
    split_ifs with hv
    · rw [fold_eval]
      simpa only [Expr.eval,List.map_ofFn,Function.comp_apply,List.sum_ofFn,zero_add] using
        (score_sum a.data a.mode a.left a.right a.own a.target)
    · rfl
  rw [hEval]
  by_cases hv:valid a.data a.mode a.left a.right a.own a.target
  · simp [accepted,hv]
  · simp [accepted,hv]

/-- Exact ordinary EF11, with no capped residual sufficient condition. -/
theorem ef11_iff (a:Input):
    IsEF11 (additiveAsBundleValue (fun i g=>(a.values i g:ℝ))) a.allocation ↔
      ∀i j:Fin a.n,∃h g:Deletion a,valid a 0 i j h g ∧ 0 ≤ score a 0 i j h g:=by
  constructor
  · intro hEF i j
    obtain ⟨C,G,hC,hG,hFair⟩:=hEF i j
    obtain ⟨h,rfl⟩:=deletion_complete a C hC.2
    obtain ⟨g,rfl⟩:=deletion_complete a G hG.2
    have hh:allowed a i h:=(allowed_iff_delete a i h).mpr hC
    have hg:allowed a j g:=(allowed_iff_delete a j g).mpr hG
    refine ⟨h,g,⟨hh,hg,Or.inl rfl⟩,?_⟩
    have hFairQ:(∑item∈bundle a.allocation j\deletionSet a g,a.values i item)≤
        ∑item∈bundle a.allocation i\deletionSet a h,a.values i item:=by
      change (∑ item ∈ bundle a.allocation j \ deletionSet a g,
        (a.values i item : ℝ)) ≤
          ∑ item ∈ bundle a.allocation i \ deletionSet a h,
            (a.values i item : ℝ) at hFair
      exact_mod_cast hFair
    rw [sdiff_value a i j g hg,sdiff_value a i i h hh] at hFairQ
    simp [score]
    linarith
  · intro hEF i j
    obtain ⟨h,g,hValid,hScore⟩:=hEF i j
    refine ⟨deletionSet a h,deletionSet a g,(allowed_iff_delete a i h).mp hValid.1,
      (allowed_iff_delete a j g).mp hValid.2.1,?_⟩
    have hQ:(∑item∈bundle a.allocation j\deletionSet a g,a.values i item)≤
        ∑item∈bundle a.allocation i\deletionSet a h,a.values i item:=by
      rw [sdiff_value a i j g hValid.2.1,sdiff_value a i i h hValid.1]
      simp [score] at hScore
      linarith
    change (∑ item ∈ bundle a.allocation j \ deletionSet a g,
      (a.values i item : ℝ)) ≤
        ∑ item ∈ bundle a.allocation i \ deletionSet a h, (a.values i item : ℝ)
    exact_mod_cast hQ

private theorem exchanged_value (a:Input) (i j:Fin a.n) (h g:Fin a.m)
    (hij:i≠j) (hh:a.allocation h=i) (hg:a.allocation g=j):
    (∑item∈insert g ((bundle a.allocation i).erase h),a.values i item)=value a i i-a.values i h+a.values i g ∧
    (∑item∈insert h ((bundle a.allocation j).erase g),a.values i item)=value a i j-a.values i g+a.values i h:=by
  have hhi:h∈bundle a.allocation i:=by simp [bundle,hh]
  have hgj:g∈bundle a.allocation j:=by simp [bundle,hg]
  have hgi:g∉bundle a.allocation i:=by simp [bundle,hg,Ne.symm hij]
  have hhj:h∉bundle a.allocation j:=by simp [bundle,hh,hij]
  constructor
  · rw [Finset.sum_insert (by simp [hgi]),Finset.sum_erase_eq_sub hhi]
    simp [value]; ring
  · rw [Finset.sum_insert (by simp [hhj]),Finset.sum_erase_eq_sub hgj]
    simp [value]; ring

/-- Exact swap fairness. The no-envy branch is represented by both codes zero. -/
theorem swap_iff (a:Input):
    IsSwapEF (fun i g=>(a.values i g:ℝ)) a.allocation ↔
      ∀i j:Fin a.n,∃h g:Deletion a,valid a 1 i j h g ∧ 0 ≤ score a 1 i j h g:=by
  constructor
  · intro hSwap i j
    rcases hSwap i j with hNo|⟨h,hh,g,hg,hFair⟩
    · refine ⟨0,0,by simp [valid,allowed],?_⟩
      have hQ:value a i j≤value a i i:=by
        unfold value
        change (∑ item ∈ bundle a.allocation j, (a.values i item : ℝ)) ≤
          ∑ item ∈ bundle a.allocation i, (a.values i item : ℝ) at hNo
        exact_mod_cast hNo
      simpa [score,deleted] using sub_nonneg.mpr hQ
    · by_cases hij:i=j
      · subst j; exact ⟨0,0,by simp [valid,allowed],by simp [score,deleted]⟩
      · have hh':a.allocation h=i:=by simpa [bundle] using hh
        have hg':a.allocation g=j:=by simpa [bundle] using hg
        have hv:=exchanged_value a i j h g hij hh' hg'
        refine ⟨⟨h.val+1,by omega⟩,⟨g.val+1,by omega⟩,
          ⟨Or.inr ⟨h,rfl,hh'⟩,Or.inr ⟨g,rfl,hg'⟩,Or.inr (Or.inr (by simp))⟩,?_⟩
        have hQ:(∑item∈insert h ((bundle a.allocation j).erase g),a.values i item)≤
          ∑item∈insert g ((bundle a.allocation i).erase h),a.values i item:=by
          change (∑ item ∈ insert h ((bundle a.allocation j).erase g),
            (a.values i item : ℝ)) ≤
              ∑ item ∈ insert g ((bundle a.allocation i).erase h),
                (a.values i item : ℝ) at hFair
          exact_mod_cast hFair
        rw [hv.1,hv.2] at hQ
        simp [score,deleted]
        linarith
  · intro hSwap i j
    by_cases hij:i=j
    · subst j; exact Or.inl le_rfl
    obtain ⟨h,g,hValid,hScore⟩:=hSwap i j
    rcases hValid.2.2 with hFalse|⟨hh,hg⟩|⟨hh,hg⟩
    · norm_num at hFalse
    · left
      have hNonnegative : 0 ≤ value a i i - value a i j := by
        simpa [score,deleted,hh,hg] using hScore
      have hQ : value a i j ≤ value a i i := sub_nonneg.mp hNonnegative
      unfold value at hQ
      change (∑ item ∈ bundle a.allocation j, (a.values i item : ℝ)) ≤
        ∑ item ∈ bundle a.allocation i, (a.values i item : ℝ)
      exact_mod_cast hQ
    · obtain ⟨hi,hhi,hAi⟩:=hValid.1.resolve_left (by omega)
      obtain ⟨gj,hgj,hAj⟩:=hValid.2.1.resolve_left (by omega)
      refine Or.inr ⟨hi,by simp [bundle,hAi],gj,by simp [bundle,hAj],?_⟩
      have hv:=exchanged_value a i j hi gj hij hAi hAj
      have hQ:(∑item∈insert hi ((bundle a.allocation j).erase gj),a.values i item)≤
          ∑item∈insert gj ((bundle a.allocation i).erase hi),a.values i item:=by
        rw [hv.1,hv.2]
        simp [score,deleted,hhi,hgj] at hScore
        linarith
      change (∑ item ∈ insert hi ((bundle a.allocation j).erase gj),
        (a.values i item : ℝ)) ≤
          ∑ item ∈ insert gj ((bundle a.allocation i).erase hi), (a.values i item : ℝ)
      exact_mod_cast hQ

end FairDivision.FE.SpernerDirectFairness
