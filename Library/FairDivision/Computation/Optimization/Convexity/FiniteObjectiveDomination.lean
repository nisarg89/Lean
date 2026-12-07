import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Recover a unique optimum from domination of every rational linear objective by a finite family. -/
set_option autoImplicit false
namespace FairDivision.Optimization.FiniteObjectiveDomination

def value {ι : Type*} [Fintype ι] (c x : ι → ℚ) : ℚ := ∑ i,c i*x i

theorem on_face {ι : Type*} [Fintype ι] (S : Finset (ι → ℚ)) (x c d : ι → ℚ)
    (round : ∀ a, ∃ y ∈ S, value a x ≤ value a y)
    (best : ∀ y ∈ S, value c y ≤ value c x) :
    ∃ y ∈ S, value c y = value c x ∧ value d x ≤ value d y := by
  classical
  let F:=value c
  let G:=value d
  let term (y : ι → ℚ) := |G y-G x| / |F x-F y|
  let K:=1+∑ y∈S,term y
  have scale (u : ι → ℚ) : value (fun i => K*c i+d i) u = K*F u + G u := by
    simp only [value,F,G,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  obtain ⟨y,hy,dom⟩ := round (fun i => K*c i+d i)
  rw [scale,scale] at dom
  have hF : F y = F x := by
    by_contra ne
    have lt : F y < F x := lt_of_le_of_ne (best y hy) ne
    have hpos := sub_pos.mpr lt
    have pos (t : ι → ℚ) : 0≤term t := div_nonneg (abs_nonneg _) (abs_nonneg _)
    have bound : term y≤∑ j∈S,term j := Finset.single_le_sum (s:=S) (fun j _ => pos j) hy
    have strict : |G y-G x| / (F x-F y) < K := by
      change |G y-G x| / |F x-F y| ≤ _ at bound
      rw [abs_of_pos hpos] at bound
      dsimp only [K]; linarith
    have hgap := (div_lt_iff₀ hpos).mp strict
    have hdiff := (le_abs_self (G y-G x)).trans_lt hgap
    linarith only [dom,hdiff]
  exact ⟨y,hy,hF,by rw [hF] at dom; linarith only [dom]⟩

theorem mem_of_injective {ι : Type*} [Fintype ι] (S : Finset (ι → ℚ)) (x c : ι → ℚ)
    (round : ∀ a, ∃ y ∈ S, value a x ≤ value a y)
    (best : ∀ y ∈ S, value c y ≤ value c x)
    (inj : Set.InjOn (value c) (S : Set (ι → ℚ))) : x∈S := by
  classical
  obtain ⟨u,hu,eq,_⟩:=on_face S x c 0 round best
  have test (d : ι → ℚ) : value d x≤value d u := by
    obtain ⟨y,hy,fy,hd⟩:=on_face S x c d round best
    have same : y=u := inj hy hu (fy.trans eq.symm)
    simpa only [same] using hd
  have e : x=u := by
    funext i
    let d (k : ι) : ℚ := if k=i then 1 else 0
    have read (t : ι → ℚ) : value d t=t i := by
      simp [value,d,ite_mul]
    have negRead (t : ι → ℚ) : value (fun k => -d k) t= -t i := by
      simp only [value,neg_mul,Finset.sum_neg_distrib]
      exact congrArg Neg.neg (read t)
    exact le_antisymm (by simpa only [read] using test d)
      (by simpa only [negRead,neg_le_neg_iff] using test (fun k => -d k))
  simpa only [e] using hu

end FairDivision.Optimization.FiniteObjectiveDomination
