import Algorithms.SC.SearchFP
import Algorithms.SC.PaddedTest
import SantaClaus.Hardness.ScanControl

/-! A deterministic choice of the first sufficient simulation budget. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity
open scoped Classical

def FamilyFP (B : Word → ℕ → Word) :=
  ∀ {x : Word → Word} {j : Word → ℕ}, x ∈ FP → UnaryFn j →
    (fun z => B (x z) (j z)) ∈ FP

def Checks (P : Word → ℕ → Prop) :=
  ∀ {x : Word → Word} {j : Word → ℕ}, x ∈ FP → UnaryFn j →
    FPPred (fun z => P (x z) (j z))

def firstValid (P : Word → ℕ → Prop) (x : Word) (j : ℕ) :=
  (List.range (j+1)).findIdx (fun i => decide (P x i))

def searchPlan (P : Word → ℕ → Prop) (w : Word) :=
  let b := firstValid P (searchBody w) (frameSize w)
  if b ≤ frameSize w then tapePlan b b else []

theorem searchPlan_fp {P : Word → ℕ → Prop} (hp : Checks P) : searchPlan P ∈ FP := by
  have hn := (UnaryFn.leadingTrueLength id_mem_FP).add (UnaryFn.const 1)
  have hg := hp (mem_FP_comp Cobham.fstBlock_mem_FP searchBody_fp) UnaryFn.index
  have hb : UnaryFn (fun w => firstValid P (searchBody w) (frameSize w)) := by
    apply (hn.find hg).of_eq
    intro w
    simp only [firstValid,frameSize,id_eq,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  have hf := frame_fp hb.mem_FP
  have hw := Cobham.appendFn_mem_FP hf (Cobham.appendFn_mem_FP hf (constFn_mem_FP []))
  exact (FPPred.le hb (UnaryFn.leadingTrueLength id_mem_FP)).ite_mem_FP hw (constFn_mem_FP [])

theorem searchPlan_exact (P : Word → ℕ → Prop) (x : Word) (h : ∃ i, P x i) (j : ℕ) :
    searchPlan P (searchInput x j) =
      if Nat.find h ≤ j then tapePlan (Nat.find h) (Nat.find h) else [] := by
  simp only [searchPlan,(searchBody_input _ _).1,(searchBody_input _ _).2]
  unfold firstValid
  by_cases hj : Nat.find h ≤ j
  · have he : (List.range (j+1)).findIdx (fun i => decide (P x i)) = Nat.find h := by
      apply (List.findIdx_eq (by simpa using Nat.lt_succ_of_le hj)).mpr
      simp only [List.getElem_range,decide_eq_true_eq,decide_eq_false_iff_not]
      exact ⟨Nat.find_spec h,fun _ hk => Nat.find_min h hk⟩
    rw [he]
  · have he : (List.range (j+1)).findIdx (fun i => decide (P x i)) = j+1 := by
      exact (List.findIdx_eq_length.mpr fun k hk =>
        decide_eq_false (Nat.find_min h (by have := List.mem_range.mp hk;omega))).trans
          List.length_range
    simp [he,hj]

theorem plan_machine {P : Word → ℕ → Prop} (hp : Checks P) :
    ∃ (M : Machine) (D r : ℕ), ∀ (x : Word) (n : ℕ), 2 ≤ n → P x n →
      ∃ i, P x i ∧ Runs M x (tapePlan i i) (D*((x.length:ℝ)+n+1)^r) := by
  obtain ⟨M,D,r,run⟩ := searchPolynomial (searchPlan_fp hp)
  refine ⟨M,D,r,?_⟩
  intro x n hn h
  have hx : ∃ i, P x i := ⟨n,h⟩
  refine ⟨Nat.find hx,Nat.find_spec hx,run x _ n hn (by simp [tapePlan,pack,frame]) ?_ ?_⟩
  · intro j
    rw [searchPlan_exact P x hx j]
    split <;> simp
  · rw [searchPlan_exact P x hx n,ite_eq_left (Nat.find_min' hx h)]

end SantaClaus.Sparse
