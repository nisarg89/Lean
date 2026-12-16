import Algorithms.SC.ClockedCode
import Algorithms.SC.Search
import Algorithms.SC.Classes

/-! Compilation of an arbitrary total computable natural-number function,
with a computable running-time bound and no complexity hypothesis on the function. -/
namespace SantaClaus
open Complexity Nat.Partrec

def budgetTrial (c : Code) (w : Word) : Word :=
  let k := (w.takeWhile id).length
  List.replicate (resultCode (Code.evaln k c (w.drop (k+1)).length)) true

theorem budgetTrial_fp (c : Code) : budgetTrial c ∈ FP := by
  have hk := UnaryFn.leadingTrueLength id_mem_FP
  have hx := UnaryFn.length (drop_mem_FP id_mem_FP (hk.add (UnaryFn.const 1)))
  exact (unary_evaln c hk hx).mem_FP

theorem firstBudget {f : ℕ → ℕ} (c : Code) (h : ∀ n, c.eval n = Part.some (f n)) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ n, 2 ≤ b n ∧
      (∀ j, 2 ≤ j → j < b n → budgetTrial c (searchInput (List.replicate n true) j) = []) ∧
      budgetTrial c (searchInput (List.replicate n true) (b n)) =
        List.replicate (f n + 1) true := by
  let P (x i : ℕ) := (Code.evaln (i+2) c x).isSome = true
  have hp : ComputablePred (fun q : ℕ × ℕ => P q.1 q.2) := by
    have k : Primrec (fun q : ℕ × ℕ => q.2 + 2) := Primrec.nat_add.comp Primrec.snd (Primrec.const 2)
    have r := Code.primrec_evaln.comp ((k.pair (Primrec.const c)).pair Primrec.fst)
    exact (Primrec.eq.comp (Primrec.option_isSome.comp r) (Primrec.const true)).computablePred
  have he (x : ℕ) : ∃ i, P x i := by
    have hx : f x ∈ c.eval x := by simp [h]
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hx
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨f x, Code.evaln_mono (Nat.le_add_right k 2) hk⟩⟩
  let b (x : ℕ) := Nat.find (he x) + 2
  have hb : Computable b := Primrec.nat_add.to_comp.comp (Computable.find hp he) (Computable.const 2)
  have trial (n i : ℕ) :
      budgetTrial c (searchInput (List.replicate n true) i) =
        List.replicate (resultCode (Code.evaln i c n)) true := by
    have hl : ((searchInput (List.replicate n true) i).takeWhile id).length = i := by
      rw [searchInput, List.takeWhile_append_of_pos (by simp)]
      simp
    unfold budgetTrial
    rw [hl]
    simp [searchInput, show i + (n+1) - (i+1) = n by omega]
  refine ⟨b,hb,fun n => ⟨Nat.le_add_left 2 _, ?_, ?_⟩⟩
  · intro j hj hj'
    have hh : ¬ P n (j-2) := Nat.find_min (he n) (by unfold b at hj'; omega)
    simp only [P, Nat.sub_add_cancel hj] at hh
    rw [trial]
    cases heq : Code.evaln j c n <;> simp [heq, resultCode] at hh ⊢
  · obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (he n))
    have hy' := Code.evaln_sound (x := y) hy
    rw [h, Part.mem_some_iff] at hy'
    rw [trial, show Code.evaln (b n) c n = Option.some y from hy, hy']
    rfl

theorem computable_machine {f : ℕ → ℕ} (hf : Computable f) :
    ∃ (M : Machine) (T : ℕ → ℕ), Computable T ∧ ∀ n,
      Runs M (List.replicate n true) (List.replicate (f n) true) (T n) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  obtain ⟨b,hb,hb'⟩ := firstBudget (f := f) c (fun n => congrFun hc n)
  obtain ⟨M,C,d,hM⟩ := runs_of_fp (budgetTrial_fp c)
  have drop1 : (fun w : Word => w.drop 1) ∈ FP := drop_mem_FP id_mem_FP (UnaryFn.const 1)
  obtain ⟨D,E,e,hD⟩ := runs_of_fp drop1
  let B (n : ℕ) := C * (n + b n + 2)^d
  let T (n : ℕ) := 3 + b n * (3*(n + b n + 1) + 2*B n + 4) +
    (f n+1) + 1 + E * ((f n+1)+1)^e
  have hT : Computable T := by
    unfold T B
    repeat' first
      | exact hf
      | exact hb
      | exact Computable.id
      | exact Computable.const _
      | apply Primrec.nat_add.to_comp.comp
      | apply Primrec.nat_mul.to_comp.comp
      | apply computable_natPow
  refine ⟨compose (sequentialSearch M) D,T,hT,fun n => ?_⟩
  let x := List.replicate n true
  let y := List.replicate (f n+1) true
  obtain ⟨h0,h1,h2⟩ := hb' n
  have trial (i : ℕ) (hi : i ≤ b n) :
      Runs M (searchInput x i) (budgetTrial c (searchInput x i)) (B n) := by
    apply (hM _).mono
    have hle : (searchInput x i).length + 1 ≤ n + b n + 2 := by
      simp only [searchInput, x, List.length_append, List.length_cons, List.length_replicate]
      omega
    exact_mod_cast Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle d)
  have hs : Runs (sequentialSearch M) x y (searchTime x.length (b n) (B n)) := by
    apply sequentialSearch_runs h0 (by simp [y])
    · intro i hi hl
      rw [← h1 i hi hl]
      exact trial i hl.le
    · rw [← show budgetTrial c (searchInput x (b n)) = y from h2]
      exact trial _ le_rfl
  have hdrop := hD y
  change Runs D (List.replicate (f n+1) true)
    ((List.replicate (f n+1) true).drop 1) _ at hdrop
  rw [List.drop_replicate, Nat.add_sub_cancel] at hdrop
  apply (hs.comp hdrop).mono
  simp only [searchTime,x,y,List.length_replicate,T]
  push_cast
  exact le_rfl

end SantaClaus
