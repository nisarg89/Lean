import SantaClaus.Hardness.TrialDriver
import Algorithms.SC.Race

/-! A common time scale and machine for the race over admissible group counts. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity
open scoped Classical

variable {X : Type} {raw : X → Word} {s : X → Source}

def indexed (raw : X → Word) (z : X × ℕ) := searchInput (raw z.1) z.2

def countAt (s : X → Source) (z : X × ℕ) := min (s z.1).k (max 1 z.2)

theorem indexed_read (R : Read raw s (fun x => (s x).k) 6) :
    Nonempty (Read (indexed raw) (fun z => s z.1) (countAt s) 6) := by
  have hf : UnaryFn frameSize := UnaryFn.leadingTrueLength id_mem_FP
  have hk := R.k_fp.comp searchBody_fp
  refine ⟨⟨R.bits ∘ searchBody, R.k ∘ searchBody, R.V ∘ searchBody,
    fun w => min (R.k (searchBody w)) (max 1 (frameSize w)),
    mem_FP_comp searchBody_fp R.bits_fp,hk,R.V_fp.comp searchBody_fp,
    hk.min ((UnaryFn.const 1).max hf),?_,?_,?_,?_,fun z => R.degree z.1,
    fun z => R.valid z.1,fun z => R.positive z.1,
    fun z => le_min (R.start z.1) (le_max_left _ _),fun _ => min_le_left _ _⟩⟩ <;>
    intro z <;> simp only [Function.comp_apply,indexed,countAt,(searchBody_input _ _).1,
      (searchBody_input _ _).2,R.bits_eq,R.k_eq,R.V_eq]

theorem race {T : Scale (X × ℕ)} {b : X → Bool}
    (hl : T.Small (fun z => (indexed raw z).length))
    (h : T.Call (indexed raw) (fun z => [b z.1])) :
    T.Call (fun z => raw z.1) (fun z => [b z.1]) := by
  obtain ⟨M,t,ht,run⟩ := h
  obtain ⟨P,C,d,hP⟩ := deterministicRace M
  have hsize : T.Small (fun z => (raw z.1).length + (z.2:ℝ)) := by
    apply hl.mono
    intro z
    simp only [indexed,searchInput,List.length_append,List.length_replicate,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    linarith
  have hpos (z) : 0 ≤ t z := le_trans (Nat.cast_nonneg _) (run z).length_le
  refine ⟨P,_,(hsize.add ht).poly (fun z => add_nonneg (by positivity) (hpos z)) C d,?_⟩
  intro z
  exact hP _ z.2 _ _ (fun j _ _ hj => .inr (hj.unique (run (z.1,j)))) (run z)

variable (B : Builder) (e g δ : ℕ → ℕ) (p : ℕ → ℝ)

def weight (s : Source) (L t : ℕ) :=
  let b := parameter (a := 6) B t
  (L:ℝ) + δ b + 1 + cost B.C (height (a := 6) B e s t) (p b) (g b)

theorem weight_one (s : Source) (L t : ℕ) : 1 ≤ weight B e g δ p s L t := by
  unfold weight cost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

def scaleAt (raw : X → Word) (s : X → Source) : Scale (X × ℕ) where
  bound z := weight B e g δ p (s z.1) (indexed raw z).length (countAt s z)
  one z := weight_one _ _ _ _ _ (s z.1) _ _

theorem run_race {u v : SizeMode} (R : Read raw s (fun x => (s x).k) 6)
    (F : Family u v e g p) (he : Computable e) (chk : Check) :
    ∃ δ : ℕ → ℕ, (scaleAt B e g δ p raw s).Call (fun z => raw z.1)
      (fun z => [decide (s z.1).yes]) := by
  obtain ⟨R'⟩ := indexed_read R
  obtain ⟨δ,_,run⟩ := decide_source B R' F he chk
  let T := scaleAt B e g δ p raw s
  have hl : T.Small (fun z => (indexed raw z).length) := by
    apply T.self.mono
    intro z
    dsimp only [T,scaleAt,weight,cost]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one)
      (by positivity)
  refine ⟨δ,race (b := fun x => decide (s x).yes) hl (run T hl ?_ ?_)⟩
  · apply T.self.mono
    intro z
    dsimp only [T,scaleAt,weight,cost]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) zero_le_one)
      (by positivity)
  · apply T.self.mono
    intro z
    dsimp only [T,scaleAt,weight]
    exact le_add_of_nonneg_left (by positivity)

end SantaClaus.Trial
