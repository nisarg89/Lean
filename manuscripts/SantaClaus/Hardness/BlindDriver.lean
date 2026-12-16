import SantaClaus.Hardness.BlindTrial
import SantaClaus.Hardness.CliqueRead

/-! Masked decisions with a terminating fallback. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity Filter
open scoped Classical

variable {α : ℕ → ℝ} {both : Bool} (B : Builder) {E : ℕ}

def trialScale (E : ℕ) :=
  scaleAt B (fun _ => E) (fun _ => 0) (fun _ => 0) (fun _ => 0) cliqueBits graph

abbrev TestIndex := CliqueInput × ℕ

theorem raw_small (E : ℕ) :
    (trialScale B E).Small (fun z => (indexed cliqueBits z).length) := by
  apply (trialScale B E).self.mono
  intro z
  dsimp only [trialScale,scaleAt,weight,cost]
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one)
    (by positivity)

theorem masked (h : Probe α both) (h₀ : ∀ k, Ready B α E 1 k) :
    ∃ y : TestIndex → Word, (trialScale B E).Call (indexed cliqueBits) y ∧
      ∀ z, Active B α both E (countAt graph z) (graph z.1) (y z) := by
  obtain ⟨R₀⟩ := graph_read
  obtain ⟨R⟩ := indexed_read R₀
  let T := trialScale B E
  let t := countAt graph
  let H (z : TestIndex) := height (a := 6) B (fun _ => E) (graph z.1) (t z)
  have ht := bits_mem_FP R.count_fp
  have hh := bits_mem_FP (budget_fp B.C₀ B.C 6 R.k_fp R.V_fp R.count_fp (UnaryFn.const E))
  have hprep : T.Call (indexed cliqueBits) (fun z => prepared (graph z.1) (t z) (H z) (t z)) := by
    apply Scale.fp (raw_small B E) (Cobham.appendFn_mem_FP (frame_fp ht)
      (Cobham.appendFn_mem_FP (frame_fp R.bits_fp) (Cobham.appendFn_mem_FP (frame_fp ht)
        (Cobham.appendFn_mem_FP (frame_fp hh) (constFn_mem_FP [])))))
    intro z
    simp only [R.count_eq,R.k_eq,R.V_eq,R.bits_eq]
    rfl
  have hc : T.Small (fun z => (2:ℝ)^(B.C*(H z:ℝ))) := by
    apply T.self.mono
    intro z
    apply (cost_lo B.C (H z) (le_refl 0) 0).trans
    dsimp only [T,trialScale,scaleAt,weight]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨w,h₁,hw⟩ := with_source hprep (constructor_run B R (fun _ => E)) hc
  obtain ⟨M,C,d,run⟩ := h
  choose y hy hv using fun z => release_call B h₀ (R.start z) (R.stop z)
    (R.positive z) (R.degree z) (hw z) run
  have h₂ := Scale.fp h₁.size frameRest_fp (b := w) (fun _ => (frame_split _ _).2)
  have h₃ : T.Call w y := by
    refine ⟨_,_,?_,hy⟩
    simpa only [Nat.cast_one] using
      (h₂.size.poly (fun _ => Nat.cast_nonneg _) C d).add (T.const 1)
  exact ⟨_,(h₁.extend (h₂.trans h₃)).map release_fp (fun _ => rfl),hv⟩

def AnswerAt (α : ℕ → ℝ) (both : Bool) (E : ℕ) (z : TestIndex) :=
  countAt graph z = 1 ∨ Ready B α E (countAt graph z) (graph z.1).k ∧
    (IsCliqueYes z.1 ∨ both = true)

theorem race_masked (h : Probe α both) (h₀ : ∀ k, Ready B α E 1 k) :
    ∃ (M : Machine) (C d : ℕ), ∀ z : TestIndex, AnswerAt B α both E z →
      Runs M (cliqueBits z.1) [decide (IsCliqueYes z.1)] (C * (trialScale B E).bound z ^ d) := by
  obtain ⟨y,⟨M,t,ht,run⟩,hy⟩ := masked B h h₀
  obtain ⟨P,C,d,hP⟩ := deterministicRace M
  let T := trialScale B E
  have hl : T.Small (fun z => (cliqueBits z.1).length + (z.2:ℝ)) := by
    apply (raw_small B E).mono
    intro z
    simp only [indexed,searchInput,List.length_append,List.length_replicate,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    linarith
  have hn (z) : 0 ≤ t z := le_trans (Nat.cast_nonneg _) (run z).length_le
  obtain ⟨K,r,hK⟩ := (hl.add ht).poly (fun z => add_nonneg (by positivity) (hn z)) C d
  refine ⟨P,K,r,?_⟩
  intro z hz
  apply Runs.mono _ (hK z)
  rw [←decide_eq_decide.mpr (graph_yes _)]
  apply hP
  · intro j w u h
    rw [h.unique (run (z.1,j))]
    exact (hy (z.1,j)).1
  · have ha := (hy z).2 (by simpa only [AnswerAt,graph_yes] using hz)
    rw [←ha]
    exact run z

theorem fixed_call (h : Probe α both) (h₀ : ∀ k, Ready B α E 1 k) :
    ∃ (M : Machine) (C d : ℕ), ∀ z : TestIndex,
      Ready B α E (countAt graph z) (graph z.1).k →
      Runs M (indexed cliqueBits z) [decide (IsCliqueYes z.1)] (C * (trialScale B E).bound z ^ d) := by
  obtain ⟨y,hy,hv⟩ := masked B h h₀
  have hf : (fun w : Word => [w[0]?.getD false]) ∈ FP := by
    have he (b : Bool) : (if b then [true] else [false]) = [b] := by cases b <;> rfl
    simpa only [id_eq,he] using (FPPred.getBit id_mem_FP (UnaryFn.const 0)).ite_mem_FP
      (constFn_mem_FP [true]) (constFn_mem_FP [false])
  obtain ⟨M,C,d,run⟩ := (hy.map hf (c := fun z => [(y z)[0]?.getD false]) (fun _ => rfl)).time
  refine ⟨M,C,d,?_⟩
  intro z hz
  have h := run z
  by_cases hp : IsCliqueYes z.1
  · have he := (hv z).2 (.inr ⟨hz,.inl ((graph_yes _).mpr hp)⟩)
    simpa only [he,List.getElem?_cons_zero,Option.getD_some,graph_yes] using h
  · rcases (hv z).1 with he | he <;> simpa [he,graph_yes,hp] using h

end SantaClaus.Trial
