import SantaClaus.Hardness.BlindDriver
import SantaClaus.Hardness.Sweep

/-! A common sublinear exponent on the trials that can release an answer. -/
noncomputable section
namespace SantaClaus.Trial
open Filter
open scoped Classical

variable (B : Builder) {α : ℕ → ℝ} {both : Bool}

def pace (d t : ℕ) := (d:ℝ) * slope B (fun _ => 0) t

theorem pace_limit (d : ℕ) : Tendsto (pace B d) atTop (nhds 0) := by
  have hp : Tendsto (fun b : ℕ => (0:ℝ) / (b:ℝ)^(1/6:ℝ)) atTop (nhds 0) := by
    simp
  have hh := (slope_limit B (fun _ => 0) hp).const_mul (d:ℝ)
  rw [mul_zero] at hh
  exact hh

theorem count_exact (G : CliqueInput) (hg : G.k ≤ G.V) {t : ℕ}
    (ht : 1 ≤ t) (hk : t ≤ max 1 G.k) : countAt graph (G,t) = t := by
  have hu : t ≤ (graph G).k := by
    change t ≤ (normal G).k
    unfold normal
    split
    · omega
    · simp only [tiny]
      omega
  simp only [countAt,max_eq_right ht,min_eq_right hu]

theorem price (E C d : ℕ) :
    ∃ U : ℕ → ℝ, ∀ (G : CliqueInput), G.k ≤ G.V → ∀ t : ℕ,
      1 ≤ t → t ≤ max 1 G.k →
      (C:ℝ) * (trialScale B E).bound (G,t)^d ≤
        ((max 2 G.V:ℕ):ℝ)^(U t+pace B d t*G.k) := by
  choose! U hU using fun (t : ℕ) (ht : 1 ≤ t) =>
    weight_bound B (fun _ => 0) (fun _ => E) (fun _ => 0) (fun _ => 0) C d t ht le_rfl
  refine ⟨U,?_⟩
  intro G hg t ht hk
  have hw : 2 ≤ max 2 G.V := le_max_left _ _
  have hv : G.V ≤ max 2 G.V := le_max_right _ _
  have hc := count_exact G hg ht hk
  simp only [trialScale,scaleAt,indexed,hc,searchInput,List.length_append,
    List.length_replicate,List.length_cons]
  apply hU t ht _ _ _ _ hw (le_max_left _ _) _ _ (graph_range G).2.2.1
  · apply ((graph_length G).2 hg).trans
    have hl := Nat.pow_le_pow_left (by omega : G.V+1 ≤ 2*(max 2 G.V)) 2
    nlinarith
  · change max 1 (normal G).V ≤ max 2 G.V
    unfold normal
    split
    · omega
    · simp [tiny]
  · rw [←hc]
    exact min_le_left _ _

include B in
theorem fast_blind (hs : Subpower α) (h : Probe α both) :
    ∃ (M : Machine) (f : ℕ → ℝ), (∀ n, 0 ≤ f n) ∧
      Tendsto (fun n : ℕ => f n / n) atTop (nhds 0) ∧
      ∀ G : CliqueInput, G.k ≤ G.V →
        (∃ t, Decision M (cliqueBits G) (IsCliqueYes G) t) ∧
        (IsCliqueYes G ∨ both = true →
          Runs M (cliqueBits G) [decide (IsCliqueYes G)] (((max 2 G.V:ℕ):ℝ)^f G.k)) := by
  obtain ⟨E,h₀,he⟩ := ready B hs
  obtain ⟨M,C,d,run⟩ := race_masked B h h₀
  obtain ⟨U,hU⟩ := price B E C d
  let D (n t : ℕ) := 1 ≤ t ∧ t ≤ max 1 n ∧ (t = 1 ∨ Ready B α E t n)
  have ha (n : ℕ) : ∃ t, t ≤ n+1 ∧ D n t :=
    ⟨1,by omega,le_rfl,le_max_left _ _,.inl rfl⟩
  have hd (t : ℕ) (ht : 1 ≤ t) : ∀ᶠ n in atTop, D n t := by
    filter_upwards [eventually_ge_atTop t,he t ht] with n hn hr
    exact ⟨ht,hn.trans (le_max_right _ _),.inr hr⟩
  obtain ⟨f,hf,hl,hu⟩ := finite_min U _ D ha hd (pace_limit B d)
  refine ⟨M,f,hf,hl,?_⟩
  intro G hg
  constructor
  · have h1 : AnswerAt B α both E (G,1) := .inl
      (count_exact G hg le_rfl (le_max_left _ _))
    exact ⟨_,_,run (G,1) h1,decide_eq_true_iff⟩
  · intro hp
    obtain ⟨t,⟨ht,hk,hr⟩,hb⟩ := hu G.k
    have h1 : AnswerAt B α both E (G,t) := by
      unfold AnswerAt
      rw [count_exact G hg ht hk]
      rcases hr with h | h
      · exact .inl h
      · by_cases h0 : G.k = 0
        · exact .inl (by omega)
        have hn : (graph G).k = G.k := by
          change (normal G).k = _
          simp [normal,show 1 ≤ G.k by omega,hg]
        exact .inr ⟨hn.symm ▸ h,hp⟩
    apply (run (G,t) h1).mono
    have hw : (1:ℝ) ≤ (max 2 G.V:ℕ) := by
      exact_mod_cast (show 1 ≤ max 2 G.V by omega)
    exact (hU G hg t ht hk).trans (Real.rpow_le_rpow_of_exponent_le hw hb)

end SantaClaus.Trial
