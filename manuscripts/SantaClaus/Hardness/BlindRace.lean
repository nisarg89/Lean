import SantaClaus.Hardness.BlindTime
import SantaClaus.Hardness.FixedChoice

/-! Nonuniform speedup for every fixed positive exponent and a uniform certified race. -/
noncomputable section
namespace SantaClaus.Trial
open Filter
open scoped Classical

variable {α : ℕ → ℝ} (B : Builder)

include B in
theorem fixed_speedup (hs : Subpower α) (h : Probe α false) (η : ℝ) (hη : 0 < η) :
    ∃ (M : Machine) (D : ℕ), ∀ G : CliqueInput, 2 ≤ G.k → G.k ≤ G.V →
      Decision M (cliqueBits G) (IsCliqueYes G) ((G.V : ℝ)^(η * G.k + D)) := by
  obtain ⟨E,h₀,he⟩ := ready B hs
  obtain ⟨M,C,d,run⟩ := fixed_call B h h₀
  obtain ⟨U,hU⟩ := price B E C d
  obtain ⟨t,ht,hp⟩ := ((eventually_ge_atTop 1).and
    ((pace_limit B d).eventually (gt_mem_nhds hη))).exists
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventually_ge_atTop t).and (he t ht))
  obtain ⟨P,D,hP⟩ := selector K t
  obtain ⟨A,hA⟩ := exists_nat_ge (max (D:ℝ) (max (U t) (U 1 + pace B d 1 * K)))
  obtain ⟨hD,hU₁,hU₂⟩ := show (D:ℝ) ≤ A ∧ U t ≤ A ∧ U 1 + pace B d 1 * K ≤ A from
    by simpa only [max_le_iff] using hA
  refine ⟨compose P M,A+2,?_⟩
  intro G hk hg
  let j := selected K t G.k
  have hw := hk.trans hg
  have hn : (graph G).k = G.k := by
    change (normal G).k = G.k
    simp [normal,show 1 ≤ G.k by omega,hg]
  have hj : 1 ≤ j ∧ j ≤ max 1 G.k ∧ Ready B α E j G.k ∧
      U j + pace B d j * G.k ≤ η * G.k + (A:ℝ) := by
    unfold j selected
    split
    · rename_i h
      obtain ⟨hl,hr⟩ := hK _ h
      refine ⟨ht,hl.trans (le_max_right _ _),hr,?_⟩
      rw [add_comm (U t)]
      exact add_le_add (mul_le_mul_of_nonneg_right hp.le (by positivity)) hU₁
    · rename_i h
      refine ⟨le_rfl,le_max_left _ _,h₀ _,?_⟩
      have hu : 0 ≤ pace B d 1 := by unfold pace slope; positivity
      have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge h) : (G.k:ℝ) ≤ K) hu
      exact ((add_le_add_right h₂ _).trans hU₂).trans (le_add_of_nonneg_left (by positivity))
  have hr : Ready B α E (countAt graph (G,j)) (graph G).k := by
    rw [count_exact _ hg hj.1 hj.2.1,hn]
    exact hj.2.2.1
  have hb := hU G hg j hj.1 hj.2.1
  rw [max_eq_right hw] at hb
  have hg' := (run (G,j) hr).mono hb
  rw [Nat.cast_add,Nat.cast_ofNat,←add_assoc]
  exact ⟨_,selection_time hw (hP G hk hg) hg'
    (hD.trans (le_add_of_nonneg_left (by positivity))) hj.2.2.2,decide_eq_true_iff⟩

include B in
theorem verified_speedup (hs : Subpower α) (h : Probe α true) : CliqueFast := by
  obtain ⟨M,f,hf,hl,run⟩ := fast_blind B hs h
  exact clique_fast ⟨M,f,hf,hl,fun G hg => (run G hg).2 (.inr rfl)⟩

end SantaClaus.Trial
