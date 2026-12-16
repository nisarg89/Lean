import SantaClaus.Hardness.GridRead
import SantaClaus.Hardness.SweepBounds

/-! Uniform sublinear exponents in Clique and its row-constrained variant. -/
noncomputable section
namespace SantaClaus.Trial
open Filter
open scoped Classical

variable {u v : SizeMode} {e g : ℕ → ℕ} {p : ℕ → ℝ} (B : Builder)

include B in
theorem race_fast {X : Type} {raw : X → Word} {s : X → Source}
    (k W : X → ℕ) (L : X → Prop) (R : Read raw s (fun x => (s x).k) 6)
    (F : Family u v e g p) (he : Computable e)
    (hp : Tendsto (fun b : ℕ => p b / (b:ℝ)^(1/6:ℝ)) atTop (nhds 0)) (chk : Check)
    (bounds : ∀ x, L x → 2 ≤ W x ∧ (s x).V ≤ W x ∧
      max 1 (k x) ≤ (s x).k ∧ (s x).k ≤ k x + 2 ∧ (raw x).length ≤ 128*(W x)^2) :
    Fast raw (fun x => (s x).yes) k W L := by
  obtain ⟨δ,hδ⟩ := run_race B e g p R F he chk
  obtain ⟨M,C,d,run⟩ := hδ.time
  choose! U hU using fun (t : ℕ) (ht : 1 ≤ t) =>
    weight_bound B p e g δ C d t ht (F.positive _ (accuracy_pos B.pos ht))
  have hr : Tendsto (fun t => d * slope B p t) atTop (nhds 0) := by
    simpa only [mul_zero] using (slope_limit B p hp).const_mul (d:ℝ)
  apply sweep raw (fun x => (s x).yes) k W M U _ (fun n t => 1 ≤ t ∧ t ≤ max 1 n)
    (fun n => ⟨1,by omega,le_rfl,le_max_left _ _⟩) _ hr (fun x hx => (bounds x hx).1)
  · intro x hx t h
    obtain ⟨hw,hv,hk₀,hk,hl⟩ := bounds x hx
    have ht := h.2.trans hk₀
    have hc : countAt s (x,t) = t := by
      simp only [countAt,max_eq_right h.1,min_eq_right ht]
    apply (run (x,t)).mono
    simp only [scaleAt,indexed,hc,searchInput,List.length_append,
      List.length_replicate,List.length_cons]
    exact hU t h.1 _ _ _ _ hw (R.positive x) hv ht hk hl
  · intro t ht
    filter_upwards [eventually_ge_atTop t] with n hn
    exact ⟨ht,hn.trans (le_max_right _ _)⟩

include B in
theorem from_accuracy (he : Computable e) (h : AccuracyScheme u v e g p)
    (hp : Tendsto (fun b : ℕ => p b / (b:ℝ)^(1/6:ℝ)) atTop (nhds 0)) (chk : Check) :
    CliqueFast ∧ GridFast := by
  obtain ⟨F⟩ := scheme (e := e) h (fun _ _ => Nat.lt_two_pow_self.le)
  constructor
  · obtain ⟨R⟩ := graph_read
    have hG := race_fast B CliqueInput.k (fun G => max 2 G.V) (fun G => G.k ≤ G.V)
      R F he hp chk
    apply clique_fast
    have hg : (fun G => (graph G).yes) = IsCliqueYes := funext fun G => propext (graph_yes G)
    rw [←hg]
    apply hG
    intro G h
    have hw : 2 ≤ max 2 G.V := le_max_left _ _
    have hv : G.V ≤ max 2 G.V := le_max_right _ _
    refine ⟨hw,?_,?_,(graph_range G).2.2.1,((graph_length G).2 h).trans ?_⟩
    · change max 1 (normal G).V ≤ max 2 G.V
      unfold normal
      split
      · omega
      · simp [tiny]
    · change max 1 G.k ≤ (normal G).k
      unfold normal
      split
      · omega
      · simp only [tiny]
        omega
    · have hl := Nat.pow_le_pow_left (by omega : G.V+1 ≤ 2*(max 2 G.V)) 2
      nlinarith
  · obtain ⟨R⟩ := grid_read
    apply grid_fast
    apply race_fast B _ _ _ R F he hp chk
    intro x _
    exact ⟨le_max_left _ _,(grid_range x).2.2.2,(grid_range x).1,(grid_range x).2.1,
      (grid_length x).2⟩

end SantaClaus.Trial
