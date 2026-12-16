import SantaClaus.Applications.RandomContracts
import SantaClaus.Hardness.AccuracyTrials
import Algorithms.SC.TrialRace

/-! A single random program achieves the per-trial mean bounds simultaneously. -/
noncomputable section
namespace SantaClaus
open Complexity Trial Filter
open scoped ENNReal

def RandomPlan {X : Type} (T : Scale X) (raw : X → Word) (P : X → Prop) : Prop :=
  ∃ (B : Machine) (M : RandomMachine) (check : Word → Bool) (w : X → Word) (t : X → ℝ),
    (fun z => [check z]) ∈ FP ∧ T.Small t ∧
    ∀ x, Runs B (raw x) (w x) (t x) ∧ TrialClaim M check (P x) (w x) (t x)

def RandomRun {X : Type} (T : Scale (X × ℕ)) (raw : X → Word) (P : X → Prop) : Prop :=
  ∃ (M : RandomMachine) (C d : ℕ), ∀ z : X × ℕ,
    MeanTime M (raw z.1) ≤ ENNReal.ofReal (C * (T.bound z)^d) ∧ OneSidedSC M (raw z.1) (P z.1)

-- uses: randomizedRace Runs.pos Runs.unique Scale.Small.mono Scale.Small.add Scale.Small.poly
theorem planRace {X : Type} {T : Scale (X × ℕ)} {raw : X → Word} {P : X → Prop}
    (hl : T.Small (fun z => (indexed raw z).length))
    (h : RandomPlan T (indexed raw) (fun z => P z.1)) :
    RandomRun T raw P := by
  obtain ⟨B,M,check,w,t,hc,ht,h⟩ := h
  obtain ⟨N,C,d,hN⟩ := randomizedRace B M hc
  have hs : T.Small (fun z => (raw z.1).length + (z.2:ℝ)) := by
    apply hl.mono
    intro z
    simp only [indexed,searchInput,List.length_append,List.length_replicate,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    linarith
  obtain ⟨D,e,hD⟩ := (hs.add ht).poly (fun z => add_nonneg (by positivity) (h z).1.pos.le) C d
  refine ⟨N,D,e,?_⟩
  intro z
  have hall (i : ℕ) (v : Word) (u : ℝ) (hv : Runs B (searchInput (raw z.1) i) v u) :
      v = [] ∨ ∃ U, TrialClaim M check (P z.1) v U := by
    rw [hv.unique (h (z.1,i)).1]
    exact .inr ⟨_,(h (z.1,i)).2⟩
  obtain ⟨hm,ho⟩ := hN (raw z.1) (P z.1) z.2 _ _ hall (h z).1 (h z).2
  exact ⟨hm.trans (ENNReal.ofReal_le_ofReal (hD z)),ho⟩

-- uses: Trial.weight_bound Trial.slope_limit Trial.finite_min Trial.graph_length Trial.graph_yes
theorem randomRate (B : Builder) (c g σ : ℕ → ℕ) (p : ℕ → ℝ)
    (hp : Tendsto (fun b : ℕ => p b / (b:ℝ)^(1/6:ℝ)) atTop (nhds 0))
    (hpos : ∀ b, 0 < b → 0 ≤ p b)
    (hr : RandomRun (scaleAt B c g σ p cliqueBits graph) cliqueBits (fun G => (graph G).yes)) :
    ∃ (M : RandomMachine) (φ : ℕ → ℝ) (C : ℕ),
      Tendsto (fun k : ℕ => φ k / k) atTop (nhds 0) ∧
      ∀ G : CliqueInput, 2 ≤ G.k → G.k ≤ G.V →
        MeanTime M (cliqueBits G) ≤ ENNReal.ofReal (C * (G.V : ℝ) ^ φ G.k) ∧
        OneSidedSC M (cliqueBits G) (IsCliqueYes G) := by
  obtain ⟨M,C,d,hM⟩ := hr
  choose! U hU using fun (t : ℕ) (ht : 1 ≤ t) =>
    weight_bound B p c g σ C d t ht (hpos _ (accuracy_pos B.pos ht))
  have hlim : Tendsto (fun t => d * slope B p t) atTop (nhds 0) := by
    simpa only [mul_zero] using (slope_limit B p hp).const_mul (d:ℝ)
  let D := fun n t : ℕ => 1 ≤ t ∧ t ≤ max 1 n
  have he (t : ℕ) (ht : 1 ≤ t) : ∀ᶠ n in atTop, D n t := by
    filter_upwards [eventually_ge_atTop t] with n hn
    exact ⟨ht,hn.trans (le_max_right _ _)⟩
  obtain ⟨φ,_,hφ,hs⟩ := finite_min U _ D
    (fun n => ⟨1,by omega,le_rfl,le_max_left _ _⟩) he hlim
  refine ⟨M,φ,1,hφ,?_⟩
  intro G hk hv
  obtain ⟨t,⟨ht,ht'⟩,hle⟩ := hs G.k
  have hg : normal G = G := ite_eq_left ⟨by omega,hv⟩
  have htG : t ≤ (graph G).k := by
    change t ≤ (normal G).k
    rw [hg]
    omega
  have hV : 2 ≤ G.V := hk.trans hv
  have hV' : (graph G).V ≤ G.V := by
    change max 1 (normal G).V ≤ G.V
    rw [hg]
    omega
  have hl : (cliqueBits G).length ≤ 128 * G.V^2 := by
    refine ((graph_length G).2 hv).trans ?_
    nlinarith [Nat.pow_le_pow_left (by omega : G.V + 1 ≤ 2*G.V) 2]
  obtain ⟨hr,ho⟩ := hM (G,t)
  refine ⟨hr.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have hc : countAt graph (G,t) = t := by
      simp only [countAt,max_eq_right ht,min_eq_right htG]
    simp only [scaleAt,indexed,hc,searchInput,List.length_append,
      List.length_replicate,List.length_cons,Nat.cast_one,one_mul]
    exact (hU t ht _ _ _ _ hV (le_max_left _ _) hV' htG (graph_range G).2.2.1 hl).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ G.V by omega)) hle)
  · rwa [← graph_yes]

end SantaClaus
