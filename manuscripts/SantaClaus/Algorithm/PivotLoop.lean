import SantaClaus.Algorithm.PivotStep

/-! The number of root arcs bounds the number of perturbations. Any
unused iterations after the last perturbation leave the state fixed. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

variable {s : ExchangeInput} {D : ℤ} (w : PivotState s D) (F : (RootEdge s → ℤ) → ℝ)

def PivotState.run (k : ℕ) := (PivotState.advance F)^[k] w

theorem PivotState.finished (k : ℕ) (hk : (fractionalArcs D w.x).card ≤ k) :
    ¬(w.run F k).active := by
  induction k generalizing w with
  | zero =>
    rintro ⟨r,hr⟩
    have hp := Finset.card_pos.mpr (show (fractionalArcs D w.x).Nonempty from
      ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩)
    omega
  | succ k ih =>
    by_cases h : w.active
    · have hl := Finset.card_lt_card (w.progress F h).2.1
      rw [run,Function.iterate_succ_apply]
      exact ih (w.advance F) (by omega)
    · have hfix : PivotState.advance F w = w := w.stable F h
      rw [run,Function.iterate_fixed hfix]
      exact h

theorem PivotState.kept (k : ℕ) (r : RootEdge s) (hr : w.x r = 0) :
    (w.run F k).x r = 0 := by
  induction k generalizing w with
  | zero => exact hr
  | succ k ih =>
    rw [run,Function.iterate_succ_apply]
    apply ih
    by_cases h : w.active
    · have hf : ¬UnitNetwork.fractional D w.x r := by simp [UnitNetwork.fractional,hr]
      exact ((w.progress F h).2.2 r hf).trans hr
    · rw [w.stable F h,hr]

theorem PivotState.value (hc : (rootNetwork s).exchangeConcave D (rootDemand s) F)
    (k : ℕ) : F (w.run F k).x ≤ F w.x := by
  induction k generalizing w with
  | zero => exact le_rfl
  | succ k ih =>
    rw [run,Function.iterate_succ_apply]
    exact (ih (w.advance F)).trans (w.nondecreasing_quality hc)

variable {T : History s → ExchangeTree.Flow s} {A : Parts s}

def rootBase (h : Feasible T) : PivotState s (arcDen (rootRat (T []))) :=
  ⟨arcNum (rootRat (T [])), root_feasible h⟩

theorem solve_root (h : Feasible T) (ha : ExchangeTree.Partition T A) :
    let D := arcDen (rootRat (T []))
    let y := ((rootBase h).run (networkMark T A D) (rootSize s)).x
    RoundedRoot T (fun r => (y r : ℚ) / D) ∧
      selectionMark T A (fun i => (y (rootExit s i) : ℝ) / D) (meanSchedule T) < 1 := by
  intro D y
  let w := rootBase h
  let F := networkMark T A D
  have hy : (rootNetwork s).feasible D (rootDemand s) y := (w.run F (rootSize s)).valid
  have hd : (0 : ℚ) < D := by exact_mod_cast hy.1
  have hf : ¬(w.run F (rootSize s)).active :=
    w.finished F _ (by rw [← card_root]; exact Finset.card_le_univ _)
  refine ⟨⟨?_,(rootNetwork s).netRat_of_scaled hy,?_⟩,?_⟩
  · intro e
    have hx : ¬UnitNetwork.fractional D y e := fun h => hf ⟨e,h⟩
    have hb := hy.2.1 e
    unfold UnitNetwork.fractional at hx
    rcases show y e = 0 ∨ y e = D by omega with he|he
    · exact Or.inl (by rw [he,Int.cast_zero,zero_div])
    · exact Or.inr (by rw [he]; exact div_self hd.ne')
  · intro e he
    have hz : w.x e = 0 := by
      have hh := arcNum_eq (rootRat (T [])) e
      rw [he,mul_zero] at hh
      exact_mod_cast hh
    have ht : y e = 0 := w.kept F _ _ hz
    rw [ht,Int.cast_zero,zero_div]
  · have hm : networkMark T A D y ≤ networkMark T A D w.x :=
      w.value F (networkMark_concave h ha D) _
    rw [networkMark_eq,networkMark_eq] at hm
    have he : (fun i => (w.x (rootExit s i) : ℝ) / D) =
        fun i => (transition T [] i : ℝ) := funext (root_terminal_prob h)
    rw [he] at hm
    exact lt_of_le_of_lt hm (selectionMark_small h ha)

end SantaClaus
