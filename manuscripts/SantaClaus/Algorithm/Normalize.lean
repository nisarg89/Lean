import SantaClaus.Algorithm.ExchangeFlow

/-! Rational normalization for the fractional exchange tree. Coefficients
at zero-mass nodes vanish. The root's own load is excluded from the
estimator, while its endpoint masses are retained. -/
noncomputable section
namespace SantaClaus.ExchangeTree

open scoped Classical

variable {s : ExchangeInput} (T : History s → Flow s)

def transition (u : History s) (i : Agent s) := (T u).stop i / (T u).mass

def normalizedLoad (u : History s) (g : Good s) := (T u).load g / (T u).mass

def normalizedValue (u : History s) := (T u).value / (T u).mass

def budgetLoad (u : History s) (g : Good s) :=
  subtree (fun v => (T v).load g) u (s.h - u.length) / (T u).mass

def budgetMass (u : History s) :=
  subtree (fun v => if v = [] then 0 else (T v).mass) u (s.h - u.length) / (T u).mass

def ownMass (u : History s) : ℚ := if u = [] then 0 else (T u).mass / (T u).mass

variable {T}

theorem div_cap {x y c : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hb : x ≤ c*y) : 0 ≤ x/y ∧ x/y ≤ c := by
  refine ⟨div_nonneg hx hy,?_⟩
  rcases hy.eq_or_lt with he|he
  · simpa [← he] using hc
  · exact (div_le_iff₀ he).mpr hb

theorem restore {x y c : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : x ≤ c*y) : y * (x/y) = x := by
  rcases hy.eq_or_lt with he|he
  · rw [←he, mul_zero] at hb
    rw [←he,zero_mul,hx.antisymm hb]
  · exact mul_div_cancel₀ x he.ne'

theorem subtree_lower (f : History s → ℚ)
    (hf : ∀ v : History s, v.length ≤ s.h → 0 ≤ f v)
    (u : History s) (d : ℕ) (h : u.length + d ≤ s.h) :
    f u ≤ subtree f u d := by
  induction d generalizing u with
  | zero => exact le_rfl
  | succ d ih =>
    rw [subtree]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro i _
    exact (hf _ (by simp; omega)).trans (ih (i :: u) (by simp; omega))

theorem subtree_rec (h : Feasible T) (f : History s → ℚ)
    (hf : ∀ v : History s, v.length ≤ s.h → 0 ≤ f v)
    (c : ℚ) (hb : ∀ v : History s, v.length ≤ s.h →
      subtree f v (s.h - v.length) ≤ c * (T v).mass)
    (u : History s) (hu : u.length ≤ s.h) :
    let B := fun v : History s => subtree f v (s.h - v.length) / (T v).mass
    B u = f u / (T u).mass + ∑ i, transition T u i * B (i :: u) := by
  dsimp only
  rcases hu.eq_or_lt with he|he
  · have hz (i : Agent s) : transition T u i = 0 := by
      rw [transition,(h.localFlow u hu).bottom he,zero_div]
    simp [he,subtree,hz]
  · let k := s.h - u.length - 1
    have hk : s.h - u.length = k+1 := by unfold k; omega
    rw [hk, subtree, add_div, Finset.sum_div]
    apply congrArg (f u / (T u).mass + ·)
    apply Finset.sum_congr rfl
    intro i _
    let v := i :: u
    have hv : v.length ≤ s.h := by simp [v]; omega
    have hl : s.h - v.length = k := by simp [v,k]; omega
    have hx := (hf v hv).trans (subtree_lower f hf v (s.h - v.length) (by omega))
    have e := restore hx (h.localFlow _ hv).mass (hb v hv)
    change subtree f v k / (T u).mass =
      transition T u i * (subtree f v (s.h - v.length) / (T v).mass)
    rw [←hl, transition, ←h.child u he i, div_mul_eq_mul_div, e]

theorem Feasible.load_nonneg (h : Feasible T) (u : History s) (hu : u.length ≤ s.h)
    (g : Good s) : 0 ≤ (T u).load g := by
  exact Finset.sum_nonneg fun i _ => add_nonneg
    ((h.localFlow u hu).initial i g).1 ((h.localFlow u hu).big i g).1

theorem Feasible.load_le (h : Feasible T) (u : History s) (hu : u.length ≤ s.h)
    (g : Good s) : (T u).load g ≤ (T u).mass := by
  exact (subtree_lower (fun v => (T v).load g) (fun v hv => h.load_nonneg v hv g)
    u (s.h - u.length) (by omega)).trans (h.goods u hu g)

theorem Feasible.stop_le (h : Feasible T) (u : History s) (hu : u.length ≤ s.h)
    (i : Agent s) : (T u).stop i ≤ (T u).mass := by
  have f := h.localFlow u hu
  have he : (T u).stop i ≤ (T u).empty i + (T u).arrival i := by
    rw [←f.balance]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => (f.big i g).1)
  by_cases hm : ∃ g, s.M g = some i
  · obtain ⟨g,hg⟩ := hm
    have hn : i ∉ s.R := fun hi => s.unmatched i hi g hg
    have ha : (T u).arrival i = (T u).load g := by
      rw [Flow.arrival,Finset.sum_eq_single_of_mem g (Finset.mem_univ _),ite_eq_left hg]
      exact fun k _ hk => ite_eq_right fun h' => hk (s.single i k g h' hg)
    rw [(f.empty i).2 (fun a => hn a.2),zero_add,ha] at he
    exact he.trans (h.load_le u hu g)
  · have ha : (T u).arrival i = 0 :=
      Finset.sum_eq_zero fun g _ => ite_eq_right fun h' => hm ⟨g,h'⟩
    rw [ha,add_zero] at he
    by_cases hr : u = []
    · subst u
      rw [h.root]
      exact he.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun g _ =>
        (f.initial i g).1)).trans ((f.source rfl).1 i))
    · rw [(f.empty i).2 (fun a => hr a.1)] at he
      exact he.trans f.mass

theorem Feasible.transition_bounds (h : Feasible T) (u : History s) (hu : u.length ≤ s.h)
    (i : Agent s) : 0 ≤ transition T u i ∧ transition T u i ≤ 1 := by
  have f := h.localFlow u hu
  exact div_cap (f.endAt i) f.mass zero_le_one (by simpa using h.stop_le u hu i)

theorem Feasible.child_mass (h : Feasible T) (u : History s) (hu : u.length < s.h)
    (i : Agent s) : (T (i :: u)).mass = (T u).mass * transition T u i := by
  have f := h.localFlow u hu.le
  rw [h.child u hu i]
  exact (restore (f.endAt i) f.mass (c := 1) (by simpa using h.stop_le u hu.le i)).symm

theorem Feasible.root_transition (h : Feasible T) :
    (∑ i, transition T [] i) = (((s.R.card+1)/2 : ℕ) : ℚ) := by
  simp only [transition,h.root,div_one]
  exact ((h.localFlow [] (Nat.zero_le _)).source rfl).2.2

theorem Feasible.value_bounds (h : Feasible T) (u : History s) (hu : u.length ≤ s.h)
    (hne : u ≠ []) (hp : 0 < (T u).mass) :
    1/2 ≤ normalizedValue T u ∧ normalizedValue T u ≤ 1 := by
  obtain ⟨hl,hr⟩ := (h.localFlow u hu).budget hne
  rw [normalizedValue,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem Feasible.budget_load (h : Feasible T) (u : History s) (hu : u.length ≤ s.h)
    (g : Good s) : 0 ≤ budgetLoad T u g ∧ budgetLoad T u g ≤ 1 := by
  have hx := (h.load_nonneg u hu g).trans
    (subtree_lower (fun u => (T u).load g) (fun v hv => h.load_nonneg v hv g)
      u (s.h - u.length) (by omega))
  exact div_cap hx (h.localFlow u hu).mass zero_le_one (by simpa using h.goods u hu g)

theorem Feasible.budget_mass (h : Feasible T) (u : History s) (hu : u.length ≤ s.h) :
    0 ≤ budgetMass T u ∧ budgetMass T u ≤ s.I.n := by
  let f (v : History s) := if v = [] then 0 else (T v).mass
  have hf (v : History s) (hv : v.length ≤ s.h) : 0 ≤ f v := by
    unfold f
    split
    · exact le_rfl
    · exact (h.localFlow v hv).mass
  have hx := (hf u hu).trans (subtree_lower f hf u (s.h - u.length) (by omega))
  exact div_cap hx (h.localFlow u hu).mass (by positivity) (h.total u hu)

theorem Feasible.load_rec (h : Feasible T) (u : History s) (hu : u.length ≤ s.h) (g : Good s) :
    budgetLoad T u g = normalizedLoad T u g +
      ∑ i, transition T u i * budgetLoad T (i :: u) g := by
  exact subtree_rec h (fun v => (T v).load g) (fun v hv => h.load_nonneg v hv g) 1
    (fun v hv => by simpa using h.goods v hv g) u hu

theorem Feasible.mass_rec (h : Feasible T) (u : History s) (hu : u.length ≤ s.h) :
    budgetMass T u = ownMass T u + ∑ i, transition T u i * budgetMass T (i :: u) := by
  let f (v : History s) := if v = [] then 0 else (T v).mass
  have hf (v : History s) (hv : v.length ≤ s.h) : 0 ≤ f v := by
    unfold f
    split
    · exact le_rfl
    · exact (h.localFlow v hv).mass
  have he : ownMass T u = f u / (T u).mass := by
    by_cases e : u = [] <;> simp [ownMass,f,e]
  rw [he]
  exact subtree_rec h f hf _ h.total u hu

/-- Aggregate the path partition by terminal. Free loads count all free-ending
paths through a good. Free utility is grouped by the terminal good itself. -/
structure Parts (s : ExchangeInput) where
  childUse : History s → Agent s → Good s → ℚ
  childValue : History s → Agent s → ℚ
  freeUse : History s → Good s → ℚ
  freeValue : History s → Good s → ℚ

structure SplitAt (u : History s) (f : Flow s) (A : Parts s) : Prop where
  child_load : ∀ i g, 0 ≤ A.childUse u i g ∧ A.childUse u i g ≤ f.stop i
  child_value : ∀ i, 0 ≤ A.childValue u i ∧ A.childValue u i ≤ (1/loss s) * f.stop i
  free_load : ∀ g, 0 ≤ A.freeUse u g
  free_value : ∀ g, 0 ≤ A.freeValue u g ∧ A.freeValue u g ≤ (1/loss s) * A.freeUse u g
  free_end : ∀ g, s.M g ≠ none → A.freeValue u g = 0
  load : ∀ g, A.freeUse u g + ∑ i, A.childUse u i g ≤ f.load g
  value : (∑ g, A.freeValue u g) + ∑ i, A.childValue u i = f.value

def Partition (T : History s → Flow s) (A : Parts s) : Prop :=
  ∀ u : History s, u.length ≤ s.h → u ≠ [] → SplitAt u (T u) A

variable (T) (A : Parts s)

def incoming (v : History s) (g : Good s) : ℚ :=
  match v with
  | [] => 0
  | i :: u => if u = [] then 0 else A.childUse u i g / (T u).stop i

def freeLoad (u : History s) (g : Good s) := A.freeUse u g / (T u).mass

def charge (u : History s) (g : Good s) := A.freeValue u g / (T u).mass

def childValue (u : History s) (i : Agent s) := A.childValue u i / (T u).stop i

def d (u : History s) (g : Good s) := incoming T A u g + freeLoad T A u g / 4

def U (u : History s) (g : Good s) := incoming T A u g + budgetLoad T u g

def z (u : History s) : Agent s ⊕ Good s → ℚ
  | .inl i => transition T u i / 4 * childValue T A u i
  | .inr g => charge T A u g / 4

variable {T A}

theorem incoming_bounds (h : Feasible T) (p : Partition T A)
    (v : History s) (hv : v.length ≤ s.h) (g : Good s) :
    0 ≤ incoming T A v g ∧ incoming T A v g ≤ 1 := by
  cases v with
  | nil => simp [incoming]
  | cons i u =>
    by_cases e : u = []
    · simp [incoming,e]
    have hu : u.length ≤ s.h := by simp at hv; omega
    obtain ⟨ha,hb⟩ := (p u hu e).child_load i g
    rw [incoming,ite_eq_right e]
    exact div_cap ha ((h.localFlow u hu).endAt i) zero_le_one (by simpa using hb)

theorem free_bounds (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) (g : Good s) :
    0 ≤ freeLoad T A u g ∧ freeLoad T A u g ≤ 1 := by
  have a := p u hu hne
  have hb : A.freeUse u g ≤ (T u).mass := by
    refine le_trans ?_ ((a.load g).trans (h.load_le u hu g))
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (a.child_load i g).1)
  exact div_cap (a.free_load g) (h.localFlow u hu).mass zero_le_one (by simpa using hb)

theorem child_value_bounds (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) (i : Agent s) :
    0 ≤ childValue T A u i ∧ loss s * childValue T A u i ≤ 1 := by
  have hl : 0 < loss s := by linarith [loss_lower s]
  have a := (p u hu hne).child_value i
  obtain ⟨ha,hb⟩ := div_cap a.1 ((h.localFlow u hu).endAt i) (by positivity) a.2
  refine ⟨ha,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hl).mp hb

theorem charge_bounds (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) (g : Good s) :
    0 ≤ charge T A u g ∧ loss s * charge T A u g ≤ 1 := by
  have hl : 0 < loss s := by linarith [loss_lower s]
  have a := p u hu hne
  have hb : A.freeUse u g ≤ (T u).mass := by
    refine le_trans ?_ ((a.load g).trans (h.load_le u hu g))
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (a.child_load i g).1)
  have hc := (a.free_value g).2.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  obtain ⟨he,hf⟩ := div_cap (a.free_value g).1 (h.localFlow u hu).mass (by positivity) hc
  refine ⟨he,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hl).mp hf

theorem charge_total (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) :
    (∑ g, charge T A u g) ≤ ownMass T u := by
  have a := p u hu hne
  have hn := Finset.sum_nonneg
    (s := Finset.univ) (fun i _ => (a.child_value i).1)
  have he : (∑ g, A.freeValue u g) ≤ (T u).mass := by
    exact (le_add_of_nonneg_right hn).trans (a.value.le.trans ((h.localFlow u hu).budget hne).2)
  rw [ownMass,ite_eq_right hne]
  unfold charge
  rw [←Finset.sum_div]
  exact div_le_div_of_nonneg_right he (h.localFlow u hu).mass

theorem z_bounds (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) (e : Agent s ⊕ Good s) :
    0 ≤ z T A u e ∧ loss s * z T A u e ≤ 1 := by
  cases e with
  | inl i =>
    obtain ⟨hx,hx'⟩ := child_value_bounds h p u hu hne i
    obtain ⟨hp,hp'⟩ := h.transition_bounds u hu i
    refine ⟨mul_nonneg (by positivity) hx,?_⟩
    rw [z,mul_left_comm]
    exact (mul_le_of_le_one_right (by positivity) hx').trans (by linarith)
  | inr g =>
    obtain ⟨hx,hx'⟩ := charge_bounds h p u hu hne g
    rw [z,←mul_div_assoc]
    exact ⟨by positivity,by linarith⟩

theorem z_mean (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) (hp : 0 < (T u).mass) :
    3/32 ≤ ∑ e, z T A u e := by
  have a := p u hu hne
  have he (i : Agent s) :
      z T A u (.inl i) = (A.childValue u i / (T u).mass) / 4 := by
    have hc := restore (a.child_value i).1 ((h.localFlow u hu).endAt i) (a.child_value i).2
    rw [z,transition,childValue,div_mul_eq_mul_div,div_mul_eq_mul_div,hc]
  have hv := (h.value_bounds u hu hne hp).1
  rw [normalizedValue,←a.value,add_div] at hv
  rw [Fintype.sum_sum_type]
  simp only [he,show ∀ g, z T A u (.inr g) = charge T A u g / 4 from fun g => rfl,charge]
  simp only [←Finset.sum_div]
  linarith

theorem d_bounds (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) (g : Good s) :
    0 ≤ d T A u g ∧ d T A u g ≤ 2 := by
  have hb := incoming_bounds h p u hu g
  have hc := free_bounds h p u hu hne g
  unfold d
  constructor <;> linarith

theorem U_bounds (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (g : Good s) :
    0 ≤ U T A u g ∧ U T A u g ≤ 3 := by
  have hb := incoming_bounds h p u hu g
  have hc := h.budget_load u hu g
  unfold U
  constructor <;> linarith

theorem U_rec (h : Feasible T) (p : Partition T A)
    (u : History s) (hu : u.length ≤ s.h) (hne : u ≠ []) (g : Good s) :
    d T A u g + (∑ i, transition T u i * U T A (i :: u) g) ≤ U T A u g := by
  have a := p u hu hne
  have he (i : Agent s) :
      transition T u i * incoming T A (i :: u) g = A.childUse u i g / (T u).mass := by
    have hc := restore (a.child_load i g).1 ((h.localFlow u hu).endAt i)
      (c := 1) (by simpa using (a.child_load i g).2)
    rw [incoming,ite_eq_right hne,transition,div_mul_eq_mul_div,hc]
  have hk := div_le_div_of_nonneg_right (a.load g) (h.localFlow u hu).mass
  rw [add_div] at hk
  unfold d U
  rw [h.load_rec u hu g]
  simp only [mul_add,Finset.sum_add_distrib,he,←Finset.sum_div]
  unfold normalizedLoad freeLoad
  linarith [div_nonneg (a.free_load g) (h.localFlow u hu).mass]

theorem U_root (h : Feasible T) (A : Parts s) (g : Good s) :
    (∑ i, transition T [] i * U T A [i] g) ≤ 2 := by
  have hu : ([] : History s).length ≤ s.h := Nat.zero_le _
  have hh := h.load_rec [] hu g
  have hb := (h.budget_load [] hu g).2
  have hn : 0 ≤ normalizedLoad T [] g :=
    div_nonneg (h.load_nonneg [] hu g) (h.localFlow [] hu).mass
  simp only [U,incoming,ite_true,zero_add]
  linarith

end SantaClaus.ExchangeTree
