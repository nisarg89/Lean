import SantaClaus.Algorithm.Submodular.Decomposition
import SantaClaus.Algorithm.Normalize

/-! Unnormalized sums over strict descendants and the paths originating at a node. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def localLoad {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (u : FlowHistory s) (g : Good s) : ℚ :=
  ((D.paths u).map (fun p => if g ∈ p.trail.2 then p.mass else 0)).sum

def localCharge {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (u : FlowHistory s) (g : Good s) : ℚ :=
  ((D.paths u).map (fun p => if p.freeEnd g then p.mass * p.budget else 0)).sum

def subtreeAmount {s : SMExchangeInput} {t : SMFlow s}
    (localAmount : FlowHistory s → Good s → ℚ) (u : FlowHistory s) (g : Good s) : ℚ :=
  ExchangeTree.subtree (fun v => (t.flow v).mass * localAmount v g) u
    (s.projection.h - u.length) / (t.flow u).mass

def U {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) :
    FlowHistory s → Good s → ℚ := subtreeAmount (t := t) (localLoad D)

def W {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) :
    FlowHistory s → Good s → ℚ := subtreeAmount (t := t) (localCharge D)

private theorem subtree_le {s : SMExchangeInput} {f g : FlowHistory s → ℚ}
    (hf : ∀ v, v.length ≤ s.projection.h → f v ≤ g v)
    (u : FlowHistory s) (d : ℕ) (hd : u.length + d ≤ s.projection.h) :
    ExchangeTree.subtree f u d ≤ ExchangeTree.subtree g u d := by
  induction d generalizing u with
  | zero => exact hf u (by omega)
  | succ d ih =>
    simp only [ExchangeTree.subtree]
    refine add_le_add (hf u (by omega)) (Finset.sum_le_sum fun i _ => ih (i :: u) ?_)
    simp only [List.length_cons]
    omega

private theorem localLoad_nonneg {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (u : FlowHistory s) (g : Good s) : 0 ≤ localLoad D u g := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  split
  · exact (D.positive u p hp).1.le
  · exact le_rfl

private theorem localCharge_nonneg {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (u : FlowHistory s) (g : Good s) : 0 ≤ localCharge D u g := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  split
  · exact mul_nonneg (D.positive u p hp).1.le (D.budget_bound u p hp).1
  · exact le_rfl

private theorem sum_map_univ {α β : Type*} [Fintype β] (l : List α) (f : α → β → ℚ) :
    (∑ b, (l.map fun a => f a b).sum) = (l.map fun a => ∑ b, f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem localCharge_sum_le {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (u : FlowHistory s) : (∑ g, localCharge D u g) ≤ 1 := by
  unfold localCharge
  rw [sum_map_univ]
  refine (List.sum_le_sum fun p hp => ?_).trans (D.budget_total u)
  have paid : 0 ≤ p.mass * p.budget :=
    mul_nonneg (D.positive u p hp).1.le (D.budget_bound u p hp).1
  cases hg : p.trail.2.getLast? with
  | none => simpa [LocalPath.freeEnd, hg] using paid
  | some g =>
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
    · by_cases hm : s.projection.M g = none <;> simp [LocalPath.freeEnd, hg, hm, paid]
    · intro k _ hk
      simp [LocalPath.freeEnd, hg, Ne.symm hk]

private theorem terminal_sum {s : SMExchangeInput} (l : List (LocalPath s))
    (u : FlowHistory s) (c : FlowHistory s → ℚ) :
    ((l.map fun p => p.mass * (p.child u).elim 0 c).sum) =
      ∑ i : Agent s, ((l.map fun p => if trailEndpoint p.trail = some i then p.mass else 0).sum)
        * c (i :: u) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih,
      add_right_cancel_iff]
    cases ht : trailEndpoint p.trail with
    | none => simp [LocalPath.child, ht]
    | some i => simp [LocalPath.child, ht, ite_mul, Finset.sum_ite_eq]

private theorem root_subtree_sum {s : SMExchangeInput} (f : FlowHistory s → ℚ)
    (root : f [] = 0) (past : ∀ u, s.projection.h < u.length → f u = 0) :
    (∑ i : Agent s, ExchangeTree.subtree f [i] (s.projection.h - [i].length)) =
      ExchangeTree.subtree f [] s.projection.h := by
  cases hg : s.projection.h with
  | zero =>
    have h (i : Agent s) : f [i] = 0 := past _ (by simp [hg])
    simp [ExchangeTree.subtree, h, root]
  | succ d => simp [ExchangeTree.subtree, root]

private theorem normalized_rec {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    (f : FlowHistory s → ℚ) (hf : ∀ v, v.length ≤ s.projection.h → 0 ≤ f v)
    (c : ℚ) (hbound : ∀ v, v.length ≤ s.projection.h →
      ExchangeTree.subtree f v (s.projection.h - v.length) ≤ c * (t.flow v).mass)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
    let normalized := fun v : FlowHistory s =>
      ExchangeTree.subtree f v (s.projection.h - v.length) / (t.flow v).mass
    normalized u = f u / (t.flow u).mass +
      ∑ i : Agent s, ((t.flow u).stop i / (t.flow u).mass) * normalized (i :: u) := by
  dsimp only
  rcases hu.eq_or_lt with eq | lt
  · have stop (i : Agent s) := (he.localFlow u hu).2.2.2.2.2.2.2 eq i
    simp [eq, ExchangeTree.subtree, stop]
  · let d := s.projection.h - u.length - 1
    have hd : s.projection.h - u.length = d+1 := by dsimp [d]; omega
    conv_lhs => rw [hd, ExchangeTree.subtree, add_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    let v := i :: u
    have hv : v.length ≤ s.projection.h := by simp [v]; omega
    have hdepth : s.projection.h - v.length = d := by simp [v,d]; omega
    have nonneg : 0 ≤ ExchangeTree.subtree f v (s.projection.h-v.length) :=
      (hf v hv).trans (ExchangeTree.subtree_lower f hf v _ (Nat.add_sub_of_le hv).le)
    have re := ExchangeTree.restore nonneg (he.localFlow v hv).1 (hbound v hv)
    change ExchangeTree.subtree f v d / (t.flow u).mass = _
    rw [← hdepth, ← he.child u lt i, div_mul_eq_mul_div, re]

private theorem paths_rec {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (f : FlowHistory s → ℚ) (measure : LocalPath s → ℚ)
    (hf : ∀ v, v.length ≤ s.projection.h → 0 ≤ f v)
    (hlocal : ∀ v, f v = (t.flow v).mass * ((D.paths v).map fun p => p.mass * measure p).sum)
    (c : ℚ) (hbound : ∀ v, v.length ≤ s.projection.h →
      ExchangeTree.subtree f v (s.projection.h - v.length) ≤ c * (t.flow v).mass)
    (u : FlowHistory s) (hne : u ≠ []) (hu : u.length ≤ s.projection.h) :
    let normalized := fun v : FlowHistory s =>
      ExchangeTree.subtree f v (s.projection.h - v.length) / (t.flow v).mass
    normalized u = ((D.paths u).map fun p =>
      p.mass * (measure p + (p.child u).elim 0 normalized)).sum := by
  dsimp only
  rcases (he.localFlow u hu).1.eq_or_lt with hz | hp
  · rw [D.outside u (Or.inr (Or.inr (le_of_eq hz.symm))), ← hz]
    simp
  · have local_eq : f u / (t.flow u).mass = ((D.paths u).map fun p => p.mass * measure p).sum := by
      rw [hlocal, mul_comm]
      exact mul_div_cancel_right₀ _ hp.ne'
    simp_rw [mul_add]
    have recur := normalized_rec he f hf c hbound u hu
    dsimp only at recur
    rw [List.sum_map_add, terminal_sum, recur, local_eq]
    simp_rw [D.terminal_exact u hne hu hp]

private theorem normalize_restore {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    (f : FlowHistory s → ℚ) (hf : ∀ v, v.length ≤ s.projection.h → 0 ≤ f v)
    (hpast : ∀ v, s.projection.h < v.length → f v = 0) (c : ℚ)
    (hbound : ∀ v, v.length ≤ s.projection.h →
      ExchangeTree.subtree f v (s.projection.h - v.length) ≤ c * (t.flow v).mass)
    (u : FlowHistory s) :
    (t.flow u).mass * (ExchangeTree.subtree f u (s.projection.h - u.length) / (t.flow u).mass) =
      ExchangeTree.subtree f u (s.projection.h - u.length) := by
  rcases le_or_gt u.length s.projection.h with hu | hu
  · refine ExchangeTree.restore ?_ (he.localFlow u hu).1 (hbound u hu)
    exact (hf u hu).trans (ExchangeTree.subtree_lower f hf u _ (Nat.add_sub_of_le hu).le)
  · simp [Nat.sub_eq_zero_of_le hu.le, ExchangeTree.subtree, hpast u hu]

-- Recover the nodewise recurrences and the mass-weighted root bounds.
theorem subtreeCharges {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (he : Explicit t) :
    (∀ u g, u ≠ [] → u.length ≤ s.projection.h →
      0 ≤ U D u g ∧ U D u g ≤ 1 ∧ 0 ≤ W D u g ∧
      U D u g = ((D.paths u).map (fun p => p.mass *
        ((if g ∈ p.trail.2 then 1 else 0) + (p.child u).elim 0 (fun v => U D v g)))).sum ∧
      W D u g = ((D.paths u).map (fun p => p.mass *
        ((if p.freeEnd g then p.budget else 0) + (p.child u).elim 0 (fun v => W D v g)))).sum) ∧
    (∀ g, ∑ i : Agent s, (t.flow [i]).mass * U D [i] g ≤ 1) ∧
    (∑ i : Agent s, (t.flow [i]).mass * ∑ g, W D [i] g) ≤ (s.projection.I.n : ℚ) := by
  let load := fun g u => (t.flow u).mass * localLoad D u g
  let charge := fun g u => (t.flow u).mass * localCharge D u g
  let own := fun u => if u = ([] : FlowHistory s) then 0 else (t.flow u).mass
  have load_nonneg (g : Good s) (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
      0 ≤ load g u := mul_nonneg (he.localFlow u hu).1 (localLoad_nonneg D u g)
  have charge_nonneg (g : Good s) (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
      0 ≤ charge g u := mul_nonneg (he.localFlow u hu).1 (localCharge_nonneg D u g)
  have load_root (g : Good s) : load g [] = 0 := by
    simp [load, localLoad, D.outside [] (Or.inl rfl)]
  have charge_root (g : Good s) : charge g [] = 0 := by
    simp [charge, localCharge, D.outside [] (Or.inl rfl)]
  have load_past (g : Good s) (u : FlowHistory s) (hu : s.projection.h < u.length) :
      load g u = 0 := by simp [load, localLoad, D.outside u (Or.inr (Or.inl hu))]
  have charge_past (g : Good s) (u : FlowHistory s) (hu : s.projection.h < u.length) :
      charge g u = 0 := by simp [charge, localCharge, D.outside u (Or.inr (Or.inl hu))]
  have load_le (g : Good s) (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
      load g u ≤ (t.flow u).load g := by
    by_cases hroot : u = []
    · subst u
      rw [load_root]
      exact he.load_nonneg [] hu g
    · rcases (he.localFlow u hu).1.eq_or_lt with hz | hp
      · simp [load, ← hz, he.load_nonneg u hu g]
      · have local_le : localLoad D u g ≤ (t.flow u).load g / (t.flow u).mass :=
          D.load_le u hroot hu hp g
        change (t.flow u).mass * localLoad D u g ≤ _
        rw [mul_comm]
        exact (le_div_iff₀ hp).mp local_le
  have charge_sum (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
      (∑ g, charge g u) ≤ own u := by
    by_cases hroot : u = []
    · subst u
      simp [charge_root, own]
    · simp only [charge, ← Finset.mul_sum, own, hroot, ite_false]
      exact mul_le_of_le_one_right (he.localFlow u hu).1 (localCharge_sum_le D u)
  have charge_le (g : Good s) (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
      charge g u ≤ own u :=
    (Finset.single_le_sum (fun k _ => charge_nonneg k u hu) (Finset.mem_univ g)).trans (charge_sum u hu)
  have load_bound (g : Good s) (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
      ExchangeTree.subtree (load g) u (s.projection.h-u.length) ≤ 1 * (t.flow u).mass := by
    rw [one_mul]
    exact (subtree_le (load_le g) u _ (Nat.add_sub_of_le hu).le).trans (he.goods u hu g)
  have charge_bound (g : Good s) (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
      ExchangeTree.subtree (charge g) u (s.projection.h-u.length) ≤
        (s.projection.I.n : ℚ) * (t.flow u).mass :=
    (subtree_le (charge_le g) u _ (Nat.add_sub_of_le hu).le).trans (he.total u hu)
  have load_restore (u : FlowHistory s) (g : Good s) :
      (t.flow u).mass * U D u g = ExchangeTree.subtree (load g) u (s.projection.h-u.length) :=
    normalize_restore he (load g) (load_nonneg g) (load_past g) 1 (load_bound g) u
  have charge_restore (u : FlowHistory s) (g : Good s) :
      (t.flow u).mass * W D u g = ExchangeTree.subtree (charge g) u (s.projection.h-u.length) :=
    normalize_restore he (charge g) (charge_nonneg g) (charge_past g) _ (charge_bound g) u
  refine ⟨?_, ?_, ?_⟩
  · intro u g hne hu
    have load_sub_nonneg : 0 ≤ ExchangeTree.subtree (load g) u (s.projection.h-u.length) :=
      (load_nonneg g u hu).trans (ExchangeTree.subtree_lower (load g) (load_nonneg g) u _
        (Nat.add_sub_of_le hu).le)
    have charge_sub_nonneg : 0 ≤ ExchangeTree.subtree (charge g) u (s.projection.h-u.length) :=
      (charge_nonneg g u hu).trans (ExchangeTree.subtree_lower (charge g) (charge_nonneg g) u _
        (Nat.add_sub_of_le hu).le)
    obtain ⟨ul, uu⟩ := ExchangeTree.div_cap load_sub_nonneg (he.localFlow u hu).1
      (by norm_num : (0 : ℚ) ≤ 1) (load_bound g u hu)
    have wl := div_nonneg charge_sub_nonneg (he.localFlow u hu).1
    refine ⟨ul, uu, wl, ?_, ?_⟩
    · apply paths_rec D he (load g) (fun p => if g ∈ p.trail.2 then 1 else 0) (load_nonneg g) _
        1 (load_bound g) u hne hu
      intro v
      simp only [load, localLoad, mul_ite, mul_one, mul_zero]
    · apply paths_rec D he (charge g) (fun p => if p.freeEnd g then p.budget else 0)
        (charge_nonneg g) _ _ (charge_bound g) u hne hu
      intro v
      simp only [charge, localCharge, mul_ite, mul_zero]
  · intro g
    simp_rw [load_restore]
    rw [root_subtree_sum (load g) (load_root g) (load_past g)]
    have root_depth : s.projection.h - ([] : FlowHistory s).length = s.projection.h := by simp
    simpa only [root_depth, one_mul, he.root] using load_bound g [] (Nat.zero_le _)
  · calc
      (∑ i : Agent s, (t.flow [i]).mass * ∑ g, W D [i] g) =
          ∑ i : Agent s, ∑ g : Good s, ExchangeTree.subtree (charge g) [i]
            (s.projection.h - [i].length) := by simp_rw [Finset.mul_sum, charge_restore]
      _ = ∑ g : Good s, ∑ i : Agent s, ExchangeTree.subtree (charge g) [i]
            (s.projection.h - [i].length) := Finset.sum_comm
      _ = ∑ g : Good s, ExchangeTree.subtree (charge g) [] s.projection.h :=
        Finset.sum_congr rfl fun g _ => root_subtree_sum (charge g) (charge_root g) (charge_past g)
      _ = ExchangeTree.subtree (fun u => ∑ g, charge g u) [] s.projection.h :=
        (ExchangeTree.subtree_sum charge [] _).symm
      _ ≤ ExchangeTree.subtree own [] s.projection.h :=
        subtree_le charge_sum [] _ (by simp)
      _ ≤ (s.projection.I.n : ℚ) := by simpa [own, he.root] using he.total [] (Nat.zero_le _)

end SantaClaus.Submodular
