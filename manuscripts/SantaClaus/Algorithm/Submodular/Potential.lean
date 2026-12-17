import SantaClaus.Algorithm.Submodular.Attempt
import SantaClaus.Algorithm.Submodular.Subtree

/-! Actual marginal charges and expected progress in the adaptive local process. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

structure RecordedPath (s : SMExchangeInput) where
  node : FlowHistory s
  path : LocalPath s
  charge : ℚ

structure ProcessState (s : SMExchangeInput) where
  active : Finset (FlowHistory s)
  remaining : FlowHistory s → ℕ
  recorded : List (RecordedPath s)

def ProcessState.selected {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s) :
    List (RecordedPath s) :=
  a.recorded.filter (fun r => r.node = u)

def ProcessState.setOfGoods {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s) :
    Finset (Good s) :=
  ((a.selected u).map (fun r => r.path.first)).toFinset

def ProcessState.load {s : SMExchangeInput} (a : ProcessState s) (g : Good s) : ℕ :=
  trailLoad (a.recorded.map (fun r => r.path.trail)) g

def ProcessState.risk {s : SMExchangeInput} (a : ProcessState s) (g : Good s) : ℚ :=
  (a.recorded.map (fun r => if r.path.freeEnd g then r.charge else 0)).sum

def ProcessState.labels {s : SMExchangeInput} (a : ProcessState s) : Finset (Agent s) :=
  Finset.univ.filter (fun i => ∃ u ∈ a.active, u.head? = some i)

def ProcessState.activate {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s) :
    ProcessState s :=
  match u.head? with
  | none => a
  | some i =>
    if i ∈ a.labels then a else
      { a with active := insert u a.active
               remaining := Function.update a.remaining u s.projection.I.m }

def cancel {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s) : ProcessState s :=
  { a with remaining := Function.update a.remaining u 0 }

def step {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s)
    (p : Option (LocalPath s)) : ProcessState s :=
  let next := { a with remaining := Function.update a.remaining u (a.remaining u - 1) }
  match p with
  | none => next
  | some q =>
    let logged := { next with recorded := a.recorded ++ [⟨u, q, gain (a.setOfGoods u) q⟩] }
    (q.child u).elim logged (fun v => logged.activate v)

def phiGood {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (g : Good s) : ℚ :=
  let m : ℚ := s.projection.I.m
  (2 : ℚ) ^ a.load g *
    (∏ u ∈ a.active, (1 + U D u g / m) ^ a.remaining u) *
    ((if s.projection.M g = none then 0 else 1) +
      2 / sigma * (a.risk g + ∑ u ∈ a.active, (a.remaining u : ℚ) / m * W D u g))

def phi {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (a : ProcessState s) : ℚ :=
  (∑ g, phiGood D a g) / (2 : ℚ) ^ s.kappa

def ProcessState.valid {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) : Prop :=
  (∀ u ∈ a.active, u ≠ [] ∧ u.length ≤ s.projection.h ∧ 0 < (t.flow u).mass) ∧
  (∀ u v, u ∈ a.active → v ∈ a.active → u.head? = v.head? → u = v) ∧
  (∀ u, a.remaining u ≤ s.projection.I.m ∧ (u ∉ a.active → a.remaining u = 0)) ∧
  (∀ r ∈ a.recorded, r.node ∈ a.active ∧ r.path ∈ D.paths r.node ∧ 0 ≤ r.charge)

theorem ProcessState.risk_nonneg {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {a : ProcessState s} (ha : a.valid D) (g : Good s) : 0 ≤ a.risk g := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  split
  · exact (ha.2.2.2 r hr).2.2
  · exact le_rfl

theorem PathData.child_live {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) {u v : FlowHistory s}
    (hu : u ≠ []) (hd : u.length ≤ s.projection.h) (hx : 0 < (t.flow u).mass)
    {p : LocalPath s} (hp : p ∈ D.paths u) (hv : p.child u = some v) :
    v ≠ [] ∧ v.length ≤ s.projection.h ∧ 0 < (t.flow v).mass := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hv
  let f := fun q : LocalPath s => if trailEndpoint q.trail = some i then q.mass else 0
  have hpm : p.mass ≤ ((D.paths u).map f).sum := by
    have hh := List.single_le_sum (l := (D.paths u).map f)
      (fun z hz => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
        dsimp [f]
        split
        · exact (D.positive u q hq).1.le
        · exact le_rfl) (f p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simpa [f, hi] using hh
  have hsum : 0 < (t.flow u).stop i / (t.flow u).mass := by
    rw [← D.terminal_exact u hu hd hx i]
    exact (D.positive u p hp).1.trans_le hpm
  have hstop : 0 < (t.flow u).stop i := by
    simpa only [zero_mul] using (lt_div_iff₀ hx).mp hsum
  have hlt : u.length < s.projection.h := by
    by_contra! hn
    have hz := (he.localFlow u hd).2.2.2.2.2.2.2 (le_antisymm hd hn) i
    exact hstop.ne' hz
  refine ⟨List.cons_ne_nil _ _, by simp [hlt], ?_⟩
  simpa only [he.child u hlt i] using hstop

theorem power_add_le {m : ℕ} (hm : 0 < m) {z : ℚ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1 + z / (m : ℚ)) ^ m ≤ 1 + 2 * z := by
  have hr : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hr' : (z : ℝ) ≤ 1 := by exact_mod_cast hz'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : Real.exp (z : ℝ) ≤ 1 + 2 * (z : ℝ) := by
    have hh := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hr') hr (show 1 - (z : ℝ) + (z : ℝ) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hh
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    linarith [mul_le_mul_of_nonneg_left h3 hr]
  have hbase : 1 + (z : ℝ) / m ≤ Real.exp ((z : ℝ) / m) := by
    simpa [add_comm] using Real.add_one_le_exp ((z : ℝ) / m)
  have hp := pow_le_pow_left₀ (by positivity) hbase m
  rw [← Real.exp_nat_mul] at hp
  have he : (m : ℝ) * ((z : ℝ) / m) = (z : ℝ) := mul_div_cancel₀ _ hm'.ne'
  rw [he] at hp
  exact_mod_cast hp.trans hexp

private def spend {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s) :
    ProcessState s :=
  { a with remaining := Function.update a.remaining u (a.remaining u - 1) }

private def activeProduct {s : SMExchangeInput} (a : ProcessState s)
    (F : FlowHistory s → ℚ) : ℚ :=
  ∏ v ∈ a.active, F v ^ a.remaining v

private def activeSum {s : SMExchangeInput} (a : ProcessState s)
    (C : FlowHistory s → ℚ) : ℚ :=
  ∑ v ∈ a.active, (a.remaining v : ℚ) * C v

private theorem spentProduct {s : SMExchangeInput} (a : ProcessState s)
    (F : FlowHistory s → ℚ) {u : FlowHistory s} (hu : u ∈ a.active) (hr : 0 < a.remaining u) :
    activeProduct a F = activeProduct (spend a u) F * F u := by
  unfold activeProduct
  rw [← Finset.prod_erase_mul a.active (fun v => F v ^ a.remaining v) hu,
    show (spend a u).active = a.active from rfl,
    ← Finset.prod_erase_mul a.active (fun v => F v ^ (spend a u).remaining v) hu]
  have hprod : (∏ v ∈ a.active.erase u, F v ^ a.remaining v) =
      ∏ v ∈ a.active.erase u, F v ^ (spend a u).remaining v := by
    apply Finset.prod_congr rfl
    intro v hv
    simp only [spend, Function.update_of_ne (Finset.mem_erase.mp hv).1]
  rw [hprod, mul_assoc]
  simp only [spend, Function.update_self, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hr)]

private theorem spentSum {s : SMExchangeInput} (a : ProcessState s)
    (C : FlowHistory s → ℚ) {u : FlowHistory s} (hu : u ∈ a.active) (hr : 0 < a.remaining u) :
    activeSum a C = activeSum (spend a u) C + C u := by
  unfold activeSum
  rw [← Finset.sum_erase_add a.active (fun v => (a.remaining v : ℚ) * C v) hu,
    show (spend a u).active = a.active from rfl,
    ← Finset.sum_erase_add a.active (fun v => ((spend a u).remaining v : ℚ) * C v) hu]
  have hsum : (∑ v ∈ a.active.erase u, (a.remaining v : ℚ) * C v) =
      ∑ v ∈ a.active.erase u, ((spend a u).remaining v : ℚ) * C v := by
    apply Finset.sum_congr rfl
    intro v hv
    simp only [spend, Function.update_of_ne (Finset.mem_erase.mp hv).1]
  rw [hsum, add_assoc]
  simp only [spend, Function.update_self, Nat.cast_sub (Nat.one_le_of_lt hr), Nat.cast_one]
  ring

private theorem activation_bounds {s : SMExchangeInput} (a : ProcessState s)
    (v : FlowHistory s) (F C : FlowHistory s → ℚ)
    (hF : ∀ w ∈ a.active, 0 ≤ F w) (hFV : 1 ≤ F v) (hCV : 0 ≤ C v) :
    activeProduct (a.activate v) F ≤ activeProduct a F * F v ^ s.projection.I.m ∧
      activeSum (a.activate v) C ≤ activeSum a C + (s.projection.I.m : ℚ) * C v := by
  have hsame : activeProduct a F ≤ activeProduct a F * F v ^ s.projection.I.m ∧
      activeSum a C ≤ activeSum a C + (s.projection.I.m : ℚ) * C v :=
    ⟨le_mul_of_one_le_right (Finset.prod_nonneg fun w hw => pow_nonneg (hF w hw) _)
      (one_le_pow₀ hFV), le_add_of_nonneg_right (mul_nonneg (by positivity) hCV)⟩
  unfold ProcessState.activate
  split
  · exact hsame
  · rename_i i hi
    split
    · exact hsame
    · rename_i hn
      have hv : v ∉ a.active := by
        intro hv
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,hi⟩)
      constructor
      · unfold activeProduct
        simp only [Finset.prod_insert hv, Function.update_self]
        rw [mul_comm]
        apply le_of_eq
        congr 1
        apply Finset.prod_congr rfl
        intro w hw
        simp [Function.update_of_ne (ne_of_mem_of_not_mem hw hv)]
      · unfold activeSum
        simp only [Finset.sum_insert hv, Function.update_self]
        rw [add_comm]
        apply le_of_eq
        congr 1
        apply Finset.sum_congr rfl
        intro w hw
        simp [Function.update_of_ne (ne_of_mem_of_not_mem hw hv)]

private def availableFactor {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (g : Good s) (u : FlowHistory s) : ℚ := 1 + U D u g / (s.projection.I.m : ℚ)

private def reservedCharge {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (g : Good s) (u : FlowHistory s) : ℚ := W D u g / (s.projection.I.m : ℚ)

private def bracket {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (g : Good s) : ℚ :=
  (if s.projection.M g = none then 0 else 1) +
    2 / sigma * (a.risk g + activeSum a (reservedCharge D g))

private theorem phiGood_factored {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (g : Good s) :
    phiGood D a g =
      (2 : ℚ) ^ a.load g * activeProduct a (availableFactor D g) * bracket D a g := by
  have hsum : (∑ u ∈ a.active, (a.remaining u : ℚ) / (s.projection.I.m : ℚ) * W D u g) =
      activeSum a (reservedCharge D g) := by
    unfold activeSum reservedCharge
    apply Finset.sum_congr rfl
    intro u _
    ring
  simp only [phiGood, activeProduct, availableFactor, bracket, hsum]

private theorem bracket_nonneg {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (g : Good s) (hr : 0 ≤ a.risk g)
    (hW : ∀ v ∈ a.active, 0 ≤ W D v g) : 0 ≤ bracket D a g := by
  unfold bracket
  refine add_nonneg (by split <;> norm_num) (mul_nonneg (by norm_num [sigma]) (add_nonneg hr ?_))
  exact Finset.sum_nonneg fun v hv => mul_nonneg (by positivity)
    (div_nonneg (hW v hv) (by positivity))

private def childAmount {s : SMExchangeInput} (A : FlowHistory s → ℚ)
    (u : FlowHistory s) (p : LocalPath s) : ℚ := (p.child u).elim 0 A

private def logPath {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s)
    (p : LocalPath s) : ProcessState s :=
  { a with recorded := a.recorded ++ [⟨u,p,gain (a.setOfGoods u) p⟩] }

private theorem activate_recorded {s : SMExchangeInput} (a : ProcessState s) (v : FlowHistory s) :
    (a.activate v).recorded = a.recorded := by
  unfold ProcessState.activate
  split
  · rfl
  · split <;> rfl

theorem step_recorded {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s)
    (p : LocalPath s) :
    (step a u (some p)).recorded = a.recorded ++ [⟨u,p,gain (a.setOfGoods u) p⟩] := by
  change ((p.child u).elim (logPath (spend a u) u p)
    (fun v => (logPath (spend a u) u p).activate v)).recorded = _
  cases h : p.child u
  · rfl
  · simp only [Option.elim_some, activate_recorded]
    rfl

private theorem step_load {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : LocalPath s) (g : Good s) :
    (step a u (some p)).load g = a.load g + if g ∈ p.trail.2 then 1 else 0 := by
  unfold ProcessState.load trailLoad
  rw [step_recorded]
  by_cases h : g ∈ p.trail.2 <;> simp [h]

private theorem step_risk {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : LocalPath s) (g : Good s) :
    (step a u (some p)).risk g = a.risk g +
      if p.freeEnd g then gain (a.setOfGoods u) p else 0 := by
  unfold ProcessState.risk
  rw [step_recorded]
  by_cases h : p.freeEnd g <;> simp [h]

private theorem step_resources {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (hm : 0 < s.projection.I.m) (a : ProcessState s) (ha : a.valid D)
    (u : FlowHistory s) (hu : u ∈ a.active) (p : LocalPath s) (hp : p ∈ D.paths u) (g : Good s) :
    (0 ≤ childAmount (fun v => U D v g) u p ∧ childAmount (fun v => U D v g) u p ≤ 1 ∧
      0 ≤ childAmount (fun v => W D v g) u p) ∧
    (activeProduct (step a u (some p)) (availableFactor D g) ≤
      activeProduct (spend a u) (availableFactor D g) * (1 + 2 * childAmount (fun v => U D v g) u p)) ∧
    (activeSum (step a u (some p)) (reservedCharge D g) ≤
      activeSum (spend a u) (reservedCharge D g) + childAmount (fun v => W D v g) u p) := by
  let next := logPath (spend a u) u p
  let F := availableFactor D g
  let C := reservedCharge D g
  have hF (v : FlowHistory s) (hv : v ∈ next.active) : 0 ≤ F v := by
    have h := ha.1 v hv
    have hU := ((subtreeCharges D he).1 v g h.1 h.2.1).1
    exact add_nonneg zero_le_one (div_nonneg hU (by positivity))
  change (_ ∧ _ ∧ _) ∧
    activeProduct ((p.child u).elim next (fun v => next.activate v)) F ≤
        activeProduct next F * (1 + 2 * childAmount (fun v => U D v g) u p) ∧
      activeSum ((p.child u).elim next (fun v => next.activate v)) C ≤
        activeSum next C + childAmount (fun v => W D v g) u p
  cases hv : p.child u with
  | none => simp [childAmount, hv]
  | some v =>
    have hu' := ha.1 u hu
    have hl := D.child_live he hu'.1 hu'.2.1 hu'.2.2 hp hv
    obtain ⟨hU,hU',hW,_⟩ := (subtreeCharges D he).1 v g hl.1 hl.2.1
    have hFv : 1 ≤ F v := le_add_of_nonneg_right (div_nonneg hU (by positivity))
    have hCv : 0 ≤ C v := div_nonneg hW (by positivity)
    have h := activation_bounds next v F C hF hFv hCv
    simp only [childAmount, hv, Option.elim_some]
    refine ⟨⟨hU,hU',hW⟩,h.1.trans ?_,h.2.trans_eq ?_⟩
    · exact mul_le_mul_of_nonneg_left (power_add_le hm hU hU')
        (Finset.prod_nonneg fun w hw => pow_nonneg (hF w hw) _)
    · rw [show (s.projection.I.m : ℚ) * C v = W D v g from
        mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt hm)]

private def addedVisit {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (u : FlowHistory s) (g : Good s) (p : LocalPath s) : ℚ :=
  ExchangeTree.mark (g ∈ p.trail.2) + 4 * childAmount (fun v => U D v g) u p

private def addedRisk {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (u : FlowHistory s) (g : Good s) (p : LocalPath s) : ℚ :=
  gain (a.setOfGoods u) p * ExchangeTree.mark (p.freeEnd g) +
    childAmount (fun v => W D v g) u p

private theorem attempt_expectations {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (hm : 0 < s.projection.I.m) (a : ProcessState s) (ha : a.valid D)
    (u : FlowHistory s) (hu : u ∈ a.active) (g : Good s)
    (law : AttemptLaw D u (a.setOfGoods u)) :
    (∑ k : PathIndex D u, law.probability (some k) * addedVisit D u g ((D.paths u).get k))
        ≤ U D u g / (s.projection.I.m : ℚ) ∧
    (∑ k : PathIndex D u, law.probability (some k) * addedRisk D a u g ((D.paths u).get k))
        ≤ W D u g / (16 * (s.projection.I.m : ℚ)) := by
  let ps := D.paths u
  let m : ℚ := s.projection.I.m
  have hm' : 0 < m := by dsimp [m]; exact_mod_cast hm
  let V := fun p => childAmount (fun v => U D v g) u p
  let H := fun p => childAmount (fun v => W D v g) u p
  let I := fun p : LocalPath s => ExchangeTree.mark (g ∈ p.trail.2)
  let J := fun p : LocalPath s => ExchangeTree.mark (p.freeEnd g)
  have hV (p : LocalPath s) (hp : p ∈ ps) : 0 ≤ V p :=
    (step_resources D he hm a ha u hu p hp g).1.1
  have hH (p : LocalPath s) (hp : p ∈ ps) : 0 ≤ H p :=
    (step_resources D he hm a ha u hu p hp g).1.2.2
  obtain ⟨_,_,_,hU,hW⟩ := (subtreeCharges D he).1 u g (ha.1 u hu).1 (ha.1 u hu).2.1
  constructor
  · calc
      (∑ k, law.probability (some k) * addedVisit D u g (ps.get k)) ≤
          ∑ k, (ps.get k).mass * (I (ps.get k) + V (ps.get k)) / m := by
        apply Finset.sum_le_sum
        intro k _
        let p := ps.get k
        have hI : 0 ≤ I p := ExchangeTree.mark_nonneg _
        have hV' := hV p (ps.get_mem k)
        have hl : 0 ≤ p.mass / (16 * m) :=
          div_nonneg (D.positive u p (ps.get_mem k)).1.le (by positivity)
        change law.probability (some k) * (I p + 4 * V p) ≤ p.mass * (I p + V p) / m
        calc
          _ ≤ p.mass / (16 * m) * (I p + 4 * V p) :=
            mul_le_mul_of_nonneg_right (law.path_le k) (by linarith)
          _ ≤ p.mass / (16 * m) * (16 * (I p + V p)) :=
            mul_le_mul_of_nonneg_left (by linarith) hl
          _ = _ := by field_simp
      _ = U D u g / m := by
        rw [← Finset.sum_div, sumAtPositions ps (fun p => p.mass * (I p + V p))]
        rw [hU]
        congr 2
        apply List.map_congr_left
        intro p _
        by_cases hp : g ∈ p.trail.2 <;> simp [I,V,ExchangeTree.mark,childAmount,hp]
  · calc
      (∑ k, law.probability (some k) * addedRisk D a u g (ps.get k)) ≤
          ∑ k, (ps.get k).mass * ((ps.get k).budget * J (ps.get k) + H (ps.get k)) /
            (16 * m) := by
        apply Finset.sum_le_sum
        intro k _
        let p := ps.get k
        have hJ : 0 ≤ J p := ExchangeTree.mark_nonneg _
        have hH' := hH p (ps.get_mem k)
        change law.probability (some k) * (gain (a.setOfGoods u) p * J p + H p) ≤ _
        calc
          _ = (law.probability (some k) * gain (a.setOfGoods u) p) * J p +
              law.probability (some k) * H p := by ring
          _ ≤ (p.mass * p.budget / (16 * m)) * J p +
              (p.mass / (16 * m)) * H p :=
            add_le_add (mul_le_mul_of_nonneg_right (law.charge_le k) hJ)
              (mul_le_mul_of_nonneg_right (law.path_le k) hH')
          _ = _ := by ring
      _ = W D u g / (16 * m) := by
        rw [← Finset.sum_div, sumAtPositions ps (fun p => p.mass * (p.budget * J p + H p))]
        rw [hW]
        congr 2
        apply List.map_congr_left
        intro p _
        change p.mass * (p.budget * ExchangeTree.mark (p.freeEnd g) + H p) =
          p.mass * ((if p.freeEnd g then p.budget else 0) + H p)
        by_cases hp : p.freeEnd g <;> simp [ExchangeTree.mark, hp]

private theorem activate_mem {s : SMExchangeInput} {a : ProcessState s} {v w : FlowHistory s}
    (h : w ∈ (a.activate v).active) : w = v ∨ w ∈ a.active := by
  unfold ProcessState.activate at h
  split at h
  · exact Or.inr h
  · split at h
    · exact Or.inr h
    · exact Finset.mem_insert.mp h

private theorem next_factor_nonneg {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (a : ProcessState s) (ha : a.valid D) (u : FlowHistory s)
    (hu : u ∈ a.active) (p : LocalPath s) (hp : p ∈ D.paths u) (g : Good s) :
    0 ≤ activeProduct (step a u (some p)) (availableFactor D g) := by
  apply Finset.prod_nonneg
  intro w hw
  apply pow_nonneg
  have hold (v : FlowHistory s) (hv : v ∈ a.active) : 0 ≤ availableFactor D g v :=
    add_nonneg zero_le_one
      (div_nonneg ((subtreeCharges D he).1 v g (ha.1 v hv).1 (ha.1 v hv).2.1).1 (by positivity))
  let next := logPath (spend a u) u p
  change w ∈ ((p.child u).elim next (fun v => next.activate v)).active at hw
  cases hv : p.child u with
  | none =>
    rw [hv] at hw
    exact hold w hw
  | some v =>
    rw [hv] at hw
    rcases activate_mem hw with rfl | hw
    · have hh := ha.1 u hu
      obtain ⟨hn,hd,_⟩ := D.child_live he hh.1 hh.2.1 hh.2.2 hp hv
      exact add_nonneg zero_le_one
        (div_nonneg ((subtreeCharges D he).1 w g hn hd).1 (by positivity))
    · exact hold w hw

private theorem stepGood_bound {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (hm : 0 < s.projection.I.m) (a : ProcessState s) (ha : a.valid D)
    (u : FlowHistory s) (hu : u ∈ a.active) (p : LocalPath s) (hp : p ∈ D.paths u) (g : Good s) :
    phiGood D (step a u (some p)) g ≤
      ((2 : ℚ) ^ a.load g * activeProduct (spend a u) (availableFactor D g)) *
        ((1 + addedVisit D u g p) * bracket D (spend a u) g +
          6 * (2 / sigma) * addedRisk D a u g p) := by
  let b := spend a u
  let F := availableFactor D g
  let c : ℚ := 2 / sigma
  let B := (2 : ℚ) ^ a.load g * activeProduct b F
  let H := bracket D b g
  let I := ExchangeTree.mark (g ∈ p.trail.2)
  let Q := 1 + addedVisit D u g p
  let K := addedRisk D a u g p
  let V := childAmount (fun v => U D v g) u p
  let R := childAmount (fun v => W D v g) u p
  obtain ⟨⟨hV,hV',hR⟩,hP,hC⟩ := step_resources D he hm a ha u hu p hp g
  have hactive (v : FlowHistory s) (hv : v ∈ b.active) :=
    (subtreeCharges D he).1 v g (ha.1 v hv).1 (ha.1 v hv).2.1
  have hI : 0 ≤ I := ExchangeTree.mark_nonneg _
  have hI' : I ≤ 1 := by
    dsimp [I, ExchangeTree.mark]
    split <;> norm_num
  have hQ' : Q ≤ 6 := by
    change 1 + (I + 4 * V) ≤ 6
    linarith
  have hK : 0 ≤ K :=
    add_nonneg (mul_nonneg ((s.valuation p.trail.1).marginal_nonneg _ _)
      (ExchangeTree.mark_nonneg _)) hR
  have hc : 0 ≤ c := by norm_num [c,sigma]
  have hB : 0 ≤ B := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun w hw => pow_nonneg
      (add_nonneg zero_le_one (div_nonneg (hactive w hw).1 (by positivity))) _)
  have hH : 0 ≤ H := bracket_nonneg D b g (ProcessState.risk_nonneg ha g)
    (fun w hw => (hactive w hw).2.2.1)
  have hpar : (1 + I) * (1 + 2 * V) ≤ Q := by
    change (1 + I) * (1 + 2 * V) ≤ 1 + (I + 4 * V)
    by_cases h : g ∈ p.trail.2 <;> simp only [I,ExchangeTree.mark,h,ite_true,ite_false] <;> linarith
  have hpow : (2 : ℚ) ^ (if g ∈ p.trail.2 then 1 else 0 : ℕ) = 1 + I := by
    by_cases h : g ∈ p.trail.2 <;> norm_num [I,ExchangeTree.mark,h]
  have hmul : (2 : ℚ) ^ (step a u (some p)).load g *
      activeProduct (step a u (some p)) F ≤ B * Q := by
    rw [step_load,pow_add,hpow]
    calc
      _ ≤ (2 : ℚ) ^ a.load g * (1 + I) * (activeProduct b F * (1 + 2 * V)) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      _ = B * ((1 + I) * (1 + 2 * V)) := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpar hB
  have hbr : bracket D (step a u (some p)) g ≤ H + c * K := by
    unfold H bracket
    rw [step_risk]
    have hJ : (if p.freeEnd g then gain (a.setOfGoods u) p else 0) =
        gain (a.setOfGoods u) p * ExchangeTree.mark (p.freeEnd g) := by
      by_cases h : p.freeEnd g <;> simp [ExchangeTree.mark,h]
    rw [hJ]
    calc
      _ ≤ (if s.projection.M g = none then 0 else 1) +
          c * (a.risk g + gain (a.setOfGoods u) p * ExchangeTree.mark (p.freeEnd g) +
            (activeSum b (reservedCharge D g) + R)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hC) hc)
      _ = _ := by
        rw [show b.risk g = a.risk g from rfl]
        dsimp [K,addedRisk, R, c]
        ring
  rw [phiGood_factored]
  change _ ≤ B * (Q * H + 6 * c * K)
  calc
    _ ≤ ((2 : ℚ) ^ (step a u (some p)).load g * activeProduct (step a u (some p)) F) *
        (H + c * K) :=
      mul_le_mul_of_nonneg_left hbr
        (mul_nonneg (by positivity) (next_factor_nonneg D he a ha u hu p hp g))
    _ ≤ (B * Q) * (H + c * K) := mul_le_mul_of_nonneg_right hmul
      (add_nonneg hH (mul_nonneg hc hK))
    _ = B * (Q * H + Q * (c * K)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hQ' (mul_nonneg hc hK))) hB

private theorem expectedGood {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (he : Explicit t)
    (hm : 0 < s.projection.I.m) (a : ProcessState s) (ha : a.valid D)
    (u : FlowHistory s) (hu : u ∈ a.active) (hr : 0 < a.remaining u)
    (law : AttemptLaw D u (a.setOfGoods u)) (g : Good s) :
    (∑ k, law.probability k * phiGood D (step a u (k.map (D.paths u).get)) g) ≤ phiGood D a g := by
  let b := spend a u
  let F := availableFactor D g
  let C := reservedCharge D g
  let B := (2 : ℚ) ^ a.load g * activeProduct b F
  let H := bracket D b g
  let c : ℚ := 2 / sigma
  let m : ℚ := s.projection.I.m
  let V : Option (PathIndex D u) → ℚ :=
    fun k => k.elim 0 (fun j => addedVisit D u g ((D.paths u).get j))
  let R : Option (PathIndex D u) → ℚ :=
    fun k => k.elim 0 (fun j => addedRisk D a u g ((D.paths u).get j))
  have hm' : 0 < m := by dsimp [m]; exact_mod_cast hm
  have hc : 0 ≤ c := by norm_num [c,sigma]
  have hactive (v : FlowHistory s) (hv : v ∈ b.active) :=
    (subtreeCharges D he).1 v g (ha.1 v hv).1 (ha.1 v hv).2.1
  have hU := (hactive u hu).1
  have hW := (hactive u hu).2.2.1
  have hH : 0 ≤ H := bracket_nonneg D b g (ProcessState.risk_nonneg ha g)
    (fun w hw => (hactive w hw).2.2.1)
  have hB : 0 ≤ B := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun w hw => pow_nonneg
      (add_nonneg zero_le_one (div_nonneg (hactive w hw).1 (by positivity))) _)
  have hF : 1 ≤ F u := le_add_of_nonneg_right (div_nonneg hU hm'.le)
  have hC : 0 ≤ C u := div_nonneg hW hm'.le
  have hpoint (k : Option (PathIndex D u)) :
      phiGood D (step a u (k.map (D.paths u).get)) g ≤
        B * ((1 + V k) * H + 6 * c * R k) := by
    cases k with
    | none =>
      rw [phiGood_factored]
      change B * H ≤ B * ((1 + 0) * H + 6 * c * 0)
      simp
    | some k => exact stepGood_bound D he hm a ha u hu _ ((D.paths u).get_mem k) g
  have hmean := attempt_expectations D he hm a ha u hu g law
  have hV : (∑ k, law.probability k * V k) ≤ U D u g / m := by
    rw [Fintype.sum_option]
    simpa [V] using hmean.1
  have hR : (∑ k, law.probability k * R k) ≤ W D u g / (16 * m) := by
    rw [Fintype.sum_option]
    simpa [R] using hmean.2
  have hfull : (∑ k, law.probability k * (1 + V k)) ≤ F u := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, law.total]
    exact add_le_add le_rfl hV
  have hscaled : 6 * c * (W D u g / (16 * m)) ≤ c * C u := by
    change 6 * c * (W D u g / (16 * m)) ≤ c * (W D u g / m)
    field_simp
    nlinarith [mul_nonneg hc hW]
  have hbr : bracket D a g = H + c * C u := by
    unfold H bracket
    rw [spentSum a C hu hr]
    change (if s.projection.M g = none then 0 else 1) +
      c * (a.risk g + (activeSum b C + C u)) =
      (if s.projection.M g = none then 0 else 1) + c * (a.risk g + activeSum b C) + c * C u
    ring
  calc
    _ ≤ ∑ k, law.probability k * (B * ((1 + V k) * H + 6 * c * R k)) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpoint k) (law.nonnegative k)
    _ = B * ((∑ k, law.probability k * (1 + V k)) * H +
        6 * c * (∑ k, law.probability k * R k)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ B * (F u * H + c * C u) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hfull hH)
        ((mul_le_mul_of_nonneg_left hR (by positivity)).trans hscaled)) hB
    _ ≤ B * (F u * H + F u * (c * C u)) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (by simpa only [mul_comm] using
        le_mul_of_one_le_right (mul_nonneg hc hC) hF)) hB
    _ = _ := by
      rw [phiGood_factored, hbr, spentProduct a F hu hr]
      change B * (F u * H + F u * (c * C u)) =
        (2 : ℚ) ^ a.load g * (activeProduct b F * F u) * (H + c * C u)
      dsimp [B]
      ring

-- uses: oneAttempt subtreeCharges
theorem oneStep {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (he : Explicit t)
    (hm : 0 < s.projection.I.m) (a : ProcessState s) (ha : a.valid D)
    (u : FlowHistory s) (hu : u ∈ a.active) (hr : 0 < a.remaining u)
    (law : AttemptLaw D u (a.setOfGoods u)) :
    (∑ k, law.probability k * phi D (step a u (k.map (D.paths u).get))) ≤ phi D a := by
  unfold phi
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun g _ => expectedGood D he hm a ha u hu hr law g) (by positivity)

-- uses: subtreeCharges
theorem cancel_le {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (he : Explicit t)
    (a : ProcessState s) (ha : a.valid D) (u : FlowHistory s) :
    phi D (cancel a u) ≤ phi D a := by
  have hrem (v : FlowHistory s) : (cancel a u).remaining v ≤ a.remaining v := by
    by_cases hv : v = u
    · subst v
      simp [cancel]
    · simp [cancel, Function.update, hv]
  unfold phi
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro g _
  let m : ℚ := s.projection.I.m
  let F := fun v => 1 + U D v g / m
  let C := fun (b : ProcessState s) v => (b.remaining v : ℚ) / m * W D v g
  have hnon (v : FlowHistory s) (hv : v ∈ a.active) :=
    (subtreeCharges D he).1 v g (ha.1 v hv).1 (ha.1 v hv).2.1
  have hF (v : FlowHistory s) (hv : v ∈ a.active) : 1 ≤ F v :=
    le_add_of_nonneg_right (div_nonneg (hnon v hv).1 (by positivity))
  have hP : (∏ v ∈ a.active, F v ^ (cancel a u).remaining v) ≤
      ∏ v ∈ a.active, F v ^ a.remaining v :=
    Finset.prod_le_prod₀ (fun v hv => pow_nonneg (zero_le_one.trans (hF v hv)) _)
      (fun v hv => pow_le_pow_right₀ (hF v hv) (hrem v))
  have hC : (∑ v ∈ a.active, C (cancel a u) v) ≤ ∑ v ∈ a.active, C a v :=
    Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hrem v)) (by positivity)) (hnon v hv).2.2.1
  have hcharge : 0 ≤ ∑ v ∈ a.active, C (cancel a u) v :=
    Finset.sum_nonneg fun v hv => mul_nonneg (by positivity) (hnon v hv).2.2.1
  let l : ℚ := if s.projection.M g = none then 0 else 1
  have hl : 0 ≤ l := by dsimp [l]; split <;> norm_num
  change (2 : ℚ) ^ a.load g * (∏ v ∈ a.active, F v ^ (cancel a u).remaining v) *
    (l + 2 / sigma * (a.risk g + ∑ v ∈ a.active, C (cancel a u) v)) ≤
      (2 : ℚ) ^ a.load g * (∏ v ∈ a.active, F v ^ a.remaining v) *
        (l + 2 / sigma * (a.risk g + ∑ v ∈ a.active, C a v))
  have hsig : 0 ≤ 2 / sigma := by norm_num [sigma]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) ?_ ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hC) hsig)
  · exact add_nonneg hl (mul_nonneg hsig (add_nonneg (ProcessState.risk_nonneg ha g) hcharge))
  · exact mul_nonneg (by positivity)
      (Finset.prod_nonneg fun v hv => pow_nonneg (zero_le_one.trans (hF v hv)) _)

end SantaClaus.Submodular
