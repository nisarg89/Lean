import RandomizedProportionalCake.Lower.ValueTreeProfile

/-!
One prefix or inverse-prefix probe exposes one root-to-leaf path. The returned
coordinate is fixed by the revealed labels, including at a cell junction.
All completions use the uniform density on each leaf supplied by the CDF.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.ValueTree

open FairDivision.Cake

open Set
open scoped BigOperators

structure Partial (P : Parameters) where
  choice : Path → Option Child
  internal : ∀ p, choice p ≠ none → p.length < P.depth
  prefix_closed : ∀ p c, choice (p ++ [c]) ≠ none → choice p ≠ none

def Partial.Agrees {P : Parameters} (A : Partial P) (T : Selector) : Prop :=
  ∀ p c, A.choice p = some c → T p = c

def Partial.Refines {P : Parameters} (A B : Partial P) : Prop :=
  ∀ p c, A.choice p = some c → B.choice p = some c

def Partial.Exposed {P : Parameters} (A : Partial P) (p : Path) : Prop :=
  p.length = P.depth ∧ ∀ j < p.length, A.choice (p.take j) ≠ none

def Partial.revealedHeavy {P : Parameters} (A : Partial P) (p : Path) : ℕ :=
  ((List.range p.length).filter (fun j =>
    match p[j]? with
    | some c => A.choice (p.take j) == some c
    | none => false)).length

def Partial.HeavyBound {P : Parameters} (A : Partial P) (t : ℕ) : Prop :=
  ∀ p : Path, p.length ≤ P.depth → A.revealedHeavy p ≤ t

def OnePathExtension {P : Parameters} (A B : Partial P) (p : Path) : Prop :=
  A.Refines B ∧ B.Exposed p ∧
  (∀ q, A.choice q = none → B.choice q ≠ none → ∃ j < p.length, q = p.take j) ∧
  ∀ j (hj : j < p.length), A.choice (p.take j) = none →
    B.choice (p.take j) ≠ some (p[j]'hj)

inductive Probe where
  | «prefix» (x : Point)
  | inverse (y : Point)

def Probe.physicalEnd : Probe → Point → Point
  | .prefix x, _ => x
  | .inverse _, answer => answer

def Probe.Answered (F : Point ≃o Point) : Probe → Point → Prop
  | .prefix x, answer => F x = answer
  | .inverse y, answer => F.symm y = answer

private def Known {P : Parameters} (A : Partial P) (p : Path) : Prop :=
  ∀ j < p.length, A.choice (p.take j) ≠ none

private theorem append_take (p s : Path) : (p ++ s).take p.length = p := by
  rw [List.take_append_of_le_length (le_refl p.length), List.take_length]

private theorem append_get_succ (p : Path) (c : Child) (s : Path) :
    (p ++ c :: s)[p.length]? = some c := by
  rw [List.getElem?_append_right (le_refl p.length), Nat.sub_self]
  rfl

private theorem take_eq_of_append {p q s : Path} (h : p ++ s = q) : q.take p.length = p :=
  h ▸ append_take p s

private theorem prefix_get_succ {p leaf : Path} {c : Child} (h : ∃ s, (p ++ [c]) ++ s = leaf) :
    leaf[p.length]? = some c := by
  obtain ⟨s, hs⟩ := h
  rw [← hs, List.append_assoc, List.singleton_append, append_get_succ]

private theorem take_prefix {p leaf : Path} (h : ∃ s, p ++ s = leaf) {j : ℕ}
    (hj : j ≤ p.length) : leaf.take j = p.take j := by
  obtain ⟨s, hs⟩ := h
  rw [← hs, List.take_append_of_le_length hj]

private def complete {P : Parameters} (A : Partial P) : Selector := fun p => (A.choice p).getD 0

private theorem complete_agrees {P : Parameters} (A : Partial P) : A.Agrees (complete A) := by
  intro p c hc
  simp [complete, hc]

theorem emptyPartial (P : Parameters) :
    ∃ A : Partial P, (∀ p, A.choice p = none) ∧ A.HeavyBound 0 := by
  let A : Partial P := ⟨fun _ => none, fun _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩
  refine ⟨A, fun _ => rfl, ?_⟩
  intro p _
  unfold Partial.revealedHeavy
  have he (j : ℕ) : (match p[j]? with
    | some c => A.choice (p.take j) == some c
    | none => false) = false := by cases p[j]? <;> rfl
  simp only [he, List.filter_false, List.length_nil, le_refl]

theorem completeSelector {P : Parameters} (A : Partial P) : ∃ T : Selector, A.Agrees T :=
  ⟨complete A, complete_agrees A⟩

private theorem agree_parent {P : Parameters} {A : Partial P} {T T' : Selector}
    (hT : A.Agrees T) (hT' : A.Agrees T') {q : Path} (h : A.choice q ≠ none) : T q = T' q := by
  cases he : A.choice q with
  | none => exact (h he).elim
  | some c => exact (hT q c he).trans (hT' q c he).symm

private theorem charts_congr (P : Parameters) (T T' : Selector) (p : Path)
    (h : ∀ j < p.length, T (p.take j) = T' (p.take j)) :
    density P T p = density P T' p ∧ massLeft P T p = massLeft P T' p := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton p c ih =>
    have hlen : (p ++ [c]).length = p.length + 1 := by simp
    have hproper (j : ℕ) (hj : j < p.length) : T (p.take j) = T' (p.take j) := by
      have he := h j (by rw [hlen]; omega)
      rwa [List.take_append_of_le_length hj.le] at he
    obtain ⟨hd, hm⟩ := ih hproper
    have hlast : T p = T' p := by
      have he := h p.length (by omega)
      rwa [append_take p [c]] at he
    exact ⟨by rw [(childCharts P T p c).1, (childCharts P T' p c).1, hd, hlast],
      by rw [(childCharts P T p c).2.1, (childCharts P T' p c).2.1, hd, hm, hlast]⟩

private theorem knownChart {P : Parameters} {A : Partial P} {p : Path} (hp : Known A p)
    (T T' : Selector) (hT : A.Agrees T) (hT' : A.Agrees T') :
    density P T p = density P T' p ∧ massLeft P T p = massLeft P T' p :=
  charts_congr P T T' p (fun i hi => agree_parent hT hT' (hp i hi))

/-- Revealing a path fixes its density and left mass rank in every completion. -/
theorem exposedChart {P : Parameters} (A : Partial P) {p : Path} (hp : A.Exposed p)
    (T T' : Selector) (hT : A.Agrees T) (hT' : A.Agrees T') :
    density P T p = density P T' p ∧ massLeft P T p = massLeft P T' p :=
  knownChart hp.2 T T' hT hT'

private def hit {P : Parameters} (A : Partial P) (q : Path) (j : ℕ) : Bool :=
  match q[j]? with
  | some c => A.choice (q.take j) == some c
  | none => false

private theorem hit_iff {P : Parameters} (A : Partial P) (q : Path) {j : ℕ} (hj : j < q.length) :
    hit A q j = true ↔ A.choice (q.take j) = some (q[j]'hj) := by
  unfold hit
  rw [List.getElem?_eq_getElem hj]
  simp

private theorem hit_finset {P : Parameters} (A : Partial P) (q : Path) :
    ((Finset.range q.length).filter (fun j => hit A q j = true)).card = A.revealedHeavy q := by
  let l := (List.range q.length).filter (hit A q)
  have he : (Finset.range q.length).filter (fun j => hit A q j = true) = l.toFinset := by
    ext j
    simp [l]
  rw [he, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rfl

private theorem new_hit_diverges {P : Parameters} {A B : Partial P} {p : Path}
    (h : OnePathExtension A B p) (q : Path) {j : ℕ} (hj : j < q.length)
    (hB : hit B q j = true) (hA : ¬ hit A q j = true) :
    ∃ hJP : j < p.length, q.take j = p.take j ∧ q[j]'hj ≠ p[j]'hJP := by
  have hb := (hit_iff B q hj).mp hB
  have hnone : A.choice (q.take j) = none := by
    cases he : A.choice (q.take j) with
    | none => rfl
    | some c =>
      have hc := Option.some.inj ((h.1 (q.take j) c he).symm.trans hb)
      exact (hA ((hit_iff A q hj).mpr (he.trans (congrArg some hc)))).elim
  obtain ⟨k, hk, hep⟩ := h.2.2.1 (q.take j) hnone (by simp [hb])
  have hkj : j = k := by
    have he := congrArg List.length hep
    simpa only [List.length_take_of_le hj.le, List.length_take_of_le hk.le] using he
  subst k
  refine ⟨hk, hep, fun he => ?_⟩
  apply h.2.2.2 j hk (hep ▸ hnone)
  rw [← hep, hb, he]

/-- Newly counted heavy edges lie at the first divergence from the exposed path. -/
theorem newHeavyBound {P : Parameters} {A B : Partial P} {p : Path}
    (h : OnePathExtension A B p) :
    ∀ q : Path, q.length ≤ P.depth → B.revealedHeavy q ≤ A.revealedHeavy q + 1 := by
  intro q _
  classical
  let old := (Finset.range q.length).filter (fun j => hit A q j = true)
  let new := (Finset.range q.length).filter (fun j => hit B q j = true)
  let gain := new \ old
  have hunion : new ⊆ old ∪ gain := by
    intro j hj
    by_cases hjo : j ∈ old
    · exact Finset.mem_union_left _ hjo
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hjo⟩)
  have hUnique {i j : ℕ} (hi : i ∈ gain) (hj : j ∈ gain) (hlt : i < j) : False := by
    simp only [gain, old, new, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hi hj
    obtain ⟨hiP, _, hineq⟩ := new_hit_diverges h q hi.1.1 hi.1.2 (fun hh => hi.2 ⟨hi.1.1, hh⟩)
    obtain ⟨_, hjeq, _⟩ := new_hit_diverges h q hj.1.1 hj.1.2 (fun hh => hj.2 ⟨hj.1.1, hh⟩)
    have hieq := congrArg (fun s : Path => s[i]?) hjeq
    rw [List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt hlt,
      List.getElem?_eq_getElem hi.1.1, List.getElem?_eq_getElem hiP] at hieq
    exact hineq (Option.some.inj hieq)
  have hone : gain.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (hUnique hi hj hlt).elim
    · exact he
    · exact (hUnique hj hi hgt).elim
  rw [← hit_finset A q, ← hit_finset B q]
  exact ((Finset.card_le_card hunion).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left hone _)

/-- An exposed path counts exactly the true heavy steps under every completion. -/
theorem exposedHeavyCount {P : Parameters} (A : Partial P) {p : Path} (hp : A.Exposed p)
    (T : Selector) (hT : A.Agrees T) : A.revealedHeavy p = heavyCount T p := by
  unfold Partial.revealedHeavy heavyCount
  apply congrArg List.length
  apply List.filter_congr
  intro j hj
  have h := List.mem_range.mp hj
  rw [List.getElem?_eq_getElem h]
  cases he : A.choice (p.take j) with
  | none => exact (hp.2 j h he).elim
  | some c => simp [hT (p.take j) c he, eq_comm]

/-- Low probe count gives the quantitative small-density conclusion for a revealed leaf. -/
theorem exposedLowDensity {P : Parameters} (A : Partial P) (t : ℕ) (ρ : ℝ)
    (hC : Real.exp (1 / 16 - 15 * P.C / 32) < ρ / 4)
    (ht : (t : ℝ) ≤ (P.depth : ℝ) / (16 * P.C)) (hcount : A.HeavyBound t)
    (T : Selector) (hT : A.Agrees T) (p : Path) (hp : A.Exposed p) :
    (∀ q : Path, (∃ rest, q ++ rest = p) → ¬P.Critical (density P T q)) ∧
    density P T p < ρ / 4 := by
  have hh := hcount p hp.1.le
  rw [exposedHeavyCount A hp T hT] at hh
  obtain ⟨hna, hd⟩ := fewHeavyEdges P T p hp.1 ((Nat.cast_le.mpr hh).trans ht)
  exact ⟨hna, hd.trans_lt hC⟩

theorem Partial.Refines.refl {P : Parameters} (A : Partial P) : A.Refines A :=
  fun _ _ h => h

theorem Partial.Refines.trans {P : Parameters} {A B C : Partial P}
    (hAB : A.Refines B) (hBC : B.Refines C) : A.Refines C :=
  fun p c h => hBC p c (hAB p c h)

theorem Partial.Refines.agrees {P : Parameters} {A B : Partial P} {T : Selector}
    (h : A.Refines B) (hT : B.Agrees T) : A.Agrees T :=
  fun p c hp => hT p c (h p c hp)

theorem Partial.Refines.exposed {P : Parameters} {A B : Partial P} {p : Path}
    (h : A.Refines B) (hp : A.Exposed p) : B.Exposed p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  cases he : A.choice (p.take i) with
  | none => exact (hp.2 i hi he).elim
  | some c => simp only [h (p.take i) c he, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem known_snoc {P : Parameters} {A : Partial P} {p : Path} (hp : Known A p)
    (hA : A.choice p ≠ none) (c : Child) : Known A (p ++ [c]) := by
  intro i hi
  have hie : i ≤ p.length := by simp only [List.length_append, List.length_singleton] at hi; omega
  rcases lt_or_eq_of_le hie with h | rfl
  · rw [List.take_append_of_le_length h.le]
    exact hp i h
  · rwa [append_take p [c]]

private def reveal {P : Parameters} (A : Partial P) (p : Path) (c : Child)
    (hp : p.length < P.depth) (hknown : Known A p) : Partial P where
  choice q := if q = p then some c else A.choice q
  internal q h := by
    by_cases he : q = p
    · rwa [he]
    · exact A.internal q (by simpa only [ite_eq_right he] using h)
  prefix_closed q b h := by
    by_cases he : q = p
    · simp [he]
    · rw [ite_eq_right he]
      by_cases hed : q ++ [b] = p
      · have hq : q.length < p.length := by
          rw [← hed, List.length_append, List.length_singleton]
          omega
        simpa only [take_eq_of_append hed] using hknown q.length hq
      · exact A.prefix_closed q b (by simpa only [ite_eq_right hed] using h)

private theorem reveal_refines {P : Parameters} (A : Partial P) (p : Path) (c : Child)
    (hp : p.length < P.depth) (hknown : Known A p) (hnone : A.choice p = none) :
    A.Refines (reveal A p c hp hknown) := by
  intro q b h
  by_cases he : q = p
  · simp [he, hnone] at h
  · simpa only [reveal, ite_eq_right he] using h

private def AtNode (P : Parameters) (T : Selector) (ask : Probe) (p : Path) : Prop :=
  match ask with
  | .prefix x => x ∈ physicalCell p
  | .inverse y => y ∈ massCell P T p

private theorem node_congr {P : Parameters} {A : Partial P} {p : Path} (hp : Known A p)
    (ask : Probe) (T T' : Selector) (hT : A.Agrees T) (hT' : A.Agrees T') :
    AtNode P T ask p ↔ AtNode P T' ask p := by
  cases ask with
  | «prefix» _ => rfl
  | inverse y =>
    obtain ⟨hd, hm⟩ := knownChart hp T T' hT hT'
    simp only [AtNode, massCell, mem_ofPred_eq, massRight, hd, hm]

private theorem rank_child (P : Parameters) (T : Selector) (p : Path) (y : Point)
    (hy : y ∈ massCell P T p) :
    ∃ c : Child, y ∈ massCell P T (p ++ [c]) ∧
      (y.val ≤ massRight P T (p ++ [1]) → c ≠ 2) ∧
      (massRight P T (p ++ [0]) < y.val → c ≠ 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := massChildJunctions P T p
  by_cases hleft : y.val ≤ massRight P T (p ++ [0])
  · refine ⟨0, ⟨h0 ▸ hy.1, hleft⟩, fun _ => by decide, fun h => (h.not_ge hleft).elim⟩
  · by_cases hmid : y.val ≤ massRight P T (p ++ [1])
    · exact ⟨1, ⟨h1 ▸ le_of_not_ge hleft, hmid⟩, fun _ => by decide, fun _ => by decide⟩
    · exact ⟨2, ⟨h2 ▸ le_of_not_ge hmid, h3 ▸ hy.2⟩,
        fun h => (hmid h).elim, fun _ => by decide⟩

private theorem any_child (P : Parameters) (T : Selector) (p : Path) (ask : Probe)
    (ha : AtNode P T ask p) : ∃ c : Child, AtNode P T ask (p ++ [c]) := by
  cases ask with
  | «prefix» x => exact physical_children_cover p ha
  | inverse y =>
    obtain ⟨c, hc, _⟩ := rank_child P T p y ha
    exact ⟨c, hc⟩

private theorem mass_right_first (P : Parameters) (T : Selector) (p : Path) :
    massRight P T (p ++ [0]) =
      massLeft P T p + density P T p * width p * P.fraction (density P T p) (T p) 0 := by
  rw [(childCharts P T p 0).2.2]
  norm_num [Fin.sum_univ_three]

private theorem mass_left_last (P : Parameters) (T : Selector) (p : Path) :
    massLeft P T (p ++ [2]) = massLeft P T p + density P T p * width p *
      (1 - P.fraction (density P T p) (T p) 2) := by
  rw [(childCharts P T p 2).2.1]
  have h := (fractions P (density P T p) (T p)).2
  rw [Fin.sum_univ_three] at h
  simp only [Fin.sum_univ_three]
  congr 1
  congr 1
  norm_num
  linarith only [h]

private structure Advance {P : Parameters} (A B : Partial P) (p : Path) (c : Child) : Prop where
  refines : A.Refines B
  changed : ∀ q, A.choice q = none → B.choice q ≠ none → q = p
  light : A.choice p = none → B.choice p ≠ some c
  known : Known B (p ++ [c])

private theorem fresh_advance {P : Parameters} (A : Partial P) (p : Path)
    (hp : p.length < P.depth) (hknown : Known A p) (hnone : A.choice p = none)
    (ask : Probe) (hAt : ∀ T : Selector, A.Agrees T → AtNode P T ask p) :
    ∃ B c, Advance A B p c ∧ ∀ T : Selector, B.Agrees T → AtNode P T ask (p ++ [c]) := by
  have hpackage (h c : Child) (hc : h ≠ c)
      (hAt : AtNode P (complete (reveal A p h hp hknown)) ask (p ++ [c])) :
      ∃ B c, Advance A B p c ∧ ∀ T : Selector, B.Agrees T → AtNode P T ask (p ++ [c]) := by
    let B := reveal A p h hp hknown
    have href := reveal_refines A p h hp hknown hnone
    have hn (q : Path) (hq : A.choice q ≠ none) : B.choice q ≠ none := by
      cases he : A.choice q with
      | none => exact (hq he).elim
      | some b =>
        rw [show B.choice q = some b from href q b he]
        simp
    have hbp : B.choice p = some h := by simp [B, reveal]
    have hkb := known_snoc (fun i hi => hn _ (hknown i hi)) (by simp [hbp]) c
    refine ⟨B, c, ⟨href, ?_, ?_, hkb⟩,
      fun T hT => (node_congr hkb ask _ T (complete_agrees B) hT).mp hAt⟩
    · intro q hq hb
      by_contra he
      exact hb (by simp [B, reveal, he, hq])
    · intro _ he
      exact hc (Option.some.inj (hbp.symm.trans he))
  cases ask with
  | «prefix» x =>
    obtain ⟨c, hc⟩ := physical_children_cover p (hAt (complete A) (complete_agrees A))
    let h : Child := if c = 0 then 1 else 0
    have he : h ≠ c := by
      unfold h
      split
      · rename_i hz
        rw [hz]
        decide
      · exact Ne.symm ‹c ≠ 0›
    exact hpackage h c he hc
  | inverse y =>
    let d := density P (complete A) p
    let a := massLeft P (complete A) p
    let m := d * width p
    let frac := P.fraction d 0 0
    let h : Child := if y.val ≤ a + m * frac then 2 else 0
    let B := reveal A p h hp hknown
    let T := complete B
    have hT : B.Agrees T := complete_agrees B
    have hx := hAt T ((reveal_refines A p h hp hknown hnone).agrees hT)
    obtain ⟨hd, hm⟩ := knownChart hknown (complete A) T (complete_agrees A)
      ((reveal_refines A p h hp hknown hnone).agrees hT)
    have hheavy : T p = h := hT p h (by simp [B, reveal])
    have hfrac : P.fraction (density P T p) (T p) (T p) = frac := by
      rw [← hd]
      simp [frac, d, Parameters.fraction, Parameters.multiplier]
    obtain ⟨c, hc, hlimit₁, hlimit₀⟩ := rank_child P T p y hx
    refine hpackage h c ?_ hc
    by_cases hy : y.val ≤ a + m * frac
    · have hh : h = 2 := ite_eq_left hy
      have hheavy' : T p = 2 := hheavy.trans hh
      have hmass : massLeft P T (p ++ [2]) = a + m * (1 - frac) := by
        have hhf : P.fraction (density P T p) (T p) 2 = frac := by
          conv_lhs => rw [← hheavy']
          exact hfrac
        rw [mass_left_last, hhf, ← hd, ← hm]
      have hhalf := ((fractions P d 0).1 0).2
      have hmpos : 0 ≤ m := mul_nonneg (treeBounds P (complete A) p).1.le (width_pos p).le
      have hle := mul_le_mul_of_nonneg_left (show frac ≤ 1 - frac by linarith only [hhalf]) hmpos
      have hY : y.val ≤ massRight P T (p ++ [1]) := by
        rw [← (massChildJunctions P T p).2.2.1, hmass]
        linarith only [hy, hle]
      rw [hh]
      exact Ne.symm (hlimit₁ hY)
    · have hh : h = 0 := ite_eq_right hy
      have hheavy' : T p = 0 := hheavy.trans hh
      have hmass : massRight P T (p ++ [0]) = a + m * frac := by
        have hhf : P.fraction (density P T p) (T p) 0 = frac := by
          conv_lhs => rw [← hheavy']
          exact hfrac
        rw [mass_right_first, hhf, ← hd, ← hm]
      have hY : massRight P T (p ++ [0]) < y.val := hmass ▸ not_le.mp hy
      rw [hh]
      exact Ne.symm (hlimit₀ hY)

private theorem advance_probe {P : Parameters} (A : Partial P) (p : Path)
    (hp : p.length < P.depth) (hknown : Known A p)
    (ask : Probe) (hAt : ∀ T : Selector, A.Agrees T → AtNode P T ask p) :
    ∃ B c, Advance A B p c ∧ ∀ T : Selector, B.Agrees T → AtNode P T ask (p ++ [c]) := by
  by_cases hnone : A.choice p = none
  · exact fresh_advance A p hp hknown hnone ask hAt
  · obtain ⟨c, hc⟩ := any_child P (complete A) p ask (hAt (complete A) (complete_agrees A))
    have hk := known_snoc hknown hnone c
    exact ⟨A, c, ⟨Partial.Refines.refl A, fun _ h₁ h₂ => (h₂ h₁).elim,
      fun h => (hnone h).elim, hk⟩,
      fun T hT => (node_congr hk ask _ T (complete_agrees A) hT).mp hc⟩

private theorem follow_descent {P : Parameters}
    (atNode : Selector → Path → Prop)
    (advance : ∀ (A : Partial P) (p : Path), p.length < P.depth → Known A p →
      (∀ T : Selector, A.Agrees T → atNode T p) →
      ∃ B c, Advance A B p c ∧ ∀ T : Selector, B.Agrees T → atNode T (p ++ [c]))
    (A : Partial P) (p : Path) (k : ℕ)
    (hl : p.length + k = P.depth) (hknown : Known A p)
    (hAt : ∀ T : Selector, A.Agrees T → atNode T p) :
    ∃ B leaf, (∃ s, p ++ s = leaf) ∧ OnePathExtension A B leaf ∧
      ∀ T : Selector, B.Agrees T → atNode T leaf := by
  induction k generalizing A p with
  | zero =>
    exact ⟨A, p, ⟨[], List.append_nil _⟩, ⟨Partial.Refines.refl A,
      ⟨by simpa using hl, hknown⟩, fun _ h₁ h₂ => (h₂ h₁).elim, fun j hj h => (hknown j hj h).elim⟩,
      hAt⟩
  | succ k ih =>
    obtain ⟨B, c, step, hchild⟩ := advance A p (by omega) hknown hAt
    have hlen : (p ++ [c]).length + k = P.depth := by simp; omega
    obtain ⟨C, leaf, hpref, hstep, hfinish⟩ := ih B (p ++ [c]) hlen step.known hchild
    have hpref' : ∃ s, p ++ s = leaf := by
      obtain ⟨s, hs⟩ := hpref
      exact ⟨[c] ++ s, by rw [← List.append_assoc, hs]⟩
    have hstrict : p.length < leaf.length := by
      obtain ⟨s, hs⟩ := hpref
      rw [← hs]
      simp
    have hpTake : leaf.take p.length = p := by
      rw [take_prefix hpref' le_rfl, List.take_length]
    have hpGet := prefix_get_succ hpref
    refine ⟨C, leaf, hpref', ⟨step.refines.trans hstep.1, hstep.2.1, ?_, ?_⟩, hfinish⟩
    · intro q hA hC
      by_cases hB : B.choice q = none
      · exact hstep.2.2.1 q hB hC
      · exact ⟨p.length, hstrict, (step.changed q hA hB).trans hpTake.symm⟩
    · intro j hj hA
      by_cases hB : B.choice (leaf.take j) = none
      · exact hstep.2.2.2 j hj hB
      · have he := step.changed (leaf.take j) hA hB
        have hj' : j = p.length := by
          have hb := congrArg List.length he
          simpa only [List.length_take_of_le hj.le] using hb
        subst j
        have hcEq := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hpGet)
        rw [hpTake] at hA ⊢
        rw [hcEq]
        cases hBp : B.choice p with
        | none => exact (hB (by simpa only [hpTake] using hBp)).elim
        | some h =>
          intro heC
          have he' := Option.some.inj ((hstep.1 p h hBp).symm.trans heC)
          exact step.light hA (hBp.trans (congrArg some he'))

private theorem follow_probe {P : Parameters} (A : Partial P) (p : Path) (k : ℕ)
    (hl : p.length + k = P.depth) (hknown : Known A p) (ask : Probe)
    (hAt : ∀ T : Selector, A.Agrees T → AtNode P T ask p) :
    ∃ B leaf, (∃ s, p ++ s = leaf) ∧ OnePathExtension A B leaf ∧
      ∀ T : Selector, B.Agrees T → AtNode P T ask leaf :=
  follow_descent (fun T q => AtNode P T ask q)
    (fun B q hq hqKnown hqAt => advance_probe B q hq hqKnown ask hqAt) A p k hl hknown hAt

/-- Updating a node's own choice keeps that node's density and rank. -/
theorem chart_update_self (P : Parameters) (T : Selector) (p : Path) (h : Child) :
    density P (Function.update T p h) p = density P T p ∧
      massLeft P (Function.update T p h) p = massLeft P T p := by
  apply charts_congr
  intro j hj
  have hne : p.take j ≠ p := by
    intro hEq
    have hLen := congrArg List.length hEq
    rw [List.length_take_of_le hj.le] at hLen
    omega
  exact Function.update_of_ne hne h T

/-- An alternative rank chart can reuse the ternary path-exposure invariant.
The caller supplies the child containing the target and, at an unchosen node,
can put the target outside the chosen special child. -/
theorem exposeRootToLeaf {P : Parameters} (A : Partial P)
    (atNode : Selector → Path → Prop)
    (congrAt : ∀ (T T' : Selector) (p : Path),
      density P T p = density P T' p → massLeft P T p = massLeft P T' p →
        (atNode T p ↔ atNode T' p))
    (anyChild : ∀ T p, atNode T p → ∃ c : Child, atNode T (p ++ [c]))
    (freshChild : ∀ T p, atNode T p →
      ∃ h c : Child, h ≠ c ∧ atNode (Function.update T p h) (p ++ [c]))
    (hroot : ∀ T : Selector, A.Agrees T → atNode T []) :
    ∃ B p, OnePathExtension A B p ∧ ∀ T : Selector, B.Agrees T → atNode T p := by
  have hcongr {B : Partial P} {p : Path} (hp : Known B p)
      (T T' : Selector) (hT : B.Agrees T) (hT' : B.Agrees T') :
      atNode T p ↔ atNode T' p := by
    obtain ⟨hd, hm⟩ := knownChart hp T T' hT hT'
    exact congrAt T T' p hd hm
  have advance (B : Partial P) (p : Path) (hp : p.length < P.depth) (hk : Known B p)
      (hAt : ∀ T : Selector, B.Agrees T → atNode T p) :
      ∃ C c, Advance B C p c ∧
        ∀ T : Selector, C.Agrees T → atNode T (p ++ [c]) := by
    by_cases hnone : B.choice p = none
    · obtain ⟨h, c, hne, hChild⟩ :=
        freshChild (complete B) p (hAt (complete B) (complete_agrees B))
      let C := reveal B p h hp hk
      have href := reveal_refines B p h hp hk hnone
      have hCp : C.choice p = some h := by simp [C, reveal]
      have hknown : Known C (p ++ [c]) := by
        apply known_snoc _ (by simp [hCp])
        intro j hj
        have hj₁ := hk j hj
        cases he : B.choice (p.take j) with
        | none => exact (hj₁ he).elim
        | some b =>
          have hchoice : C.choice (p.take j) = some b := href _ _ he
          simp [hchoice]
      have hselector : complete C = Function.update (complete B) p h := by
        funext q
        by_cases hq : q = p
        · simp [hq, complete, hCp]
        · simp [complete, C, reveal, hq]
      refine ⟨C, c, ⟨href, ?_, ?_, hknown⟩, fun T hT => ?_⟩
      · intro q hq hnew
        by_contra he
        exact hnew (by simp [C, reveal, he, hq])
      · intro _ hq
        exact hne (Option.some.inj (hCp.symm.trans hq))
      · apply (hcongr hknown (complete C) T (complete_agrees C) hT).mp
        rwa [hselector]
    · obtain ⟨c, hc⟩ := anyChild (complete B) p (hAt (complete B) (complete_agrees B))
      have hknown := known_snoc hk hnone c
      exact ⟨B, c, ⟨Partial.Refines.refl B, fun _ h₁ h₂ => (h₂ h₁).elim,
        fun h => (hnone h).elim, hknown⟩,
        fun T hT => (hcongr hknown (complete B) T (complete_agrees B) hT).mp hc⟩
  obtain ⟨B, p, _, hpath, hAt⟩ :=
    follow_descent atNode advance A [] P.depth (by simp) (by simp [Known]) hroot
  exact ⟨B, p, hpath, hAt⟩

/-- Expose one leaf and return its uniquely determined forward or inverse CDF value. -/
theorem answerProbe {P : Parameters} (A : Partial P) (ask : Probe) :
    ∃ (B : Partial P) (p : Path) (answer : Point),
      OnePathExtension A B p ∧ ask.physicalEnd answer ∈ physicalCell p ∧
      ∀ (T : Selector) (F : Point ≃o Point),
        B.Agrees T → FitsCDF P T F → ask.Answered F answer := by
  have hroot (T : Selector) (_ : A.Agrees T) : AtNode P T ask [] := by
    cases ask with
    | «prefix» x =>
      change left [] ≤ x.val ∧ x.val ≤ right []
      rw [left_nil, right_nil]
      exact x.property
    | inverse y =>
      change massLeft P T [] ≤ y.val ∧ y.val ≤ massRight P T []
      simpa [massLeft, massRight, density, nodeData] using
        (show (0 : ℝ) ≤ y.val ∧ y.val ≤ 1 from y.property)
  obtain ⟨B, p, _, hB, hEnd⟩ := follow_probe A [] P.depth (by simp) (by simp [Known]) ask hroot
  obtain ⟨T, hT⟩ := completeSelector B
  obtain ⟨F, hF⟩ := cdfExists P T
  have hp := hB.2.1.1
  have heq (x : Point) (hx : x ∈ physicalCell p) (T' : Selector) (F' : Point ≃o Point)
      (hT' : B.Agrees T') (hF' : FitsCDF P T' F') : F' x = F x := by
    obtain ⟨hd, hm⟩ := exposedChart B hB.2.1 T' T hT' hT
    apply Subtype.ext
    rw [hF'.2.2.2 p hp x hx, hF.2.2.2 p hp x hx, hd, hm]
  cases ask with
  | «prefix» x => exact ⟨B, p, F x, hB, hEnd T hT, heq x (hEnd T hT)⟩
  | inverse y =>
    have hy : F.symm y ∈ physicalCell p := by
      apply (hF.2.2.1 p hp.le (F.symm y)).mpr
      rw [F.apply_symm_apply]
      exact hEnd T hT
    refine ⟨B, p, F.symm y, hB, hy, fun T' F' hT' hF' => ?_⟩
    change F'.symm y = F.symm y
    apply F'.injective
    rw [F'.apply_symm_apply, heq _ hy T' F' hT' hF', F.apply_symm_apply]

end RandomizedProportionalCake.ValueTree
