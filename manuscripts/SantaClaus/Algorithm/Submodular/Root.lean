import SantaClaus.Algorithm.Submodular.Potential
import SantaClaus.Algorithm.RootFlow
import SantaClaus.Algorithm.TerminalObjective
import Algorithms.SC.IntegralRounding
import SantaClaus.Algorithm.ExtractRoot
import SantaClaus.Algorithm.RationalEstimate
import SantaClaus.Algorithm.RootOutput
import SantaClaus.Algorithm.TraceSerialize
import SantaClaus.Algorithm.Submodular.Layout
import SantaClaus.Algorithm.ExchangeNumbers

/-! Integral root paths and the evaluated expectation used to choose them. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular
open SantaClaus.ExchangeTree (Flow)
open Relation

def rootFactor {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (i : Agent s) (g : Good s) : ℚ :=
  (1 + U D [i] g / (s.projection.I.m : ℚ)) ^ s.projection.I.m

def rootObjective {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (x : Agent s → ℚ) : ℚ :=
  let A := rootFactor D
  (∑ g : Good s,
    ((if s.projection.M g = none then 0 else 1) *
      (∏ i : Agent s, (1 + x i * (A i g - 1))) +
    2 / sigma * (∑ i : Agent s, x i * A i g * W D [i] g *
      (∏ j ∈ Finset.univ.erase i, (1 + x j * (A j g - 1)))))) / (2 : ℚ) ^ s.kappa

structure RootChoice {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) where
  initial : List (Trail s)
  endpoints : Finset (Agent s)
  initial_legal : initialSC s.projection initial
  terminal : ∀ p ∈ initial, ∃ i ∈ endpoints, bigTrail s.projection p.1 p.2 (some i)
  terminal_exact : ∀ i ∈ endpoints, ∃ p ∈ initial, bigTrail s.projection p.1 p.2 (some i)
  live : ∀ i ∈ endpoints, 0 < (t.flow [i]).mass

def RootChoice.state {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) : ProcessState s where
  active := r.endpoints.image (fun i => [i])
  remaining u := if u ∈ r.endpoints.image (fun i => [i]) then s.projection.I.m else 0
  recorded := []

private theorem root_entry_bound {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (e : RootEdge s.projection) : 0 ≤ rootRat (t.flow []) e ∧ rootRat (t.flow []) e ≤ 1 := by
  have hu : ([] : FlowHistory s).length ≤ s.projection.h := Nat.zero_le _
  obtain ⟨_, first, more, empty, stop, _, source, _⟩ := h.localFlow [] hu
  have used (g : Good s) : (t.flow []).load g ≤ 1 := (h.load_le [] hu g).trans h.root.le
  rcases e with i | ⟨i,g⟩ | g | i
  · exact ⟨add_nonneg (empty i).1 (Finset.sum_nonneg fun g _ => (first i g).1), (source rfl).1 i⟩
  · have hn (j : Agent s) (_ : j ∈ Finset.univ) : 0 ≤ (t.flow []).first j g + (t.flow []).more j g :=
      add_nonneg (first j g).1 (more j g).1
    exact ⟨hn i (Finset.mem_univ i),
      (Finset.single_le_sum hn (Finset.mem_univ i)).trans (used g)⟩
  · exact ⟨h.load_nonneg [] hu g, used g⟩
  · exact ⟨stop i, (h.stop_le [] hu i).trans h.root.le⟩

private theorem root_balance_explicit {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (v : RootVertex s.projection) :
    (rootNetwork s.projection).netRat (rootRat (t.flow [])) v = (rootDemand s.projection v : ℚ) := by
  let p := s.projection
  let x := rootRat (t.flow [])
  obtain ⟨_, _, _, _, _, balance, source, _⟩ := h.localFlow [] (Nat.zero_le _)
  have ha (i : Agent s) : (rootNetwork p).netRat x (rootAgent p i) = 0 := by
    rw [root_balance_agent]
    change ((t.flow []).empty i + ∑ g, (t.flow []).first i g) -
      (∑ g, ((t.flow []).first i g + (t.flow []).more i g)) +
      ((t.flow []).arrival i - (t.flow []).stop i) = 0
    rw [Finset.sum_add_distrib]
    linarith only [balance i]
  have hg (g : Good s) : (rootNetwork p).netRat x (rootGood p g) = 0 := by
    rw [root_balance_good]
    exact sub_self ((t.flow []).load g)
  have ht : (rootNetwork p).netRat x (some none) = (s.nu : ℚ) := by
    rw [root_balance_sink]
    exact (source rfl).2.2
  change (rootNetwork p).netRat x v = (rootDemand p v : ℚ)
  rcases v with _ | (_ | (i | g))
  · have total := (rootNetwork p).netRat_sum x
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type, ht] at total
    unfold rootAgent at ha
    unfold rootGood at hg
    simp only [ha, hg, Finset.sum_const_zero, add_zero] at total
    rw [rootDemand, Int.cast_neg, Int.cast_natCast]
    exact eq_neg_of_add_eq_zero_left total
  · rw [rootDemand, Int.cast_natCast]
    exact ht
  · rw [rootDemand, Int.cast_zero]
    exact ha i
  · rw [rootDemand, Int.cast_zero]
    exact hg g

private theorem root_start_zero {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (i : Agent s) (hi : i ∉ s.projection.R) : (t.flow []).starts i = 0 := by
  obtain ⟨_, first, _, empty, _⟩ := h.localFlow [] (Nat.zero_le _)
  rw [ExchangeTree.Flow.starts, (empty i).2 (fun he => hi he.2), zero_add]
  exact Finset.sum_eq_zero fun g _ => (first i g).2 (by simp [ExchangeTree.legal, hi])

private theorem root_small_zero {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (i : Agent s) (g : Good s) (hg : s.projection.I.v i g < s.delta) :
    (t.flow []).first i g + (t.flow []).more i g = 0 := by
  obtain ⟨_, first, more, _⟩ := h.localFlow [] (Nat.zero_le _)
  rw [(first i g).2 (by
    simp only [ExchangeTree.legal, ite_true]
    exact fun he => hg.not_ge he.2), (more i g).2 hg, add_zero]

private theorem root_free_zero {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (g : Good s) (hg : s.projection.M g = none) : (t.flow []).load g = 0 := by
  let f := t.flow []
  obtain ⟨_, _, _, _, _, balance, source, _⟩ := h.localFlow [] (Nat.zero_le _)
  have hb : ∑ g, f.load g = ∑ i, f.arrival i := by
    have he (i : Agent s) : (∑ g, (f.first i g + f.more i g)) =
        f.starts i + f.arrival i - f.stop i := by
      rw [Finset.sum_add_distrib, ExchangeTree.Flow.starts]
      have hb := balance i
      change f.stop i + ∑ g, f.more i g = f.empty i + f.arrival i at hb
      linarith only [hb]
    simp only [ExchangeTree.Flow.load]
    rw [Finset.sum_comm]
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs : ∑ i, f.starts i = ∑ i, f.stop i :=
      (source rfl).2.1.trans (source rfl).2.2.symm
    rw [hs]
    ring
  let gap (j : Good s) := f.load j - ∑ i, if s.projection.M j = some i then f.load j else 0
  have hp (j : Good s) (_ : j ∈ Finset.univ) : 0 ≤ gap j := by
    unfold gap
    cases mj : s.projection.M j with
    | none => simpa [mj] using h.load_nonneg [] (Nat.zero_le _) j
    | some i => simp
  have hz : ∑ j, gap j = 0 := by
    unfold gap
    rw [Finset.sum_sub_distrib, hb]
    unfold ExchangeTree.Flow.arrival
    rw [Finset.sum_comm, sub_self]
  have he := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hz g (Finset.mem_univ _)
  simpa [gap, hg, f] using he

private structure RootSupport (p : ExchangeInput) (x : RootEdge p → ℚ) : Prop where
  start_zero : ∀ i, i ∉ p.R → x (.inl i) = 0
  free_zero : ∀ g, p.M g = none → viaGood x g = 0
  small_zero : ∀ i g, p.I.v i g < 1 / ExchangeTree.loss p → rootVisitWeight x i g = 0

section
variable {p : ExchangeInput} {T : ExchangeTree.History p → Flow p} {x : RootEdge p → ℚ}


private theorem supported_start (r : RoundedRoot T x) (support : RootSupport p x) {i : ExchangeTree.Agent p}
    (hi : x (.inl i) = 1) : i ∈ p.R ∧ rootActive x i := by
  refine ⟨?_,?_⟩
  · by_contra hn
    have he := support.start_zero i hn
    exact zero_ne_one (he.symm.trans hi)
  · rw [rootActive, hi]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => ?_)
    split
    · exact r.nonneg _
    · exact le_rfl

private theorem supported_used (r : RoundedRoot T x) (support : RootSupport p x) {g : ExchangeTree.Good p}
    (hg : viaGood x g = 1) : ∃ i, p.M g = some i ∧ rootActive x i := by
  cases hm : p.M g with
  | none =>
    have he : viaGood x g = 0 := support.free_zero g hm
    exact (zero_ne_one (he.symm.trans hg)).elim
  | some i =>
    refine ⟨i,rfl,?_⟩
    have ho : ownerIn x i = viaGood x g := by
      unfold ownerIn
      rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g), ite_eq_left hm]
      · rfl
      · exact fun k _ hk => ite_eq_right (fun hmk => hk (p.single i k g hmk hm))
    rw [rootActive, ho, hg]
    exact le_add_of_nonneg_left (r.nonneg _)

private theorem supported_advance (r : RoundedRoot T x) (support : RootSupport p x) (i : ExchangeTree.Agent p)
    (hi : rootActive x i) (ht : x (rootExit p i) ≠ 1) :
    ∃ g j, rootVisitWeight x i g = 1 ∧ 1 / ExchangeTree.loss p ≤ p.I.v i g ∧ p.M g = some j ∧
      rootActive x j := by
  have hv : ∃ g, rootVisitWeight x i g = 1 := by
    by_contra! hn
    have hz : (∑ g, rootVisitWeight x i g) = 0 :=
      Finset.sum_eq_zero fun g _ => (r.binary _).resolve_right (hn g)
    have hb := r.agent_eq i
    rw [hz, (r.binary _).resolve_right ht] at hb
    unfold rootActive at hi
    linarith
  obtain ⟨g,hg⟩ := hv
  obtain ⟨j,hm,hj⟩ := supported_used r support (r.visited hg).1
  refine ⟨g,j,hg,?_,hm,hj⟩
  by_contra! hs
  have hh : rootVisitWeight x i g = 0 :=
    support.small_zero i g hs
  exact zero_ne_one (hh.symm.trans hg)

private theorem supported_origin_sum (r : RoundedRoot T x) (support : RootSupport p x) :
    ∑ i, x (.inl i) = ∑ i, x (rootExit p i) := by
  have hg : (∑ i, ownerIn x i) = ∑ g, viaGood x g := by
    unfold ownerIn
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    cases hm : p.M g with
    | none =>
      have he : viaGood x g = 0 := support.free_zero g hm
      simp [he]
    | some j => simp [viaGood]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => r.agent_eq i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, hg] at he
  simp_rw [r.good_eq] at he
  linarith

private theorem supported_count (r : RoundedRoot T x) (support : RootSupport p x) :
    (starting x).card = (p.R.card + 1)/2 ∧ (ending x).card = (p.R.card + 1)/2 := by
  have hk (f : ExchangeTree.Agent p → RootEdge p) :
      ∑ i, x (f i) = ((Finset.univ.filter (fun i => x (f i) = 1)).card : ℚ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases r.binary (f i) with he|he <;> simp [he]
  have ht := r.balance (some none)
  rw [root_balance_sink, rootDemand, Int.cast_natCast] at ht
  have hs := (supported_origin_sum r support).trans ht
  rw [hk (fun i => .inl i)] at hs
  rw [hk (rootExit p)] at ht
  unfold starting ending
  exact ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩

private theorem supported_trace (r : RoundedRoot T x) (support : RootSupport p x)
    (S : Finset (ExchangeTree.Agent p)) (i : ExchangeTree.Agent p) (hi : i ∈ S) (hon : rootActive x i)
    (hsrc : ∀ k ∈ S, ¬rootStep x k i)
    (hcl : ∀ k ∈ S, ∀ j, rootStep x k j → j ∈ S) :
    ∃ (gs : List (ExchangeTree.Good p)) (e : ExchangeTree.Agent p), bigTrail p i gs (some e) ∧
      gs.Nodup ∧ ReflTransGen (rootStep x) i e ∧ x (rootExit p e) = 1 ∧
      ∀ g ∈ gs, ∃ j ∈ S, rootVisitWeight x j g = 1 ∧ ReflTransGen (rootStep x) i j := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases ht : x (rootExit p i) = 1
    · exact ⟨[],i,rfl, by simp,.refl,ht,by simp⟩
    obtain ⟨g,j,hg,hbig,hm,hj⟩ := supported_advance r support i hon ht
    have e : rootStep x i j := ⟨g,hg,hm⟩
    have hjne : j ≠ i := fun he => hsrc i hi (he ▸ e)
    have hjS : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hjne,hcl i hi j e⟩
    have hsrc' : ∀ k ∈ S.erase i, ¬rootStep x k j := by
      intro k hk hk'
      exact (Finset.mem_erase.mp hk).1 (r.prev hk' e)
    have hcl' : ∀ k ∈ S.erase i, ∀ v, rootStep x k v → v ∈ S.erase i := by
      intro k hk v hv
      have hk' := (Finset.mem_erase.mp hk).2
      refine Finset.mem_erase.mpr ⟨?_,hcl k hk' v hv⟩
      rintro rfl
      exact hsrc k hk' hv
    obtain ⟨us,t,hb,hnd,hr,he,hv⟩ :=
      ih (S.erase i) (Finset.erase_ssubset hi) j hjS hj hsrc' hcl'
    refine ⟨g::us,t,?_,List.nodup_cons.mpr ⟨?_,hnd⟩,.head e hr,he,?_⟩
    · rw [bigTrail, hm]
      exact ⟨hbig,hb⟩
    · intro hgu
      obtain ⟨k,hk,hkg,_⟩ := hv g hgu
      exact (Finset.mem_erase.mp hk).1 ((r.visited hg).2 k hkg)
    · intro v hvg
      rcases List.mem_cons.mp hvg with rfl|hu
      · exact ⟨i,hi,hg,.refl⟩
      obtain ⟨k,hk,hkv,hrk⟩ := hv v hu
      exact ⟨k,(Finset.mem_erase.mp hk).2,hkv,.head e hrk⟩

private theorem supported_extract (r : RoundedRoot T x) (support : RootSupport p x) :
    ∃ paths : List (TrailSC p), initialSC p paths ∧
      (∀ t ∈ paths, ∃ i ∈ ending x, bigTrail p t.1 t.2 (some i)) ∧
      (∀ i ∈ ending x, ∃ t ∈ paths, bigTrail p t.1 t.2 (some i)) := by
  let S := starting x
  have hi (i : ExchangeTree.Agent p) (hS : i ∈ S) := supported_start r support (Finset.mem_filter.mp hS).2
  have hx (i : ExchangeTree.Agent p) :
      ∃ (gs : List (ExchangeTree.Good p)) (e : ExchangeTree.Agent p), i ∈ S →
        bigTrail p i gs (some e) ∧ gs.Nodup ∧ ReflTransGen (rootStep x) i e ∧
          e ∈ ending x ∧ ∀ g ∈ gs, ∃ j, rootVisitWeight x j g = 1 ∧ ReflTransGen (rootStep x) i j := by
    by_cases hS : i ∈ S
    · have hn (k : ExchangeTree.Agent p) (_ : k ∈ Finset.univ) : ¬ rootStep x k i := by
        rintro ⟨g,_,hg⟩
        exact p.unmatched _ (hi i hS).1 g hg
      obtain ⟨gs,e,hb,hd,hr,he,hv⟩ := supported_trace r support _ i (Finset.mem_univ _) (hi i hS).2 hn
        (fun _ _ _ _ => Finset.mem_univ _)
      exact ⟨gs,e,fun _ => ⟨hb,hd,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,
        fun g hg => by simpa using hv g hg⟩⟩
    · exact ⟨[],i,fun h' => (hS h').elim⟩
  choose gs e hs using hx
  have hinj : Set.InjOn e S := by
    intro i h₁ j h₂ he
    have he' := (hs i h₁).2.2.1
    rw [he] at he'
    exact r.separate (hi i h₁).1 (hi j h₂).1 he' (hs j h₂).2.2.1
  have image : S.image e = ending x := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i hi' => (hs i hi').2.2.2.1) ?_
    rw [Finset.card_image_of_injOn hinj, (supported_count r support).2]
    exact (supported_count r support).1.ge
  refine ⟨S.toList.map fun i => (i,gs i), ⟨?_,?_,?_,?_⟩,?_,?_⟩
  · simp [S,(supported_count r support).1]
  · simpa [Function.comp_def] using S.nodup_toList
  · rw [List.flatMap_map,List.nodup_flatMap]
    refine ⟨fun i hii => (hs i (Finset.mem_toList.mp hii)).2.1,
      S.nodup_toList.pairwise_of_forall_ne ?_⟩
    intro i hii j hjj hij
    have h₁ := Finset.mem_toList.mp hii
    have h₂ := Finset.mem_toList.mp hjj
    apply List.disjoint_left.mpr
    intro g hgi hgj
    obtain ⟨k,hk,hrk⟩ := (hs i h₁).2.2.2.2 g hgi
    obtain ⟨l,hl,hrl⟩ := (hs j h₂).2.2.2.2 g hgj
    obtain rfl := (r.visited hk).2 l hl
    exact hij (r.separate (hi i h₁).1 (hi j h₂).1 hrk hrl)
  · intro t ht
    obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ht
    exact (hi i (Finset.mem_toList.mp hii)).1
  · intro t ht
    obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ht
    have he := hs i (Finset.mem_toList.mp hii)
    exact ⟨e i, he.2.2.2.1, he.1⟩
  · intro j hj
    rw [←image] at hj
    obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(i,gs i), List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hii,rfl⟩,(hs i hii).1⟩

end

private theorem root_data_bounds {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (h : Explicit t) (hm : 0 < s.projection.I.m) (i : Agent s) (g : Good s) :
    1 ≤ rootFactor D i g ∧ rootFactor D i g ≤ 1 + 2*U D [i] g ∧
      rootFactor D i g ≤ 3 ∧ 0 ≤ W D [i] g := by
  have hi : ([i] : FlowHistory s).length ≤ s.projection.h := s.projection.depth.1
  obtain ⟨h₀,h₁,hw,_,_⟩ := (subtreeCharges D h).1 [i] g (by simp) hi
  have a : 1 ≤ rootFactor D i g := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have b : rootFactor D i g ≤ 1 + 2*U D [i] g := power_add_le hm h₀ h₁
  exact ⟨a, b, b.trans (by linarith), hw⟩

private theorem root_objective_small {s : SMExchangeInput} {t : SMFlow s}
    (D : PathData t) (h : Explicit t) (hm : 0 < s.projection.I.m) :
    rootObjective D (fun i => (t.flow [i]).mass) < 1/8 := by
  let x (i : Agent s) := (t.flow [i]).mass
  let A (i : Agent s) (g : Good s) := rootFactor D i g
  let F (i : Agent s) (g : Good s) := 1 + x i * (A i g - 1)
  have hi (i : Agent s) : ([i] : FlowHistory s).length ≤ s.projection.h := s.projection.depth.1
  have x0 (i : Agent s) : 0 ≤ x i := (h.localFlow _ (hi i)).1
  have bounds (i : Agent s) (g : Good s) :
      1 ≤ A i g ∧ A i g ≤ 1 + 2 * U D [i] g ∧ A i g ≤ 3 ∧ 0 ≤ W D [i] g :=
    root_data_bounds D h hm i g
  obtain ⟨local_bounds, uh, wh⟩ := subtreeCharges D h
  have diff0 (i : Agent s) (g : Good s) : 0 ≤ x i * (A i g - 1) :=
    mul_nonneg (x0 i) (sub_nonneg.mpr (bounds i g).1)
  have F0 (i : Agent s) (g : Good s) : 0 ≤ F i g :=
    add_nonneg zero_le_one (diff0 i g)
  have mass_le (S : Finset (Agent s)) (g : Good s) :
      (∑ i ∈ S, x i * (A i g-1)) ≤ 2 := by
    calc
      _ ≤ ∑ i ∈ S, 2 * (x i * U D [i] g) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hmul := mul_le_mul_of_nonneg_left
          (show A i g - 1 ≤ 2 * U D [i] g by linarith [(bounds i g).2.1]) (x0 i)
        linarith only [hmul]
      _ ≤ ∑ i : Agent s, 2 * (x i * U D [i] g) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro i _ _
        exact mul_nonneg (by norm_num) (mul_nonneg (x0 i) (local_bounds _ _ (by simp) (hi i)).1)
      _ ≤ 2 := by rw [← Finset.mul_sum]; linarith only [uh g]
  have prod_bound (S : Finset (Agent s)) (g : Good s) : (∏ i ∈ S, F i g) ≤ 9 := by
    let z (i : Agent s) : ℝ := (x i * (A i g-1) : ℚ)
    have hs : (∑ i ∈ S, z i) ≤ 2 := by
      dsimp only [z]
      exact_mod_cast mass_le S g
    have e2 : Real.exp 2 ≤ 9 := by
      rw [show (2:ℝ) = 1+1 from by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    have hr : (∏ i ∈ S, (1 + z i)) ≤ (9 : ℝ) := by
      calc
        _ ≤ ∏ i ∈ S, Real.exp (z i) := Finset.prod_le_prod₀
          (fun i _ => add_nonneg zero_le_one (by dsimp only [z]; exact_mod_cast diff0 i g))
          (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (z i))
        _ = Real.exp (∑ i ∈ S, z i) := (Real.exp_sum _ _).symm
        _ ≤ _ := (Real.exp_le_exp.mpr hs).trans e2
    exact_mod_cast (show (∏ i ∈ S, ((F i g : ℚ) : ℝ)) ≤ 9 by simpa [F, z] using hr)
  have load_bound :
      (∑ g, (if s.projection.M g = none then (0:ℚ) else 1) * ∏ i : Agent s, F i g)
        ≤ 9 * (s.projection.I.n : ℚ) := by
    have eq : (∑ g, (if s.projection.M g = none then (0:ℚ) else 1) * ∏ i : Agent s, F i g) =
        ∑ g ∈ monitored s.projection, ∏ i : Agent s, F i g := by
      simp only [monitored, Finset.sum_filter, ite_mul, zero_mul, one_mul]
      exact Finset.sum_congr rfl fun g _ => by split <;> simp_all
    rw [eq]
    refine (Finset.sum_le_sum (fun g _ => prod_bound Finset.univ g)).trans ?_
    have hc : ((monitored s.projection).card : ℚ) ≤ (s.projection.I.n : ℚ) :=
      by exact_mod_cast monitored_card s.projection
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith only [hc]
  have charge_bound :
      (∑ g, ∑ i : Agent s, x i * A i g * W D [i] g * ∏ j ∈ Finset.univ.erase i, F j g)
        ≤ 27 * (s.projection.I.n : ℚ) := by
    calc
      _ ≤ ∑ g, ∑ i : Agent s, 27 * (x i * W D [i] g) := by
        refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => ?_
        have hA := bounds i g
        have hle : A i g * (∏ j ∈ Finset.univ.erase i, F j g) ≤ 27 :=
          (mul_le_mul hA.2.2.1 (prod_bound _ g)
            (Finset.prod_nonneg fun j _ => F0 j g) (by norm_num : (0:ℚ) ≤ 3)).trans_eq (by norm_num)
        have hprod := mul_le_mul_of_nonneg_left hle (mul_nonneg (x0 i) hA.2.2.2)
        linarith only [hprod]
      _ = 27 * (∑ i : Agent s, x i * ∑ g, W D [i] g) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left wh (by norm_num)
  let n := s.projection.I.n
  have npos : 0 < n := s.projection.I.hn
  have num :
      (∑ g, (if s.projection.M g = none then (0:ℚ) else 1) * ∏ i : Agent s, F i g) +
          2/sigma * (∑ g, ∑ i : Agent s, x i * A i g * W D [i] g *
            ∏ j ∈ Finset.univ.erase i, F j g) ≤ 27657 * (n : ℚ) := by
    rw [show (2:ℚ)/sigma=1024 from by norm_num [sigma]]
    dsimp only [n]
    linarith only [load_bound, charge_bound]
  have nlog : n ≤ 2^roundsLog n :=
    (show n ≤ 2*n by omega).trans (roundsLog_bounds npos).2.2.2.2
  have time : roundsLog n + 19 ≤ s.kappa := by
    unfold SMExchangeInput.kappa congestionSC
    change roundsLog n + 19 ≤ 256 * (2 * roundsLog n + s.projection.h + 10)
    omega
  have hpow : (2 : ℚ)^(roundsLog n + 19) ≤ (2 : ℚ)^s.kappa := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) time
  have large : (8 : ℚ) * (27657 * (n : ℚ)) < (2 : ℚ)^s.kappa := by
    have hnlog : (n : ℚ) ≤ (2 : ℚ)^roundsLog n := by exact_mod_cast nlog
    have hn : 0 < (n : ℚ) := by exact_mod_cast npos
    rw [pow_add] at hpow
    norm_num at hpow
    linarith only [hpow, hnlog, hn]
  change (∑ g, ((if s.projection.M g = none then (0:ℚ) else 1) * (∏ i : Agent s, F i g) +
    2 / sigma * (∑ i : Agent s, x i * A i g * W D [i] g * ∏ j ∈ Finset.univ.erase i, F j g))) /
      (2 : ℚ)^s.kappa < 1 / 8
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (div_lt_iff₀ (by positivity)).mpr (num.trans_lt ?_)
  linarith only [large]

private def rootMoment {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (g : Good s) (i : Agent s) : DualNumber ℚ :=
  (rootFactor D i g, 32 * rootFactor D i g * W D [i] g)

private def terminalMark {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (L : ℤ) :
    (RootEdge s.projection → ℤ) → ℝ :=
  rootFlowMark (rootNetwork s.projection) L s.projection.I.n s.projection.h
    (monitored s.projection) Finset.univ (fun _ => 0)
    (fun g e => Estimate.toReal (rootMoment D g (rootLabel s.projection e)))
    (fun g e => Estimate.toReal (rootMoment D g (rootLabel s.projection e)))

private theorem terminal_mark_concave {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (h : Explicit t) (hm : 0 < s.projection.I.m) (L : ℤ) :
    (rootNetwork s.projection).exchangeConcave L (rootDemand s.projection) (terminalMark D L) := by
  have hmoment (g : Good s) (e : RootEdge s.projection) :
      1 ≤ (Estimate.toReal (rootMoment D g (rootLabel s.projection e))).fst ∧
      0 ≤ (Estimate.toReal (rootMoment D g (rootLabel s.projection e))).snd := by
    have hb := root_data_bounds D h hm (rootLabel s.projection e) g
    constructor
    · change (1 : ℝ) ≤ (rootFactor D (rootLabel s.projection e) g : ℝ)
      exact_mod_cast hb.1
    · change (0 : ℝ) ≤ ((32 * rootFactor D (rootLabel s.projection e) g *
          W D [rootLabel s.projection e] g : ℚ) : ℝ)
      exact_mod_cast (show (0 : ℚ) ≤ 32 * rootFactor D (rootLabel s.projection e) g *
          W D [rootLabel s.projection e] g from
        mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hb.1)) hb.2.2.2)
  exact rootFlowMark_concave _ _ _ _ _ _ _ _ _ _
    (fun g _ e _ => hmoment g e) (fun g _ e _ => hmoment g e)

private theorem root_moment_product {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (L : ℤ) (y : RootEdge s.projection → ℤ) (g : Good s) :
    (∏ e ∈ terminalEdges (rootNetwork s.projection),
      keepMoment ((y e : ℝ) / L) (Estimate.toReal (rootMoment D g (rootLabel s.projection e)))) =
    Estimate.toReal (∏ i : Agent s,
      keepMoment ((y (rootExit s.projection i) : ℚ) / L) (rootMoment D g i)) := by
  obtain ⟨hmem,hinj,hsurj⟩ := rootExit_bij (s := s.projection)
  rw [map_prod]
  symm
  refine Finset.prod_bij (fun i _ => rootExit s.projection i) (fun i _ => hmem i)
    (fun _ _ _ _ e => hinj e) ?_ ?_
  · intro e he
    obtain ⟨i, rfl⟩ := hsurj e he
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intro i _
    rw [Estimate.toReal_keep]
    simp [rootExit, rootLabel]

private theorem terminal_mark_eq {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (L : ℤ) (y : RootEdge s.projection → ℤ) :
    (2 : ℝ)^(s.kappa/16) * terminalMark D L y =
      (2 : ℝ)^s.kappa * (rootObjective D (fun i => (y (rootExit s.projection i) : ℚ) / L) : ℝ) := by
  let x (i : Agent s) : ℚ := (y (rootExit s.projection i) : ℚ) / L
  let F (i : Agent s) (g : Good s) := 1 + x i * (rootFactor D i g - 1)
  let P (g : Good s) := ∏ i : Agent s, keepMoment (x i) (rootMoment D g i)
  have pfst (g : Good s) : (P g).fst = ∏ i : Agent s, F i g :=
    Estimate.fst_prod _ _
  have psnd (g : Good s) : (P g).snd =
      32 * ∑ i : Agent s, x i * rootFactor D i g * W D [i] g *
        ∏ j ∈ Finset.univ.erase i, F j g := by
    have erase (i : Agent s) :
        (∏ j : Agent s, if i = j then 1 else F j g) = ∏ j ∈ Finset.univ.erase i, F j g := by
      have filters : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by
        ext j
        simp
      rw [filters, Finset.prod_filter]
      exact Finset.prod_congr rfl fun j _ => by by_cases h : i=j <;> simp [h, eq_comm]
    unfold P
    rw [Estimate.snd_prod, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (x i * (32 * rootFactor D i g * W D [i] g)) *
        (∏ j : Agent s, if i=j then 1 else F j g) = _
    rw [erase]
    ring
  have load :
      (∑ g ∈ monitored s.projection, (P g).fst) =
        ∑ g, (if s.projection.M g = none then (0:ℚ) else 1) * ∏ i : Agent s, F i g := by
    simp only [monitored, Finset.sum_filter, pfst, ite_mul, zero_mul, one_mul]
    exact Finset.sum_congr rfl fun g _ => by split <;> simp_all
  have scale_mark : (0 : ℝ) < 2^(s.kappa/16) := by positivity
  unfold terminalMark rootFlowMark initialMark treeMark
  simp only [zero_mul, Finset.sum_const_zero, zero_add, root_moment_product,
    ← Estimate.toReal_fst, ← Estimate.toReal_snd]
  change (2 : ℝ)^(s.kappa/16) *
      (((∑ g ∈ monitored s.projection, ((P g).fst : ℝ)) +
        32 * ∑ g, ((P g).snd : ℝ)) / 2^(s.kappa/16)) =
    (2 : ℝ)^s.kappa * (rootObjective D x : ℝ)
  rw [mul_div_cancel₀ _ scale_mark.ne']
  have eq :
      (∑ g ∈ monitored s.projection, (P g).fst) + 32 * ∑ g, (P g).snd =
        (2 : ℚ)^s.kappa * rootObjective D x := by
    simp only [rootObjective]
    change (∑ g ∈ monitored s.projection, (P g).fst) + 32 * (∑ g, (P g).snd) =
        (2 : ℚ)^s.kappa * ((∑ g, ((if s.projection.M g = none then (0:ℚ) else 1) *
          (∏ i : Agent s, F i g) + 2/sigma * (∑ i : Agent s, x i * rootFactor D i g *
            W D [i] g * ∏ j ∈ Finset.univ.erase i, F j g))) / (2 : ℚ)^s.kappa)
    rw [mul_div_cancel₀ _ (by positivity), load, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [psnd, ← Finset.mul_sum]
    norm_num [sigma]
    ring
  exact_mod_cast eq

private theorem root_state_valid {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) : r.state.valid D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨by simp, s.projection.depth.1, r.live i hi⟩
  · intro u v hu hv hsame
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    simpa using hsame
  · intro u
    change (if u ∈ r.state.active then s.projection.I.m else 0) ≤ s.projection.I.m ∧
      (u ∉ r.state.active → (if u ∈ r.state.active then s.projection.I.m else 0) = 0)
    by_cases hu : u ∈ r.state.active
    · rw [ite_eq_left hu]
      exact ⟨le_rfl, fun hn => (hn hu).elim⟩
    · rw [ite_eq_right hu]
      exact ⟨Nat.zero_le _, fun _ => rfl⟩
  · simp [RootChoice.state]

private theorem root_state_objective {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) (hm : 0 < s.projection.I.m) :
    phi D r.state = rootObjective D (fun i => if i ∈ r.endpoints then 1 else 0) := by
  let E := r.endpoints
  let x (i : Agent s) : ℚ := if i ∈ E then 1 else 0
  let A (g : Good s) (i : Agent s) := rootFactor D i g
  let F (g : Good s) (i : Agent s) := 1 + x i * (A g i - 1)
  have mne : (s.projection.I.m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have listed : Function.Injective (fun i : Agent s => ([i] : FlowHistory s)) := by
    intro i j eq
    simpa using eq
  have reprod (f : FlowHistory s → ℚ) : (∏ u ∈ r.state.active, f u) = ∏ i ∈ E, f [i] :=
    Finset.prod_image (fun _ _ _ _ eq => listed eq)
  have resum (f : FlowHistory s → ℚ) : (∑ u ∈ r.state.active, f u) = ∑ i ∈ E, f [i] :=
    Finset.sum_image (fun _ _ _ _ eq => listed eq)
  have rem (i : Agent s) (hi : i ∈ E) : r.state.remaining [i] = s.projection.I.m := by
    have ha : [i] ∈ r.state.active := Finset.mem_image.mpr ⟨i,hi,rfl⟩
    exact ite_eq_left ha
  have FP (g : Good s) (i : Agent s) : F g i = if i ∈ E then A g i else 1 := by
    by_cases hi : i ∈ E <;> simp [F, x, hi]
  have prod_filter_eq (S : Finset (Agent s)) (g : Good s) :
      (∏ i ∈ S, F g i) = ∏ i ∈ S.filter (· ∈ E), A g i := by
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => FP g i
  have p_all (g : Good s) : (∏ i : Agent s, F g i) = ∏ i ∈ E, A g i := by
    simpa using prod_filter_eq Finset.univ g
  have p_erase (g : Good s) (i : Agent s) :
      (∏ j ∈ Finset.univ.erase i, F g j) = ∏ j ∈ E.erase i, A g j := by
    rw [prod_filter_eq]
    congr 1
    ext j
    simp [and_comm]
  have ps (g : Good s) :
      (∑ i : Agent s, x i * A g i * W D [i] g * ∏ j ∈ Finset.univ.erase i, F g j) =
      (∏ i ∈ E, A g i) * ∑ i ∈ E, W D [i] g := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ E, x i * A g i * W D [i] g * ∏ j ∈ Finset.univ.erase i, F g j := by
        symm
        exact Finset.sum_subset (Finset.subset_univ E) (fun i _ hi => by simp [x,hi])
      _ = _ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [p_erase]
        simp only [x, hi, ite_true, one_mul]
        rw [mul_right_comm, Finset.mul_prod_erase E (A g) hi]
  apply congrArg (fun q : ℚ => q / (2 : ℚ)^s.kappa)
  apply Finset.sum_congr rfl
  intro g _
  have prod_active : (∏ u ∈ r.state.active,
      (1 + U D u g / (s.projection.I.m : ℚ)) ^ r.state.remaining u) =
        ∏ i ∈ E, A g i := by
    rw [reprod]
    exact Finset.prod_congr rfl fun i hi => by rw [rem i hi]; rfl
  have sum_active : (∑ u ∈ r.state.active,
      (r.state.remaining u : ℚ) / (s.projection.I.m : ℚ) * W D u g) =
        ∑ i ∈ E, W D [i] g := by
    rw [resum]
    exact Finset.sum_congr rfl fun i hi => by rw [rem i hi, div_self mne, one_mul]
  have zero_load : r.state.load g = 0 := by simp [ProcessState.load, RootChoice.state, trailLoad]
  have zero_risk : r.state.risk g = 0 := by simp [ProcessState.risk, RootChoice.state]
  simp only [phiGood, zero_load, zero_risk, pow_zero, one_mul, zero_add, prod_active, sum_active]
  change (∏ i ∈ E, A g i) *
      ((if s.projection.M g = none then 0 else 1) + 2/sigma * ∑ i ∈ E, W D [i] g) =
    (if s.projection.M g = none then 0 else 1) * (∏ i : Agent s, F g i) +
      2/sigma * (∑ i : Agent s, x i * A g i * W D [i] g * ∏ j ∈ Finset.univ.erase i, F g j)
  rw [p_all, ps]
  ring

-- Round the root terminal arcs and read the paths from the integral support.
theorem chooseRoots {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (hm : 0 < s.projection.I.m) :
    ∃ r : RootChoice D, r.state.valid D ∧ phi D r.state < 1 / 8 := by
  let p := s.projection
  let q := rootRat (t.flow [])
  let L := arcDen q
  let y₀ := arcNum q
  have hinitial : (rootNetwork p).feasible L (rootDemand p) y₀ :=
    (rootNetwork p).clear_denominators _ _ (root_entry_bound he) (root_balance_explicit he)
  obtain ⟨y, _, _, _, hy, hbinary, hkeep, hobj⟩ :=
    integral_rounding hinitial (terminal_mark_concave D he hm L)
  let x (e : RootEdge p) : ℚ := (y e : ℚ) / L
  have Lpos : (0 : ℚ) < L := by exact_mod_cast hy.1
  have r : RoundedRoot t.flow x := by
    refine ⟨?_, (rootNetwork p).netRat_of_scaled hy, ?_⟩
    · intro e
      unfold x
      rcases hbinary e with e0|e1
      · exact Or.inl (by rw [e0, Int.cast_zero, zero_div])
      · exact Or.inr (by rw [e1, div_self Lpos.ne'])
    · intro e heq
      have zero : y₀ e = 0 := by
        have hc := arcNum_eq q e
        change (y₀ e : ℚ) = (L : ℚ) * q e at hc
        rw [show q e = 0 from heq, mul_zero] at hc
        exact_mod_cast hc
      have fixed := hkeep e (by simp [UnitNetwork.fractional, zero])
      change (y e : ℚ) / L = 0
      rw [fixed, zero, Int.cast_zero, zero_div]
  have support : RootSupport p x := by
    refine ⟨fun i hi => r.keep _ (root_start_zero he i hi), ?_, ?_⟩
    · intro g hg
      exact r.keep _ (root_free_zero he g hg)
    · intro i g hg
      exact r.keep _ (root_small_zero he i g hg)
  obtain ⟨paths, legal, finishes, reached⟩ := supported_extract r support
  let E := ending x
  have live (i : Agent s) (hi : i ∈ E) : 0 < (t.flow [i]).mass := by
    have hx : x (rootExit p i) = 1 := (Finset.mem_filter.mp hi).2
    rw [he.child [] s.projection.depth.1 i]
    obtain ⟨_, _, _, _, stop, _⟩ := he.localFlow [] (Nat.zero_le _)
    refine lt_of_le_of_ne (stop i) fun zero => (zero_ne_one : (0 : ℚ) ≠ 1) ?_
    exact (r.keep (rootExit p i) zero.symm).symm.trans hx
  let chosen : RootChoice D := ⟨paths,E,legal,finishes,reached,live⟩
  refine ⟨chosen, root_state_valid chosen, ?_⟩
  have hy₀ : (fun i : Agent s => (y₀ (rootExit p i) : ℚ) / L) =
      fun i => (t.flow [i]).mass := by
    funext i
    have eq := arcNum_eq q (rootExit p i)
    change (y₀ (rootExit p i) : ℚ) = (L : ℚ) * ((t.flow []).stop i) at eq
    rw [eq, mul_comm, mul_div_cancel_right₀ _ Lpos.ne', he.child [] s.projection.depth.1 i]
  have hcmp : rootObjective D (fun i => x (rootExit p i)) ≤
      rootObjective D (fun i => (t.flow [i]).mass) := by
    have hp := mul_le_mul_of_nonneg_left hobj (show 0 ≤ (2 : ℝ)^(s.kappa/16) by positivity)
    rw [terminal_mark_eq D L y, terminal_mark_eq D L y₀, hy₀] at hp
    have hreal := le_of_mul_le_mul_left hp (show 0 < (2 : ℝ)^s.kappa by positivity)
    change rootObjective D (fun i => (y (rootExit s.projection i) : ℚ)/L) ≤ _
    exact_mod_cast hreal
  have x01 : (fun i => if i ∈ chosen.endpoints then (1:ℚ) else 0) =
      fun i => x (rootExit p i) := by
    funext i
    change (if i ∈ E then (1:ℚ) else 0) = x (rootExit p i)
    rcases r.binary (rootExit p i) with eq|eq <;> simp [E, ending, eq]
  rw [root_state_objective chosen hm, x01]
  exact hcmp.trans_lt (root_objective_small D he hm)

section
variable {p : ExchangeInput} {T : ExchangeTree.History p → Flow p} {x : RootEdge p → ℚ}
  {i j e : ExchangeTree.Agent p} {g : ExchangeTree.Good p} {gs : List (ExchangeTree.Good p)}


private theorem supported_le_one (r : RoundedRoot T x) (support : RootSupport p x) (i : ExchangeTree.Agent p) :
    (∑ g, rootVisitWeight x i g) + x (rootExit p i) ≤ 1 := by
  have hb (a : RootEdge p) : x a ≤ 1 := by
    rcases r.binary a with he|he <;> simp [he]
  rw [r.agent_eq]
  by_cases hm : ∃ g, p.M g = some i
  · obtain ⟨g,hg⟩ := hm
    have hn : i ∉ p.R := fun hi => p.unmatched _ hi g hg
    rw [support.start_zero i hn,zero_add,ownerIn,
      Finset.sum_eq_single_of_mem g (Finset.mem_univ g),ite_eq_left hg]
    · exact hb _
    · exact fun k _ hk => ite_eq_right (fun hm => hk (p.single _ k g hm hg))
  · push Not at hm
    simp only [ownerIn,ite_eq_right (hm _),Finset.sum_const_zero,add_zero]
    exact hb _

private theorem supported_forced (r : RoundedRoot T x) (support : RootSupport p x) (hv : rootVisitWeight x i g = 1) :
    x (rootExit p i) ≠ 1 ∧ ∀ k, rootVisitWeight x i k = 1 → k = g := by
  have hb := supported_le_one r support i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g),hv] at hb
  have hn (k : ExchangeTree.Good p) (_ : k ∈ Finset.univ.erase g) : 0 ≤ rootVisitWeight x i k := r.nonneg _
  have he := r.nonneg (rootExit p i)
  constructor
  · linarith [Finset.sum_nonneg hn]
  · intro k hk
    by_contra hne
    have hl := Finset.single_le_sum hn (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ k⟩)
    linarith

private theorem supported_follows_unique (r : RoundedRoot T x) (support : RootSupport p x) {us : List (ExchangeTree.Good p)}
    (a : follows x i gs e) (b : follows x i us j) : gs = us := by
  induction gs generalizing i us with
  | nil =>
    cases us with
    | nil => rfl
    | cons g us => exact ((supported_forced r support b.1).1 a.2).elim
  | cons g gs ih =>
    cases us with
    | nil => exact ((supported_forced r support a.1).1 b.2).elim
    | cons k us =>
      have he : k = g := (supported_forced r support a.1).2 _ b.1
      subst k
      obtain ⟨l,hl,ha⟩ := a.2
      obtain ⟨m,hm,hb⟩ := b.2
      have heq : m = l := Option.some.inj (hm.symm.trans hl)
      subst m
      exact congrArg (List.cons g) (ih ha hb)

private theorem supported_follows_nodup (r : RoundedRoot T x) (support : RootSupport p x)
    (a : follows x i gs e) : gs.Nodup := by
  induction gs generalizing i with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨j,hm,ha⟩ := a.2
    refine List.nodup_cons.mpr ⟨?_,ih ha⟩
    intro hg
    obtain ⟨us,hl,ht⟩ := ha.suffix hg hm
    have he : gs = us := supported_follows_unique r support ha ht
    simp [he] at hl

private theorem supported_follows_valid (_r : RoundedRoot T x) (support : RootSupport p x)
    (a : follows x i gs e) : bigTrail p i gs (some e) := by
  induction gs generalizing i with
  | nil => exact congrArg some a.1
  | cons g gs ih =>
    obtain ⟨j,hm,ha⟩ := a.2
    rw [bigTrail,hm]
    refine ⟨?_,ih ha⟩
    by_contra! hn
    exact zero_ne_one ((support.small_zero i g hn).symm.trans a.1)

private theorem supported_ordered (r : RoundedRoot T x) (support : RootSupport p x) (hi : i ∈ starting x) :
    ∃ gs e, follows x i gs e ∧ e ∈ ending x := by
  obtain ⟨hR,hon⟩ := supported_start r support (Finset.mem_filter.mp hi).2
  have hn (k : ExchangeTree.Agent p) (_ : k ∈ Finset.univ) : ¬rootStep x k i := by
    rintro ⟨g,_,hm⟩
    exact p.unmatched _ hR g hm
  obtain ⟨_,e,_,_,hr,he,_⟩ := supported_trace r support _ i (Finset.mem_univ _) hon hn
    (fun _ _ _ _ => Finset.mem_univ _)
  have ht (i : ExchangeTree.Agent p) (hr : ReflTransGen (rootStep x) i e) : ∃ gs, follows x i gs e := by
    induction hr using ReflTransGen.head_induction_on with
    | refl => exact ⟨[],rfl,he⟩
    | @head i j hij _ ih =>
      obtain ⟨g,hg,hm⟩ := hij
      obtain ⟨gs,hgs⟩ := ih
      exact ⟨g::gs,hg,j,hm,hgs⟩
  obtain ⟨gs,hgs⟩ := ht i hr
  exact ⟨gs,e,hgs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩

private theorem supported_read_ordered (r : RoundedRoot T x) (support : RootSupport p x)
    {i : ExchangeTree.Agent p} (hi : i ∈ starting x) :
    ∃ j, follows x i (orderedPath x i) j ∧ j ∈ ending x := by
  have he := supported_ordered r support hi
  rw [orderedPath,dite_eq_left he]
  exact he.choose_spec

private theorem supported_tracePaths_valid (r : RoundedRoot T x) (support : RootSupport p x) :
    initialSC p (tracePaths x) ∧
    (∀ t ∈ tracePaths x, ∃ i ∈ ending x, bigTrail p t.1 t.2 (some i)) ∧
    (∀ i ∈ ending x, ∃ t ∈ tracePaths x, bigTrail p t.1 t.2 (some i)) := by
  have hh (i : ExchangeTree.Agent p) : ∃ j, i ∈ starting x →
      follows x i (orderedPath x i) j ∧ j ∈ ending x := by
    by_cases hi : i ∈ starting x
    · obtain ⟨j,hj⟩ := supported_read_ordered r support hi
      exact ⟨j,fun _ => hj⟩
    · exact ⟨i,fun hk => (hi hk).elim⟩
  choose j hj using hh
  have hR (i : ExchangeTree.Agent p) (hi : i ∈ starting x) :=
    (supported_start r support (Finset.mem_filter.mp hi).2).1
  have himage : (starting x).image j = ending x := by
    have hinj : Set.InjOn j (starting x) := by
      intro i hi k hk he
      have hr := (hj i hi).1.reach.1
      rw [he] at hr
      exact r.separate (hR i hi) (hR k hk) hr (hj k hk).1.reach.1
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i hi => (hj i hi).2) ?_
    rw [Finset.card_image_of_injOn hinj,(supported_count r support).2,(supported_count r support).1]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · have he : (startList x).toFinset = starting x := by ext; simp [startList_set]
    rw [tracePaths,List.length_map,← List.toFinset_card_of_nodup (startList_nodup x),he]
    exact (supported_count r support).1
  · simpa [tracePaths, Function.comp_def] using startList_nodup x
  · rw [tracePaths,List.flatMap_map,List.nodup_flatMap]
    refine ⟨fun i hi => supported_follows_nodup r support (hj i ((startList_set x i).mp hi)).1,
      (startList_nodup x).pairwise_of_forall_ne ?_⟩
    intro i hi k hk hne
    have hi' := (startList_set x i).mp hi
    have hk' := (startList_set x k).mp hk
    apply List.disjoint_left.mpr
    intro g hg hg'
    obtain ⟨u,hu,hru⟩ := (hj i hi').1.reach.2 g hg
    obtain ⟨v,hv,hrv⟩ := (hj k hk').1.reach.2 g hg'
    obtain rfl := (r.visited hu).2 v hv
    exact hne (r.separate (hR i hi') (hR k hk') hru hrv)
  · intro t ht
    obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ht
    exact hR i ((startList_set x i).mp hii)
  · intro t ht
    obtain ⟨i,hii,rfl⟩ := List.mem_map.mp ht
    have he := hj i ((startList_set x i).mp hii)
    exact ⟨j i,he.2,supported_follows_valid r support he.1⟩
  · intro l hl
    rw [←himage] at hl
    obtain ⟨i,hii,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨(i,orderedPath x i), List.mem_map.mpr ⟨i,(startList_set x i).mpr hii,rfl⟩,
      supported_follows_valid r support (hj i hii).1⟩

private theorem supported_follows_length (r : RoundedRoot T x) (support : RootSupport p x) (a : follows x i gs j) :
    gs.length ≤ p.I.m := by
  rw [←List.toFinset_card_of_nodup (supported_follows_nodup r support a)]
  simpa [ExchangeTree.Good] using Finset.card_le_univ gs.toFinset

end

section
open ExchangeTree ExchangeTree.Writer RoundCode Complexity

variable {s : ExchangeInput}

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {r : ∀ a, RootEdge (d a)}

variable {f : ∀ a, RootEdge (d a) → ℚ} {i j : ∀ a, ExchangeTree.Agent (d a)}
    {g : ∀ a, ExchangeTree.Good (d a)} {gs : ∀ a, List (ExchangeTree.Good (d a))} {k : α → ℕ}

private structure SupportedIntegral (e : α → Word) (d : α → ExchangeInput) (f : ∀ a, RootEdge (d a) → ℚ) :
    Prop where
  src : Writer.Source e d
  code : ExchangeTree.Writer.W e fun a => edgeWord (f a)
  ok : ∀ a, ∃ t, RoundedRoot t (f a) ∧ RootSupport (d a) (f a)

private theorem SupportedIntegral.pull (h : SupportedIntegral e d f) (l : β → α) (hl : ExchangeTree.Writer.W t fun b => e (l b)) :
    SupportedIntegral t (fun b => d (l b)) (fun b => f (l b)) := by
  exact ⟨ExchangeTree.Writer.W.pull h.src l hl, h.code.pull l hl, fun b => h.ok _⟩

private theorem SupportedIntegral.value (h : SupportedIntegral e d f) (hr : N e fun a => arcRank _ (r a)) :
    Q e fun a => f a (r a) := by
  exact (h.code.field hr).congr fun z => edgeWord_get (f z) (r z)

private theorem SupportedIntegral.stop (h : SupportedIntegral e d f) (hi : N e fun a => (i a).val) :
    P e fun a => f a (rootExit _ (i a)) = 1 := by
  have n := h.src.agents
  have m := h.src.goods
  exact ForestWords.qeq (h.value (r := fun z => rootExit _ (i z))
    (n.add ((n.mul m).add (m.add hi)))) 1

private theorem SupportedIntegral.head (h : SupportedIntegral e d f) (hi : N e fun a => (i a).val)
    (hg : ∀ a, rootVisitWeight (f a) (i a) (g a) = 1) :
    N e fun a => (g a).val := by
  let n := fun a => (d a).I.m
  have hq := ask_outer e n
  have h₁ := h.pull Sigma.fst hq
  have hr := h₁.src.agents.add ((ask_inner e n).add (h₁.src.goods.mul (hi.pull Sigma.fst hq)))
  have hp := ForestWords.qeq (h₁.value (r := fun z : Index n => .inr (.inl (i z.1,z.2))) hr) 1
  refine N.first h.src.goods (fun a b => rootVisitWeight (f a) (i a) b = 1) hp g hg ?_
  intro z b hb
  obtain ⟨_,r,ht⟩ := h.ok z
  exact le_of_eq (congrArg Fin.val ((supported_forced r ht (hg z)).2 b hb).symm)

private theorem SupportedIntegral.nil (h : SupportedIntegral e d f) (a : ∀ z, follows (f z) (i z) (gs z) (j z)) :
    ∀ z, f z (rootExit _ (i z)) = 1 ↔ gs z = [] := by
  intro z
  obtain ⟨_,r,ht⟩ := h.ok z
  have ha := a z
  cases hb : gs z with
  | nil =>
    rw [hb] at ha
    exact iff_of_true ha.2 rfl
  | cons y ys =>
    rw [hb] at ha
    exact iff_of_false (supported_forced r ht ha.1).1 (List.cons_ne_nil _ _)

set_option maxHeartbeats 900000 in
private theorem SupportedIntegral.step (h : SupportedIntegral e d f) (a : ∀ z, follows (f z) (i z) (gs z) (j z))
    (hw : ExchangeTree.Writer.W e fun z => trailCode (d z) (i z) (gs z) (k z)) :
    ExchangeTree.Writer.W e fun z => trailCode (d z) (i z) (gs z) (k z + 1) := by
  let u := fun z => trailOwner (d z) (i z) (gs z) (k z)
  let v := fun z => (gs z).drop (k z)
  let w := fun z => pack (((gs z).take (k z)).map fun g => natBits g.val)
  have ha (z : α) : follows (f z) (u z) (v z) (j z) := (a z).again (k z)
  change ExchangeTree.Writer.W e (fun z => pack [natBits (u z).val,w z]) at hw
  have hu : N e fun z => (u z).val :=
    ((Estimate.get_first hw).decode h.src.agents).congr fun z => cappedNat_bits (u z).isLt.le
  have test : P e fun z => v z = [] := (h.stop (i := u) hu).congr (h.nil (gs := v) (i := u) (j := j) ha)
  refine Estimate.word_cases test ?_ ?_
  · exact (hw.pull Subtype.val (ExchangeTree.Writer.W.self (fun b : {z // v z = []} => e b.1))).congr fun b => by
      have hb : (gs b.1).drop (k b.1) = [] := b.2
      simp only [trailCode,trailBits,trailOwner_next,trail_take_next,hb,
        List.take_nil,List.append_nil,u,w]
  · let B := {z : α // v z ≠ []}
    have hb (b : B) : ∃ y ys, v b.1 = y :: ys := List.exists_cons_of_ne_nil b.2
    choose y ys hy using hb
    have hh (b : B) : follows (f b.1) (u b.1) (y b :: ys b) (j b.1) := hy b ▸ ha b.1
    have he := ExchangeTree.Writer.W.self (fun b : B => e b.1)
    have h' := h.pull Subtype.val he
    have hg := h'.head (g := y) (i := fun b => u b.1) (hu.pull Subtype.val he) (fun b => (hh b).1)
    have hg' := (h'.src.owner (g := y) hg).sub (N.const 1)
    have hw' := (Estimate.get_second hw).pull Subtype.val he
    refine (hg'.bits.pair (ForestWords.append hw' (ForestWords.framed hg.bits))).congr fun b => ?_
    obtain ⟨l,hl,_⟩ := (hh b).2
    have hd : (gs b.1).drop (k b.1) = y b :: ys b := hy b
    simp only [trailCode,trailBits,trailOwner_next,trail_take_next,hd,hl,w,Option.elim,
      Option.getD_some,Nat.add_sub_cancel,List.take_succ_cons,List.take_zero,List.map_append,
      pack,List.flatMap_append,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]


set_option maxHeartbeats 720000 in
private theorem SupportedIntegral.path (h : SupportedIntegral e d f) (hi : N e fun a => (i a).val)
    (a : ∀ z, follows (f z) (i z) (gs z) (j z)) :
    ExchangeTree.Writer.W e fun z => trailBits (d z) (i z,gs z) := by
  let m := fun z => (d z).I.m
  let v := fun z k => trailCode (d z) (i z) (gs z) k
  have hn := h.src.agents
  have hm := h.src.goods
  have hcap : N e fun z => trailLimit (d z) :=
    ((N.const 2).mul hn).add ((N.const 2).mul
      (hm.mul (((N.const 2).mul hm).add (N.const 1)))) |>.add (N.const 2)
  have hl (z : α) : (gs z).length ≤ m z := by
    obtain ⟨_,r,ht⟩ := h.ok z
    exact supported_follows_length r ht (a z)
  have hall : ExchangeTree.Writer.W e fun z => v z (m z) := by
    refine Estimate.loop v hm hcap ?_ ?_ (fun z k _ => trailLimit_bound _ _ _ (hl z))
    · exact (hi.bits.pair (ForestWords.empty e)).congr fun z => by
        simp [v,trailCode,trailBits,trailOwner_zero,pack]
    · let enc := fun z : α × ℕ => pair (e z.1) (v z.1 z.2)
      have he : ExchangeTree.Writer.W enc (fun z => e z.1) :=
        ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
      have hw : ExchangeTree.Writer.W enc (fun z => v z.1 z.2) :=
        ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
      have hp := h.pull (fun z : α × ℕ => z.1) he
      with_reducible
        exact SupportedIntegral.step (α := α × ℕ) (e := enc) (d := fun z => d z.1)
          (f := fun z => f z.1) (i := fun z => i z.1) (gs := fun z => gs z.1)
          (j := fun z => j z.1) (k := fun z => z.2) hp (fun z => a z.1) hw
  refine (hi.bits.pair (hall.field (N.const 1))).congr fun z => ?_
  unfold v trailCode trailBits
  rw [fieldAt_pack _ _ (by simp)]
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,List.take_of_length_le (hl z)]

set_option maxHeartbeats 720000 in
private theorem SupportedIntegral.item (h : SupportedIntegral e d f) (hi : N e fun a => (i a).val) :
    ExchangeTree.Writer.W e fun z => if f z (.inl (i z)) = 1 then
      frame (trailBits (d z) (i z,orderedPath (f z) (i z))) else [] := by
  have test := ForestWords.qeq (h.value (r := fun z => .inl (i z)) hi) 1
  refine Estimate.word_cases test ?_ ?_
  · let B := {z : α // f z (.inl (i z)) = 1}
    have hh (b : B) : ∃ j, follows (f b.1) (i b.1) (orderedPath (f b.1) (i b.1)) j := by
      obtain ⟨_,r,ht⟩ := h.ok b.1
      obtain ⟨j,hj,_⟩ := supported_read_ordered r ht
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.2⟩)
      exact ⟨j,hj⟩
    choose j hj using hh
    have he := ExchangeTree.Writer.W.self (fun b : B => e b.1)
    have hw := SupportedIntegral.path (α := B) (e := fun b => e b.1) (d := fun b => d b.1)
      (f := fun b => f b.1) (i := fun b => i b.1) (j := j)
      (gs := fun b => orderedPath (f b.1) (i b.1)) (h.pull Subtype.val he) (hi.pull Subtype.val he) hj
    exact (ForestWords.framed hw).congr fun b => (ite_eq_left b.2).symm
  · exact (ForestWords.empty _).congr fun b => (ite_eq_right b.2).symm


set_option maxHeartbeats 720000 in
private theorem SupportedIntegral.trails (h : SupportedIntegral e d f) :
    ExchangeTree.Writer.W e fun z => pack ((tracePaths (f z)).map (trailBits (d z))) := by
  let n := fun a => (d a).I.n
  have hw := h.pull Sigma.fst (ask_outer e n)
  have hp := hw.item (i := fun z : Index n => z.2) (ask_inner e n)
  exact (ForestWords.gather h.src.agents (fun a i => if f a (.inl i) = 1 then
    frame (trailBits (d a) (i,orderedPath (f a) i)) else []) hp).congr fun z => pack_selected (f z)

set_option maxHeartbeats 720000 in
private theorem SupportedIntegral.ends (h : SupportedIntegral e d f) :
    ExchangeTree.Writer.W e fun z => setBitsSC (ending (f z)) := by
  let n := fun a => (d a).I.n
  have hw := h.pull Sigma.fst (ask_outer e n)
  have hp := hw.stop (i := fun z : Index n => z.2) (ask_inner e n)
  refine ExchangeTree.Writer.W.table h.src.agents (fun a i => [decide (i ∈ ending (f a))]) ?_
  exact ForestWords.boolean (hp.congr fun z => by simp [ending])


end

section ChargedPivot
open ExchangeTree ExchangeTree.Writer RoundCode Complexity

variable {α β : Type} {e : α → Word} {e' : β → Word}
  {S : α → SMExchangeInput} {T : ∀ a, SMFlow (S a)}

/-- The charged pivot loop supplies each proposed terminal vector in the standard
rational vector encoding. A caller supplies the reader for the fixed U and W tables. -/
def RootScoreReader (e : α → Word) (D : ∀ a, PathData (T a)) : Prop :=
  ∀ {β : Type} {input : β → Word} (l : β → α), ExchangeTree.Writer.W input (fun b => e (l b)) →
    ∀ x : ∀ b, Agent (S (l b)) → ℚ, ExchangeTree.Writer.W input (fun b => Estimate.vector (x b)) →
      Q input (fun b => rootObjective (D (l b)) (x b))

private theorem terminal_mark_le_iff {s : SMExchangeInput} {t : SMFlow s}
    (D : PathData t) (L : ℤ) (y z : RootEdge s.projection → ℤ) :
    terminalMark D L y ≤ terminalMark D L z ↔
      rootObjective D (terminals (scaled L y)) ≤ rootObjective D (terminals (scaled L z)) := by
  have hm : 0 < (2 : ℝ)^(s.kappa/16) := by positivity
  have hk : 0 < (2 : ℝ)^s.kappa := by positivity
  calc
    _ ↔ (2 : ℝ)^(s.kappa/16) * terminalMark D L y ≤
          (2 : ℝ)^(s.kappa/16) * terminalMark D L z :=
      (mul_le_mul_iff_right₀ hm).symm
    _ ↔ _ := by
      rw [terminal_mark_eq D L y, terminal_mark_eq D L z, mul_le_mul_iff_right₀ hk]
      change ((rootObjective D (terminals (scaled L y)) : ℝ) ≤
        (rootObjective D (terminals (scaled L z)) : ℝ)) ↔ _
      exact Rat.cast_le

private theorem score_reader_pull {D : ∀ a, PathData (T a)} (hr : RootScoreReader e D)
    (l : β → α) (hl : ExchangeTree.Writer.W e' (fun b => e (l b))) :
    RootScoreReader e' (fun b => D (l b)) := by
  intro γ w k hk q hq
  exact hr (l ∘ k) (hl.pull k hk) q hq

private theorem read_charged_pick {D : ∀ a, PathData (T a)} (score : RootScoreReader e D)
    {L : α → ℤ} (w : ∀ a, PivotState (S a).projection (L a))
    (h : Data e (fun a => (S a).projection) L (fun a => (w a).x))
    (p : ∀ a, Pivot (w a)) :
    ExchangeTree.Writer.W e (fun a => edgeWord (scaled (L a) ((p a).pick (terminalMark (D a) (L a))).x)) := by
  have hl := read_minus (w := w) h p
  have hr := read_plus (w := w) h p
  have left := score id (ExchangeTree.Writer.W.self e) _ (read_terminals h.src hl.code)
  have right := score id (ExchangeTree.Writer.W.self e) _ (read_terminals h.src hr.code)
  have cmp : P e (fun a =>
      terminalMark (D a) (L a) (slide (w a).x (p a).C.direction (-(p a).left)) ≤
      terminalMark (D a) (L a) (slide (w a).x (p a).C.direction (p a).right)) :=
    (left.le right).congr fun a => (terminal_mark_le_iff (D a) (L a) _ _).symm
  exact (ForestWords.choice cmp hl.code hr.code).congr fun a => pick_word (p a) _

set_option maxHeartbeats 1000000 in
private theorem read_charged_step {D : ∀ a, PathData (T a)} (score : RootScoreReader e D)
    {L : α → ℤ} (w : ∀ a, PivotState (S a).projection (L a))
    (h : Data e (fun a => (S a).projection) L (fun a => (w a).x)) :
    ExchangeTree.Writer.W e (fun a => edgeWord (scaled (L a) ((w a).advance (terminalMark (D a) (L a))).x)) := by
  refine Estimate.word_cases (read_active (w := w) h) ?_ ?_
  · let B := {a : α // (w a).active}
    let p (b : B) : Pivot (w b.val) := Classical.choice ((w b.val).exists_pivot b.property)
    let he := ExchangeTree.Writer.W.self (fun b : B => e b.val)
    have score' : RootScoreReader (fun b : B => e b.val) (fun b : B => D b.val) :=
      score_reader_pull score Subtype.val he
    have hp := read_charged_pick (α := B) (S := fun b => S b.val) (T := fun b => T b.val)
      (D := fun b => D b.val) score' (fun b : B => w b.val) (h.pull Subtype.val he) p
    exact hp.congr fun b => by rw [PivotState.advance, dite_eq_left b.property]
  · let B := {a : α // ¬(w a).active}
    have he := ExchangeTree.Writer.W.self (fun b : B => e b.val)
    exact (h.code.pull Subtype.val he).congr fun b => by rw [PivotState.stable _ _ b.property]

private def chargedPivotBase {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t) :
    PivotState s.projection (arcDen (rootRat (t.flow []))) :=
  ⟨arcNum (rootRat (t.flow [])),
    (rootNetwork s.projection).clear_denominators _ _ (root_entry_bound h) (root_balance_explicit h)⟩

private theorem charged_root_table_init {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t) :
    scaled (arcDen (rootRat (t.flow []))) (chargedPivotBase h).x = rootRat (t.flow []) := by
  let q := rootRat (t.flow [])
  funext r
  have positive : (0 : ℚ) < arcDen q := by exact_mod_cast arcDen_pos q
  change (arcNum q r : ℚ) / arcDen q = q r
  rw [arcNum_eq, mul_comm, mul_div_cancel_right₀ _ positive.ne']

private def chargedRootTable {s : SMExchangeInput} {t : SMFlow s}
    (D : PathData t) (h : Explicit t) : RootEdge s.projection → ℚ :=
  let L := arcDen (rootRat (t.flow []))
  scaled L (((chargedPivotBase h).run (terminalMark D L) (rootSize s.projection)).x)

set_option maxHeartbeats 1000000 in
private theorem read_charged_root_table {D : ∀ a, PathData (T a)} (he : ∀ a, Explicit (T a))
    (hs : Writer.Source e (fun a => (S a).projection))
    (hinit : ExchangeTree.Writer.W e (fun a => edgeWord (rootRat ((T a).flow []))))
    (hscore : RootScoreReader e D) :
    ExchangeTree.Writer.W e (fun a => edgeWord (chargedRootTable (D a) (he a))) := by
  let q (a : α) := rootRat ((T a).flow [])
  let L (a : α) := arcDen (q a)
  let F (a : α) := terminalMark (D a) (L a)
  let w (a : α) (k : ℕ) := (chargedPivotBase (he a)).run (F a) k
  let v (a : α) (k : ℕ) := edgeWord (scaled (L a) (w a k).x)
  refine Estimate.loop v (edges hs) (limit_read hs hinit.length) ?_ ?_
    (fun a k _ => scaled_limit (q a) _ (w a k).valid.2.1)
  · exact hinit.congr fun a => congrArg edgeWord (charged_root_table_init (he a)).symm
  · let enc (z : α × ℕ) := pair (e z.1) (v z.1 z.2)
    have ha : ExchangeTree.Writer.W enc (fun z => e z.1) :=
      ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
    have hw : ExchangeTree.Writer.W enc (fun z => v z.1 z.2) :=
      ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
    have hp : Data enc (fun z => (S z.1).projection) (fun z => L z.1)
        (fun z => (w z.1 z.2).x) :=
      ⟨ExchangeTree.Writer.W.pull hs Prod.fst ha, fun z => arcDen_pos (q z.1), hw⟩
    have score' : RootScoreReader enc (fun z => D z.1) := score_reader_pull hscore Prod.fst ha
    have hstep : ExchangeTree.Writer.W enc (fun z =>
        edgeWord (scaled (L z.1) (((w z.1 z.2).advance (F z.1)).x))) := by
      exact @read_charged_step (α × ℕ) enc (fun z => S z.1) (fun z => T z.1)
        (fun z => D z.1) score' (fun z => L z.1) (fun z => w z.1 z.2) hp
    refine hstep.congr fun z => ?_
    simp only [v,w,PivotState.run,Function.iterate_succ_apply']

private theorem charged_root_table_ok {s : SMExchangeInput} {t : SMFlow s}
    (D : PathData t) (he : Explicit t) (hm : 0 < s.projection.I.m) :
    let x := chargedRootTable D he
    RoundedRoot t.flow x ∧ rootObjective D (terminals x) < 1/8 := by
  let q := rootRat (t.flow [])
  let L := arcDen q
  let F := terminalMark D L
  let w := chargedPivotBase he
  let k := rootSize s.projection
  let y := (w.run F k).x
  have hy := (w.run F k).valid
  have no_active : ¬(w.run F k).active :=
    w.finished F k (by rw [show k = rootSize s.projection from rfl, ← card_root]; exact Finset.card_le_univ _)
  have lpos : (0 : ℚ) < L := by exact_mod_cast hy.1
  refine ⟨⟨?_, (rootNetwork s.projection).netRat_of_scaled hy, ?_⟩, ?_⟩
  · intro e
    have hn : ¬UnitNetwork.fractional L y e := fun h => no_active ⟨e,h⟩
    have b := hy.2.1 e
    change 0 ≤ y e ∧ y e ≤ L at b
    unfold UnitNetwork.fractional at hn
    change (y e : ℚ) / L = 0 ∨ (y e : ℚ) / L = 1
    rcases show y e = 0 ∨ y e = L by omega with eq|eq
    · exact Or.inl (by rw [eq, Int.cast_zero, zero_div])
    · exact Or.inr (by rw [eq, div_self lpos.ne'])
  · intro e hzero
    have zero : w.x e = 0 := by
      have eq := arcNum_eq q e
      change (w.x e : ℚ) = (L : ℚ) * q e at eq
      rw [show q e = 0 from hzero, mul_zero] at eq
      exact_mod_cast eq
    have eq : y e = 0 := w.kept F k e zero
    change (y e : ℚ) / L = 0
    rw [eq, Int.cast_zero, zero_div]
  · have hscore := (terminal_mark_le_iff D L y w.x).mp
      (w.value F (terminal_mark_concave D he hm L) k)
    have eq : terminals (scaled L w.x) = fun i => (t.flow [i]).mass := by
      unfold terminals
      simp_rw [show scaled L w.x = q from charged_root_table_init he,
        he.child [] s.projection.depth.1]
      rfl
    rw [eq] at hscore
    exact hscore.trans_lt (root_objective_small D he hm)

private theorem charged_root_paths {s : SMExchangeInput} {t : SMFlow s}
    (D : PathData t) (he : Explicit t) (hm : 0 < s.projection.I.m)
    (x : RootEdge s.projection → ℚ) (hx : RoundedRoot t.flow x)
    (hscore : rootObjective D (terminals x) < 1/8) :
    ∃ r : RootChoice D, r.initial = tracePaths x ∧ r.endpoints = ending x ∧
      r.state.valid D ∧ phi D r.state < 1/8 := by
  have support : RootSupport s.projection x := by
    refine ⟨fun i hi => hx.keep _ (root_start_zero he i hi), ?_, ?_⟩
    · intro g hg
      exact hx.keep _ (root_free_zero he g hg)
    · intro i g hg
      exact hx.keep _ (root_small_zero he i g hg)
  obtain ⟨legal,finishes,reached⟩ := supported_tracePaths_valid hx support
  have live (i : Agent s) (hi : i ∈ ending x) : 0 < (t.flow [i]).mass := by
    have xone : x (rootExit s.projection i) = 1 := (Finset.mem_filter.mp hi).2
    rw [he.child [] s.projection.depth.1 i]
    obtain ⟨_, _, _, _, stop, _⟩ := he.localFlow [] (Nat.zero_le _)
    refine lt_of_le_of_ne (stop i) fun zero => (zero_ne_one : (0 : ℚ) ≠ 1) ?_
    exact (hx.keep (rootExit s.projection i) zero.symm).symm.trans xone
  let r : RootChoice D := ⟨tracePaths x, ending x, legal, finishes, reached, live⟩
  refine ⟨r,rfl,rfl,root_state_valid r,?_⟩
  have eq : (fun i => if i ∈ r.endpoints then (1:ℚ) else 0) = terminals x := by
    funext i
    change (if i ∈ ending x then (1:ℚ) else 0) = x (rootExit s.projection i)
    rcases hx.binary (rootExit s.projection i) with h|h <;> simp [ending,h]
  rw [root_state_objective r hm, eq]
  exact hscore

/-- The pure root stage rounds the root table against the revised score and
serializes the ordered initial trails and their terminal bitmap. -/
theorem read_charged_roots {D : ∀ a, PathData (T a)} (he : ∀ a, Explicit (T a))
    (hm : ∀ a, 0 < (S a).projection.I.m)
    (hs : Writer.Source e (fun a => (S a).projection))
    (hinit : ExchangeTree.Writer.W e (fun a => edgeWord (rootRat ((T a).flow []))))
    (hscore : RootScoreReader e D) :
    ∃ r : ∀ a, RootChoice (D a),
      (ExchangeTree.Writer.W e (fun a => pack [pack ((r a).initial.map (trailBits (S a).projection)),
        setBitsSC (r a).endpoints])) ∧ ∀ a, (r a).state.valid (D a) ∧ phi (D a) (r a).state < 1/8 := by
  let y a := chargedRootTable (D a) (he a)
  have good a : RoundedRoot (T a).flow (y a) ∧ rootObjective (D a) (terminals (y a)) < 1/8 :=
    charged_root_table_ok (D a) (he a) (hm a)
  have table : ExchangeTree.Writer.W e (fun a => edgeWord (y a)) :=
    read_charged_root_table he hs hinit hscore
  have hroot : SupportedIntegral e (fun a => (S a).projection) y := by
    refine ⟨hs,table,fun a => ⟨(T a).flow,(good a).1,?_⟩⟩
    have r := (good a).1
    exact ⟨fun i hi => r.keep _ (root_start_zero (he a) i hi),
      fun g hg => r.keep _ (root_free_zero (he a) g hg),
      fun i g hg => r.keep _ (root_small_zero (he a) i g hg)⟩
  have out a := charged_root_paths (D a) (he a) (hm a) (y a) (good a).1 (good a).2
  choose r hpaths hends hvalid hsmall using out
  refine ⟨r, (hroot.trails.pair hroot.ends).congr (fun a => ?_), fun a => ⟨hvalid a,hsmall a⟩⟩
  rw [hpaths a, hends a]

end ChargedPivot

/-- An objective packet uses the same encoding for the initial and pivoted
terminal vectors, with each U and W entry preserved. -/
def rootPacket {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (x : Agent s → ℚ) : Word :=
  pack [List.replicate s.projection.I.m false, List.replicate s.kappa false,
    tab (fun g : Good s => pack [[decide (s.projection.M g ≠ none)],
      tab (fun i : Agent s => pack [ratBits (x i), ratBits (U D [i] g),
        ratBits (W D [i] g)])])]

section ChargedRootPacket
open ExchangeTree ExchangeTree.Writer Complexity

variable {α : Type} {e : α → Word} {S : α → SMExchangeInput} {T : ∀ a, SMFlow (S a)}
  {D : ∀ a, PathData (T a)} {old new : ∀ a, Agent (S a) → ℚ}

private theorem patch_root_packet (hs : Writer.Source e (fun a => (S a).projection))
    (hold : ExchangeTree.Writer.W e (fun a => rootPacket (D a) (old a)))
    (hnew : ExchangeTree.Writer.W e (fun a => Estimate.vector (new a))) :
    ExchangeTree.Writer.W e (fun a => rootPacket (D a) (new a)) := by
  let m := fun a => (S a).projection.I.m
  let n := fun a => (S a).projection.I.n
  have fm := hold.field (N.const 0)
  have fk := hold.field (N.const 1)
  have data : ExchangeTree.Writer.W e (fun a =>
      tab (fun g : Good (S a) => pack [[decide ((S a).projection.M g ≠ none)],
        tab (fun i : Agent (S a) => pack [ratBits (old a i),
          ratBits (U (D a) [i] g), ratBits (W (D a) [i] g)])])) :=
    (hold.field (N.const 2)).congr fun a => by rw [rootPacket, fieldAt_pack _ _ (by simp)]; rfl
  have table : ExchangeTree.Writer.W e (fun a =>
      tab (fun g : Good (S a) => pack [[decide ((S a).projection.M g ≠ none)],
        tab (fun i : Agent (S a) => pack [ratBits (new a i),
          ratBits (U (D a) [i] g), ratBits (W (D a) [i] g)])])) := by
    apply ExchangeTree.Writer.W.table hs.goods
    let outer := ask e m
    let row (b : Index m) := pack [[decide ((S b.1).projection.M b.2 ≠ none)],
      tab (fun i : Agent (S b.1) => pack [ratBits (old b.1 i),
        ratBits (U (D b.1) [i] b.2), ratBits (W (D b.1) [i] b.2)])]
    have outer_input := ask_outer e m
    have row_read : ExchangeTree.Writer.W outer row :=
      ((data.pull Sigma.fst outer_input).field (ask_inner e m)).congr fun b => by
        exact fieldAt_tab _ b.2
    have mark := row_read.field (N.const 0)
    have old_vector : ExchangeTree.Writer.W outer (fun b : Index m =>
        tab (fun i : Agent (S b.1) => pack [ratBits (old b.1 i),
          ratBits (U (D b.1) [i] b.2), ratBits (W (D b.1) [i] b.2)])) :=
      (row_read.field (N.const 1)).congr fun b => by
        dsimp only [row]
        rw [fieldAt_pack _ _ (by simp)]
        rfl
    have new_row : ExchangeTree.Writer.W outer (fun b =>
        tab (fun i : Agent (S b.1) => pack [ratBits (new b.1 i),
          ratBits (U (D b.1) [i] b.2), ratBits (W (D b.1) [i] b.2)])) := by
      let n' := fun b : Index m => n b.1
      apply ExchangeTree.Writer.W.table (hs.agents.pull Sigma.fst outer_input)
      have inner := ask_outer outer n'
      have iread := ask_inner outer n'
      have old_entry : ExchangeTree.Writer.W (ask outer n') (fun z : Index n' =>
          pack [ratBits (old z.1.1 z.2), ratBits (U (D z.1.1) [z.2] z.1.2),
            ratBits (W (D z.1.1) [z.2] z.1.2)]) :=
        ((old_vector.pull Sigma.fst inner).field iread).congr fun z => fieldAt_tab _ z.2
      have new_x := Estimate.vector_get (j := fun z : Index n' => z.2)
        (hnew.pull (fun z : Index n' => z.1.1) (outer_input.pull Sigma.fst inner)) iread
      have uread : ExchangeTree.Writer.W (ask outer n') (fun z : Index n' =>
          ratBits (U (D z.1.1) [z.2] z.1.2)) :=
        (old_entry.field (N.const 1)).congr fun z => by rw [fieldAt_pack _ _ (by simp)]; rfl
      have wread : ExchangeTree.Writer.W (ask outer n') (fun z : Index n' =>
          ratBits (W (D z.1.1) [z.2] z.1.2)) :=
        (old_entry.field (N.const 2)).congr fun z => by rw [fieldAt_pack _ _ (by simp)]; rfl
      exact (ForestWords.append (ForestWords.framed new_x)
        (ForestWords.append (ForestWords.framed uread) (ForestWords.framed wread))).congr
        fun _ => by simp [pack]
    exact (mark.pair new_row).congr fun b => by
      dsimp only [row]
      rw [fieldAt_pack _ _ (by simp)]
      rfl
  exact (ForestWords.append (ForestWords.framed fm)
    (ForestWords.append (ForestWords.framed fk) (ForestWords.framed table))).congr fun a => by
    rw [rootPacket, fieldAt_pack _ _ (by simp), fieldAt_pack _ _ (by simp)]
    simp [rootPacket, pack]

theorem rootScoreReader_of_eval (hs : Writer.Source e (fun a => (S a).projection))
    (hold : ExchangeTree.Writer.W e (fun a => rootPacket (D a) (old a)))
    (f : Word → Word) (hf : f ∈ FP)
    (correct : ∀ {s : SMExchangeInput} {t : SMFlow s} (d : PathData t) (x : Agent s → ℚ),
      f (rootPacket d x) = ratBits (rootObjective d x)) :
    RootScoreReader e D := by
  intro β input l hl x hx
  obtain ⟨g,hg,eg⟩ := patch_root_packet (ExchangeTree.Writer.W.pull hs l hl) (hold.pull l hl) hx
  exact ⟨f ∘ g, mem_FP_comp hg hf, fun b => by rw [Function.comp_apply, eg, correct]⟩

end ChargedRootPacket

section RootPointRead
open ExchangeTree ExchangeTree.Writer RoundCode Complexity

variable {α β : Type} {e : α → Word} {e' : β → Word} {S : α → SMExchangeInput}
  {point : ∀ a, Submodular.Layout.Point (S a)}

private theorem pack_at_least_fields (l : List Word) : l.length ≤ (pack l).length := by
  induction l with
  | nil => simp
  | cons w l ih =>
    change l.length+1 ≤ (frame w ++ pack l).length
    simp only [frame, List.length_append, List.length_replicate, List.length_cons]
    omega

private theorem point_at_least_nodes (s : SMExchangeInput) (x : Submodular.Layout.Point s) :
    ExchangeTree.Layout.count s.projection.I.n s.projection.h ≤ (Oracle.pointWord x).length := by
  have pos : 0 < ExchangeTree.Layout.width s.projection := by
    unfold ExchangeTree.Layout.width
    omega
  calc
    _ ≤ ExchangeTree.Layout.cols s.projection := Nat.le_mul_of_pos_right _ pos
    _ ≤ Submodular.Layout.cols s := Nat.le_add_right _ _
    _ ≤ _ := by
      simpa [Oracle.pointWord, tab] using pack_at_least_fields (List.ofFn fun i => ratBits (x i))

private theorem unary_word {n : α → ℕ} (hn : N e n) :
    ExchangeTree.Writer.W e (fun a => List.replicate (n a) true) := by
  obtain ⟨g,hg,eg⟩ := hn
  exact ⟨_,hg.mem_FP,fun a => congrArg (fun k => List.replicate k true) (eg a)⟩

/-- Recover the legacy source padding using the actual point length as the
cap for the unary history count. -/
theorem writerSource_of_point (hw : ExchangeTree.Writer.W e (fun a => (S a).word))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (point a))) :
    Writer.Source e (fun a => (S a).projection) := by
  let p := fun a => (S a).projection
  have word : ExchangeTree.Writer.W e (fun a => exchangeBits (p a)) :=
    (hw.field (N.const 0)).congr fun a => by rw [SMExchangeInput.word, fieldAt_pack _ _ (by simp)]; rfl
  have request : ExchangeTree.Writer.W e (fun a => SantaClaus.request (p a).I (p a).h) :=
    (word.field (N.const 0)).congr fun a => by rw [exchangeBits, fieldAt_pack _ _ (by simp)]; rfl
  have encoded : ExchangeTree.Writer.W e (fun a => encode (p a).I) :=
    (request.field (N.const 0)).congr fun a => by rw [SantaClaus.request, fieldAt_pack _ _ (by simp)]; rfl
  have query : ExchangeTree.Writer.W e (fun a => Capped.queryWord (p a).I 0) :=
    encoded.pair (Q.const 0)
  have hn : N e (fun a => (p a).I.n) := by
    obtain ⟨g,hg,eg⟩ := query
    exact ⟨_, Capped.field_dimensions_fp.1.comp hg, fun a => by
      simp only [eg]
      exact (Capped.access _ _).1⟩
  have hlog : N e (fun a => roundsLog (p a).I.n) := by
    refine (((N.const 2).mul hn).sub (N.const 1)).bits.length.congr fun a => ?_
    rw [roundsLog_eq, natBits, Nat.size_eq_bits_len]
    apply eq_of_forall_ge_iff
    intro k
    rw [Nat.size_le, Nat.clog_le_iff_le_pow (by decide)]
    have hn := (p a).hn
    omega
  have hdepth : N e (fun a => (p a).h) :=
    ((request.field (N.const 1)).decode hlog).congr fun a => by
      rw [SantaClaus.request, fieldAt_pack _ _ (by simp)]
      exact cappedNat_bits (p a).depth.2
  obtain ⟨n,nfp,nexact⟩ := hn
  obtain ⟨h,hfp,hexact⟩ := hdepth
  obtain ⟨cap,capfp,capexact⟩ := hx.length
  have count : N e (fun a => ExchangeTree.Layout.count (p a).I.n (p a).h) :=
    ⟨_, unary_node_count nfp hfp capfp, fun a => by
      rw [nexact, hexact, capexact]
      exact min_eq_left (point_at_least_nodes (S a) (point a))⟩
  have loss : N e (fun a => lossSC (p a).I.n (p a).h) :=
    ⟨_, unary_loss nfp (hfp.max (UnaryFn.const 1)) (fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)),
      fun a => by
        rw [nexact]
        change lossSC (p a).I.n (max (h (e a)) 1) = _
        rw [hexact, max_eq_left (p a).depth.1]⟩
  exact (ForestWords.append (ForestWords.framed word)
    (ForestWords.append (ForestWords.framed (unary_word count))
      (ForestWords.framed (unary_word loss)))).congr fun a => by simp [Writer.input,pack,p]

private theorem read_point_root_field (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (point a)))
    (field : ∀ a, ExchangeTree.Layout.Field (S a).projection)
    (index : N e (fun a => (ExchangeTree.Layout.fieldIndex (S a).projection (field a)).val)) :
    Q e (fun a => ExchangeTree.Layout.lookup (S a).projection [] (field a)
      (Submodular.Layout.oldPoint (S a) (point a))) := by
  let j (a : α) := ExchangeTree.Layout.column (S a).projection
    (⟨[], Nat.zero_le _⟩,field a)
  let ix (a : α) : Fin (Submodular.Layout.cols (S a)) := Fin.castAdd _ (j a)
  have rank : N e (fun a => (ix a).val) := index.congr fun a => by
    change (ExchangeTree.Layout.fieldIndex (S a).projection (field a)).val = (j a).val
    let p := (S a).projection
    let root : ExchangeTree.Layout.Node p := ⟨[], Nat.zero_le _⟩
    change (ExchangeTree.Layout.fieldIndex p (field a)).val =
      (finProdFinEquiv (ExchangeTree.Layout.numbering p p.h root,
        ExchangeTree.Layout.fieldIndex p (field a))).val
    rw [finProdFinEquiv_apply_val, ExchangeTree.Layout.numbering_val]
    simp [root, ExchangeTree.Layout.number]
  refine (hx.field rank).congr fun a => ?_
  rw [Oracle.pointWord, fieldAt_tab _ (ix a)]
  unfold ExchangeTree.Layout.lookup Submodular.Layout.oldPoint
  simp only [List.length_nil, Nat.zero_le, dite_eq_left, LinearMap.proj_apply]
  rfl

theorem read_root_edge_word (hs : Writer.Source e (fun a => (S a).projection))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (point a))) :
    ExchangeTree.Writer.W e (fun a => edgeWord (rootRat ((Submodular.Layout.readFlow (S a) (point a)).flow []))) := by
  let p := fun a => (S a).projection
  let f (a : α) := (Submodular.Layout.readFlow (S a) (point a)).flow []
  have data : ExchangeTree.RouteWords.ReadFlow e p f := by
    refine ⟨hs, ?_⟩
    intro β w l hl i hi
    have hs' : Writer.Source w (fun b => (S (l b)).projection) := ExchangeTree.Writer.W.pull hs l hl
    let hx' := hx.pull l hl
    have n := hs'.agents
    have m := hs'.goods
    have d := N.const (e := w) 2
    refine ⟨read_point_root_field hx' (fun b => .inr (.inl (1,i b)))
      (d.add (hi.add (n.mul (N.const 1)))),?_⟩
    intro g hg
    have b := hg.add (m.mul hi)
    exact ⟨read_point_root_field hx' (fun z => .inr (.inr (.inl (0,i z,g z))))
      (d.add ((d.mul n).add (b.add ((n.mul m).mul (N.const 0))))),
      read_point_root_field hx' (fun z => .inr (.inr (.inl (1,i z,g z))))
      (d.add ((d.mul n).add (b.add ((n.mul m).mul (N.const 1)))))⟩
  refine read_edge_word hs (fun a => rootRat (f a)) ?_
  intro β w l hl r hr
  have HS := ExchangeTree.Writer.W.pull hs l hl
  have HF := data.pull l hl
  refine edge_cases (r := r) HS hr (fun b => rootRat (f (l b))) ?_ ?_ ?_ ?_
  · intro γ v k hk i hi
    have hk' := hl.pull k hk
    have hs' : Writer.Source v (fun z => (S (l (k z))).projection) :=
      ExchangeTree.Writer.W.pull hs (l ∘ k) hk'
    have empty_read : Q v (fun z => (f (l (k z))).empty (i z)) :=
      read_point_root_field (hx.pull (l ∘ k) hk') (fun z => .inr (.inl (0,i z)))
        ((N.const 2).add (hi.add (hs'.agents.mul (N.const 0))))
    let F := HF.pull k hk
    let m := fun z => (p (l (k z))).I.m
    let ext := ask_outer v m
    have ha := F.agent Sigma.fst ext (fun z => i z.1) (hi.pull Sigma.fst ext)
    exact empty_read.add (Q.sum F.src.goods (fun z g => (f (l (k z))).first (i z) g)
      (ha.2 (fun z => z.2) (ask_inner v m)).1)
  · intro γ v k hk i hi g hg
    have out := (HF.agent k hk i hi).2 g hg
    exact out.1.add out.2
  · intro γ v k hk g hg
    exact (HF.pull k hk).load hg
  · intro γ v k hk i hi
    exact (HF.agent k hk i hi).1

end RootPointRead

/-- Input of the pure charged root pass. Its third field carries the precomputed
subtree amounts for the same layout point as the first two fields. -/
def rootStageWord {s : SMExchangeInput} (x : Submodular.Layout.Point s)
    (D : PathData (Submodular.Layout.readFlow s x)) : Word :=
  pack [s.word, Oracle.pointWord x,
    rootPacket D (fun i => ((Submodular.Layout.readFlow s x).flow [i]).mass)]

private structure RootStageInput where
  s : SMExchangeInput
  x : Submodular.Layout.Point s
  D : PathData (Submodular.Layout.readFlow s x)
  explicit : Explicit (Submodular.Layout.readFlow s x)
  goods_pos : 0 < s.projection.I.m

set_option maxHeartbeats 1000000 in
open ExchangeTree.Writer Complexity in
theorem rootStageFP (f : Word → Word) (hf : f ∈ FP)
    (correct : ∀ {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
      (x : Agent s → ℚ), f (rootPacket D x) = ratBits (rootObjective D x)) :
    ∃ run ∈ FP, ∀ {s : SMExchangeInput} (x : Submodular.Layout.Point s)
      (D : PathData (Submodular.Layout.readFlow s x))
      (he : Explicit (Submodular.Layout.readFlow s x)) (hm : 0 < s.projection.I.m),
      ∃ r : RootChoice D, run (rootStageWord x D) =
          pack [pack (r.initial.map (trailBits s.projection)), setBitsSC r.endpoints] ∧
        r.state.valid D ∧ phi D r.state < 1/8 := by
  let e (a : RootStageInput) := rootStageWord a.x a.D
  have input : ExchangeTree.Writer.W e e := ExchangeTree.Writer.W.self e
  have word : ExchangeTree.Writer.W e (fun a => a.s.word) :=
    (input.field (N.const 0)).congr fun a => by
      change fieldAt (rootStageWord a.x a.D) 0 = _
      rw [rootStageWord,fieldAt_pack _ _ (by simp)] <;>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ]
  have point : ExchangeTree.Writer.W e (fun a => Oracle.pointWord a.x) :=
    (input.field (N.const 1)).congr fun a => by
      change fieldAt (rootStageWord a.x a.D) 1 = _
      rw [rootStageWord,fieldAt_pack _ _ (by simp)] <;>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ]
  have objects : ExchangeTree.Writer.W e (fun a => rootPacket a.D (fun i =>
      ((Submodular.Layout.readFlow a.s a.x).flow [i]).mass)) :=
    (input.field (N.const 2)).congr fun a => by
      change fieldAt (rootStageWord a.x a.D) 2 = _
      rw [rootStageWord,fieldAt_pack _ _ (by simp)] <;>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ]
  have source := writerSource_of_point (S := RootStageInput.s) (point := RootStageInput.x) word point
  have table := read_root_edge_word (S := RootStageInput.s) (point := RootStageInput.x) source point
  have reader : RootScoreReader e RootStageInput.D :=
    rootScoreReader_of_eval (S := RootStageInput.s) (D := RootStageInput.D) source objects f hf correct
  obtain ⟨r, out, valid⟩ := read_charged_roots (S := RootStageInput.s) (D := RootStageInput.D)
    RootStageInput.explicit
    RootStageInput.goods_pos source table reader
  obtain ⟨run,hRun,encoded⟩ := out
  refine ⟨run,hRun,fun {s} x D he hm => ?_⟩
  let a : RootStageInput := ⟨s,x,D,he,hm⟩
  exact ⟨r a, encoded a, valid a⟩

end SantaClaus.Submodular
