import SantaClaus.Algorithm.Submodular.ExchangeSpec
import SantaClaus.Algorithm.ExchangeFlow

/-! Disjoint witness trees rooted at endpoints of initial paths. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

abbrev History (s : SMExchangeInput) := List (Agent s)

def trailEndpoint {s : SMExchangeInput} (p : Trail s) : Option (Agent s) :=
  match p.2.getLast? with
  | none => some p.1
  | some g => s.projection.M g

-- uses: bigTrail
theorem trailEndpoint_of_big {s : SMExchangeInput} {i : Agent s}
    {gs : List (Good s)} {endAgent : Option (Agent s)}
    (h : bigTrail s.projection i gs endAgent) :
    trailEndpoint (s := s) (i, gs) = endAgent := by
  induction gs generalizing i with
  | nil => exact h.symm
  | cons g gs ih =>
    cases hg : s.projection.M g with
    | none =>
      have htail : gs = [] ∧ endAgent = none := by
        simpa only [bigTrail, hg] using h.2
      rcases htail with ⟨rfl,rfl⟩
      simp [trailEndpoint, hg]
    | some j =>
      have htail : bigTrail s.projection j gs endAgent := by
        simpa only [bigTrail, hg] using h.2
      have he := ih htail
      cases gs with
      | nil => simpa [trailEndpoint, hg] using he
      | cons k ks => simpa [trailEndpoint, List.getLast?_cons] using he

-- uses: trailEndpoint_of_big smallTrail
theorem trailEndpoint_of_small {s : SMExchangeInput} {X : Finset (Agent s)}
    {p : Trail s} (h : smallTrail s.projection X p) {i : Agent s}
    (hi : trailEndpoint p = some i) : i ∈ X := by
  rcases h.2.2 with ⟨g, gs, hp, _, _, hs⟩
  cases hg : s.projection.M g with
  | none =>
    have htail : gs = [] := by simpa only [hg] using hs
    simp [trailEndpoint, hp, htail, hg] at hi
  | some j =>
    obtain ⟨endAgent, ht, hall⟩ : ∃ endAgent, bigTrail s.projection j gs endAgent ∧
      ∀ k, endAgent = some k → k ∈ X := by simpa only [hg] using hs
    have he := trailEndpoint_of_big (s := s) ht
    have hp' : trailEndpoint p = trailEndpoint (s := s) (j,gs) := by
      cases gs <;> simp [trailEndpoint, hp, hg, List.getLast?_cons]
    exact hall i (he.symm.trans (hp'.symm.trans hi))

structure ViableForest (s : SMExchangeInput) where
  initial : List (Trail s)
  nodes : Finset (History s)
  paths : History s → List (Trail s)
  root_legal : initialSC s.projection initial
  root_terminal : ∀ p ∈ initial, ∃ i, bigTrail s.projection p.1 p.2 (some i)
  root_nodes : ∀ i, [i] ∈ nodes ↔ ∃ p ∈ initial, trailEndpoint p = some i
  child_nodes : ∀ (u : History s), u ≠ [] → ∀ i,
    i :: u ∈ nodes ↔ u ∈ nodes ∧ ∃ p ∈ paths u, trailEndpoint p = some i
  depths : ∀ u ∈ nodes, 0 < u.length ∧ u.length ≤ s.projection.h
  unique_label : ∀ {u v}, u ∈ nodes → v ∈ nodes → u.head? = v.head? → u = v
  empty_outside : ∀ u ∉ nodes, paths u = []
  legal_paths : ∀ u ∈ nodes, ∀ p ∈ paths u,
    u.head? = some p.1 ∧ smallTrail s.projection Finset.univ p
  valuable : ∀ u ∈ nodes, ∀ i, u.head? = some i →
    (1 / 2 : ℚ) ≤ s.valuation i (trailFirstGoods (paths u) i)
  disjoint_goods : (initial.flatMap Prod.snd ++ (nodes.toList.flatMap paths).flatMap Prod.snd).Nodup

private def witnessGoods (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (i : Agent s) : Finset (Good s) :=
  Finset.univ.filter (fun g => a g = some i)

private def HasBig (s : SMExchangeInput) (a : SMAlloc s.rawInstance) (i : Agent s) : Prop :=
  ∃ g ∈ witnessGoods s a i, s.delta ≤ s.projection.I.v i g

private def witnessWeight (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (i : Agent s) (g : Good s) : ℚ :=
  if HasBig s a i ∨ g ∉ witnessGoods s a i then s.projection.I.v i g
  else (s.valuation i).supportWeights (witnessGoods s a i).toList g

private theorem witnessWeight_nonneg (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (i : Agent s) (g : Good s) : 0 ≤ witnessWeight s a i g := by
  unfold witnessWeight
  split
  · exact s.projection.I.nonneg i g
  · apply SMValuation.supportWeights_nonneg

private theorem witnessWeight_le (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (i : Agent s) (g : Good s) : witnessWeight s a i g ≤ s.projection.I.v i g := by
  unfold witnessWeight
  split
  · exact le_rfl
  · rw [s.singleton]
    exact SMValuation.supportWeights_le_singleton _ _ _

private theorem witnessWeight_big (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (i : Agent s) (g : Good s) (h : s.delta ≤ s.projection.I.v i g) :
    witnessWeight s a i g = s.projection.I.v i g := by
  apply ite_eq_left
  by_cases hm : g ∈ witnessGoods s a i
  · exact Or.inl ⟨g, hm, h⟩
  · exact Or.inr hm

abbrev witnessProjection (s : SMExchangeInput) (a : SMAlloc s.rawInstance) :
    ExchangeInput where
  I := { s.projection.I with
    v := witnessWeight s a
    nonneg := witnessWeight_nonneg s a }
  h := s.projection.h
  hn := s.projection.hn
  depth := s.projection.depth
  M := s.projection.M
  R := s.projection.R
  single := s.projection.single
  big := by
    intro i g hg
    change s.delta ≤ witnessWeight s a i g
    have hb := s.projection.big i g hg
    rw [witnessWeight_big s a i g hb]
    exact hb
  unmatched := s.projection.unmatched

theorem witnessProjection_le (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (i : Agent s) (g : Good s) :
    (witnessProjection s a).I.v i g ≤ s.projection.I.v i g :=
  witnessWeight_le s a i g

theorem witnessProjection_big (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (i : Agent s) (g : Good s) :
    s.delta ≤ (witnessProjection s a).I.v i g ↔ s.delta ≤ s.projection.I.v i g :=
  by
    change s.delta ≤ witnessWeight s a i g ↔ s.delta ≤ s.projection.I.v i g
    exact ⟨fun h => h.trans (witnessWeight_le s a i g), fun h => by
      rw [witnessWeight_big s a i g h]
      exact h⟩

-- uses: ExchangeTree.legal witnessProjection_big witnessProjection_le
theorem witnessProjection_legal (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (u : History s) (i : Agent s) (g : Good s) :
    ExchangeTree.legal (s := witnessProjection s a) u i g →
      ExchangeTree.legal (s := s.projection) u i g := by
  intro h
  cases u with
  | nil =>
    rw [ExchangeTree.legal, ite_eq_left rfl] at h ⊢
    exact ⟨h.1,(witnessProjection_big s a i g).mp h.2⟩
  | cons j u =>
    rw [ExchangeTree.legal, ite_eq_right (by simp)] at h ⊢
    refine ⟨h.1, h.2.1.trans_le (witnessProjection_le s a i g),?_⟩
    exact lt_of_not_ge (fun hb => h.2.2.not_ge ((witnessProjection_big s a i g).mpr hb))

private theorem witnessProjection_trail (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (i : Agent s) (gs : List (Good s)) (e : Option (Agent s)) :
    bigTrail (witnessProjection s a) i gs e ↔ bigTrail s.projection i gs e := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    change (s.delta ≤ (witnessProjection s a).I.v i g ∧ _) ↔
      (s.delta ≤ s.projection.I.v i g ∧ _)
    rw [witnessProjection_big]
    refine and_congr_right (fun _ => ?_)
    cases h : s.projection.M g with
    | none => simp [witnessProjection]
    | some j => simpa [witnessProjection, h] using ih j

private theorem witnessProjection_value (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (hscore : s.target ≤ smScore s.rawInstance a) (i : Agent s) :
    1 ≤ util (witnessProjection s a).I a i := by
  let goods := witnessGoods s a i
  let f := s.valuation i
  have hgoods : goods = smBundle s.rawInstance a i := by
    ext g
    have hg : g ∈ goods ↔ a g = some i := by
      rw [show goods = witnessGoods s a i from rfl, witnessGoods, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    have hs : g ∈ smBundle s.rawInstance a i ↔ a g = some i := by
      have hraw (k : Fin s.rawInstance.m) (j : Fin s.rawInstance.n) :
          k ∈ smBundle s.rawInstance a j ↔ a k = some j := by
        simp [smBundle]
      exact hraw g i
    exact hg.trans hs.symm
  have hs : s.target ≤ s.raw i goods := by
    rw [hgoods]
    exact hscore.trans (smScore_le s.rawInstance a i)
  have hv : 1 ≤ f goods := by
    change 1 ≤ min 1 (s.raw i goods / s.target)
    exact le_min le_rfl ((one_le_div s.target_pos).mpr hs)
  have hsum : util (witnessProjection s a).I a i = ∑ g ∈ goods, witnessWeight s a i g := by
    rw [show goods = witnessGoods s a i from rfl, witnessGoods, Finset.sum_filter]
    unfold util
    apply Finset.sum_congr rfl
    intro g _
    split <;> split
    · rfl
    · rename_i hyes hno
      exact (hno hyes).elim
    · rename_i hno hyes
      exact (hno hyes).elim
    · rfl
  rw [hsum]
  by_cases hb : HasBig s a i
  · have ha : f goods ≤ ∑ g ∈ goods, f {g} := by
      have h := f.le_marginal_extension ∅ goods
      simp only [SMValuation.marginal, f.empty, Finset.insert_empty, sub_zero, zero_add] at h
      exact h
    calc
      1 ≤ ∑ g ∈ goods, f {g} := hv.trans ha
      _ = ∑ g ∈ goods, witnessWeight s a i g := by
        apply Finset.sum_congr rfl
        intro g _
        unfold witnessWeight
        rw [ite_eq_left (Or.inl hb), s.singleton]
        rfl
  · have he := f.sum_supportWeights_eq goods.toList goods.nodup_toList
    rw [Finset.toList_toFinset] at he
    calc
      1 ≤ ∑ g ∈ goods, f.supportWeights goods.toList g := hv.trans_eq he.symm
      _ = ∑ g ∈ goods, witnessWeight s a i g := by
        apply Finset.sum_congr rfl
        intro g hg
        have hg' : g ∈ witnessGoods s a i := hg
        simp only [witnessWeight, ite_eq_right (not_or.mpr ⟨hb,not_not_intro hg'⟩)]
        rfl

private def witnessHead (s : SMExchangeInput) (a : SMAlloc s.rawInstance) (i : Agent s) :
    Option (Good s) :=
  if h : HasBig s a i then some (Classical.choose h) else none

def supportedWitness (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (hscore : s.target ≤ smScore s.rawInstance a) : ExchangeTree.Trimmed (witnessProjection s a) where
  a := a
  head := witnessHead s a
  value := witnessProjection_value s a hscore
  big := by
    intro i g hg
    unfold witnessHead at hg
    split at hg
    · rename_i h
      cases hg
      obtain ⟨hmem,hbig⟩ := Classical.choose_spec h
      exact ⟨(Finset.mem_filter.mp hmem).2, (witnessProjection_big s a i _).mpr hbig⟩
    · contradiction
  little := by
    intro i hi g hg
    have hnot : ¬HasBig s a i := by
      intro hb
      simp [witnessHead, hb] at hi
    apply lt_of_not_ge
    intro hb
    exact hnot ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,
      (witnessProjection_big s a i g).mp hb⟩

theorem witnessProjection_fails (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (hf : s.augmentationFails) :
    ¬ ∃ p, initialSC (witnessProjection s a) p ∧
      ∀ t ∈ p, bigTrail (witnessProjection s a) t.1 t.2 none := by
  rintro ⟨p,hp,ht⟩
  exact hf ⟨p,hp,fun t hm => (witnessProjection_trail s a t.1 t.2 none).mp (ht t hm)⟩

private def boundedHistories (s : SMExchangeInput) (k : ℕ) : Finset (History s) :=
  (Finset.range (k+1)).biUnion
    (fun n => Finset.univ.image (fun f : Fin n → Agent s => List.ofFn f))

private theorem mem_boundedHistories (s : SMExchangeInput) (k : ℕ) (u : History s) :
    u ∈ boundedHistories s k ↔ u.length ≤ k := by
  constructor
  · intro hu
    obtain ⟨n,hn,hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hu
    simpa using (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  · intro hu
    refine Finset.mem_biUnion.mpr ⟨u.length,Finset.mem_range.mpr (Nat.lt_succ_of_le hu),?_⟩
    exact Finset.mem_image.mpr ⟨u.get,Finset.mem_univ _,List.ofFn_get u⟩

private def liveNodes {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s)) :
    Finset (History s) :=
  (boundedHistories s s.projection.h).filter (fun u => u ≠ [] ∧ ExchangeTree.live w S u)

private theorem mem_liveNodes {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s)) (u : History s) :
    u ∈ liveNodes w S ↔ u.length ≤ s.projection.h ∧ u ≠ [] ∧ ExchangeTree.live w S u := by
  simp only [liveNodes, Finset.mem_filter, mem_boundedHistories]

private def initialTrails {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s)) : List (Trail s) :=
  S.toList.map (fun i => (i, (ExchangeTree.initial w i).rest))

private def keepTrail {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (i : Agent s) (g : Good s) : Trail s :=
  (i, g :: (ExchangeTree.route w g).rest)

private def nodePaths {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (u : History s) : List (Trail s) :=
  if u ∈ liveNodes w S then
    match u.head? with
    | none => []
    | some i => (ExchangeTree.keep w (s.projection.h - u.length) i).toList.map (keepTrail w i)
  else []

private theorem mem_nodePaths {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    {u : History s} (hu : u ∈ liveNodes w S) {i : Agent s} (hi : u.head? = some i)
    (p : Trail s) :
    p ∈ nodePaths w S u ↔
      ∃ g ∈ ExchangeTree.keep w (s.projection.h - u.length) i, keepTrail w i g = p := by
  rw [nodePaths, ite_eq_left hu, hi]
  constructor
  · intro hp
    obtain ⟨g,hg,he⟩ := List.mem_map.mp hp
    exact ⟨g,Finset.mem_toList.mp hg,he⟩
  · rintro ⟨g,hg,rfl⟩
    exact List.mem_map.mpr ⟨g,Finset.mem_toList.mpr hg,rfl⟩

private theorem keepTrail_endpoint {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (i : Agent s) (g : Good s)
    (hg : ExchangeTree.entrance w g) :
    trailEndpoint (keepTrail w i g) = (ExchangeTree.route w g).last := by
  have hlegal := (ExchangeTree.route_valid w g hg).1
  have hM : (witnessProjection s a).M g = s.projection.M g := rfl
  rw [hM] at hlegal
  cases hm : s.projection.M g with
  | none =>
    rw [hm] at hlegal
    simp only [keepTrail, trailEndpoint, hlegal.1, hlegal.2,
      List.getLast?_singleton, hm]
  | some j =>
    rw [hm] at hlegal
    have he := trailEndpoint_of_big (s := s)
      ((witnessProjection_trail s a j _ _).mp hlegal)
    cases hrest : (ExchangeTree.route w g).rest with
    | nil =>
      simpa only [keepTrail, trailEndpoint, hrest, Prod.snd, Prod.fst,
        List.getLast?_nil, List.getLast?_singleton, hm] using he
    | cons head tail =>
      simpa only [keepTrail, trailEndpoint, hrest, Prod.snd, List.getLast?_cons_cons,
        List.getLast?_cons, Option.getD_some] using he

private theorem keepTrail_legal {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) {u : History s} (hu : u ≠ [])
    {i : Agent s} (hi : u.head? = some i) {g : Good s}
    (hg : g ∈ ExchangeTree.keep w (s.projection.h - u.length) i) :
    smallTrail s.projection Finset.univ (keepTrail w i g) := by
  have hstart : ExchangeTree.startsAt w S u i g := by
    unfold ExchangeTree.startsAt
    split
    · contradiction
    · exact ⟨hi,hg⟩
  obtain ⟨hlegal,_,hentrance⟩ := ExchangeTree.starts_valid w S hr hstart
  have hsmall : 0 < witnessWeight s a i g ∧ witnessWeight s a i g < s.delta := by
    unfold ExchangeTree.legal at hlegal
    split at hlegal
    · contradiction
    · exact hlegal.2
  obtain ⟨hnext,hnd,_,_⟩ := ExchangeTree.route_valid w g hentrance
  let q := ExchangeTree.route w g
  refine ⟨Finset.mem_univ _, hnd, g, q.rest, rfl, hsmall.1.trans_le (witnessWeight_le s a i g), ?_, ?_⟩
  · exact lt_of_not_ge (fun hb => hsmall.2.not_ge ((witnessProjection_big s a i g).mpr hb))
  · have hM : (witnessProjection s a).M g = s.projection.M g := rfl
    rw [hM] at hnext
    cases hm : s.projection.M g with
    | none => simpa only [keepTrail, hm] using
        (by simpa only [hm] using hnext : q.rest = [] ∧ q.last = none).1
    | some j =>
      have hl := (witnessProjection_trail s a j q.rest q.last).mp (by simpa only [hm] using hnext)
      exact ⟨q.last,hl,fun i _ => Finset.mem_univ i⟩

private theorem initialTrail_big {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) {i : Agent s}
    (hi : i ∈ s.projection.R) :
    bigTrail s.projection i (ExchangeTree.initial w i).rest (ExchangeTree.initial w i).last :=
  (witnessProjection_trail s a _ _ _).mp (ExchangeTree.initial_valid w i hi).1

private theorem liveNodes_initial {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) (i : Agent s) :
    [i] ∈ liveNodes w S ↔ ∃ p ∈ initialTrails w S, trailEndpoint p = some i := by
  have he : [i] ∈ liveNodes w S ↔ ExchangeTree.endsAt w S [] i := by
    simp only [mem_liveNodes, List.length_singleton, s.projection.depth.1, true_and,
      ExchangeTree.live]
    exact and_iff_right (by simp)
  rw [he, ExchangeTree.initial_exit]
  constructor
  · rintro ⟨j,hj,hl⟩
    refine ⟨(j,(ExchangeTree.initial w j).rest),
      List.mem_map.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩,?_⟩
    exact (trailEndpoint_of_big (initialTrail_big w (hr.subset hj))).trans hl
  · rintro ⟨p,hp,hl⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hs := Finset.mem_toList.mp hj
    exact ⟨j,hs,(trailEndpoint_of_big (initialTrail_big w (hr.subset hs))).symm.trans hl⟩

private theorem startsAt_keep {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    {u : History s} (hu : u ≠ []) (i : Agent s) (g : Good s) :
    ExchangeTree.startsAt w S u i g ↔
      u.head? = some i ∧ g ∈ ExchangeTree.keep w (s.projection.h - u.length) i := by
  unfold ExchangeTree.startsAt
  split
  · contradiction
  · rfl

private theorem liveNodes_child {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) {u : History s} (hu : u ≠ []) (i : Agent s) :
    i :: u ∈ liveNodes w S ↔ u ∈ liveNodes w S ∧
      ∃ p ∈ nodePaths w S u, trailEndpoint p = some i := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons j u =>
    have hhead : (j :: u).head? = some j := rfl
    constructor
    · intro h
      obtain ⟨hdepth,_,hl⟩ := (mem_liveNodes w S _).mp h
      change ExchangeTree.live w S (j :: u) ∧ ExchangeTree.endsAt w S (j :: u) i at hl
      have hm : j :: u ∈ liveNodes w S :=
        (mem_liveNodes w S _).mpr ⟨by simp at hdepth ⊢; omega, by simp, hl.1⟩
      refine ⟨hm,?_⟩
      rcases hl.2 with hstay | ⟨k,g,hstart,hend⟩
      · exact (hu hstay.1).elim
      have hn := (startsAt_keep w S hu k g).mp hstart
      have he : j = k := Option.some.inj hn.1
      subst k
      have hentrance := (ExchangeTree.starts_valid w S hr hstart).2.2
      exact ⟨keepTrail w j g,(mem_nodePaths w S hm hhead _).mpr ⟨g,hn.2,rfl⟩,
        (keepTrail_endpoint w j g hentrance).trans hend⟩
    · rintro ⟨hm,p,hp,hend⟩
      obtain ⟨g,hg,rfl⟩ := (mem_nodePaths w S hm hhead p).mp hp
      obtain ⟨hdepth,_,hl⟩ := (mem_liveNodes w S _).mp hm
      have hstart := (startsAt_keep w S hu j g).mpr ⟨hhead,hg⟩
      have hentrance := (ExchangeTree.starts_valid w S hr hstart).2.2
      have hlast := (keepTrail_endpoint w j g hentrance).symm.trans hend
      have hl' : ExchangeTree.live w S (i :: j :: u) :=
        ⟨hl,Or.inr ⟨j,g,hstart,hlast⟩⟩
      have hlt : (j :: u).length < s.projection.h := by
        by_contra! hle
        have hv := (ExchangeTree.live_viable w S hr i (j :: u) hl' hdepth).2
        have hn : s.projection.h - (j :: u).length = 0 := Nat.sub_eq_zero_of_le hle
        change ExchangeTree.viable w (s.projection.h - (j :: u).length) i at hv
        rw [hn] at hv
        exact hv
      exact (mem_liveNodes w S _).mpr ⟨by simpa using Nat.succ_le_of_lt hlt,by simp,hl'⟩

private theorem initial_reaches {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) {g : Good s}
    (hg : g ∈ (initialTrails w S).flatMap Prod.snd) : ExchangeTree.reaches w S [] g := by
  obtain ⟨p,hp,hpg⟩ := List.mem_flatMap.mp hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hi' := Finset.mem_toList.mp hi
  cases h : w.head i with
  | none =>
    have hfalse : g ∈ ([] : List (Good s)) := by
      simpa only [Prod.snd, ExchangeTree.initial, h] using hpg
    exact (List.not_mem_nil hfalse).elim
  | some k =>
    have hstart : ExchangeTree.startsAt w S [] i k := by
      simp [ExchangeTree.startsAt, hi', h]
    have hentrance := (ExchangeTree.starts_valid w S hr hstart).2.2
    refine ⟨i,k,hstart,(ExchangeTree.route_valid w k hentrance).2.2.1 g ?_⟩
    simpa only [Prod.snd, ExchangeTree.initial, h] using hpg

private theorem node_reaches {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) {u : History s} (hu : u ∈ liveNodes w S)
    {g : Good s} (hg : g ∈ (nodePaths w S u).flatMap Prod.snd) :
    ExchangeTree.reaches w S u g := by
  obtain ⟨p,hp,hpg⟩ := List.mem_flatMap.mp hg
  have hn := ((mem_liveNodes w S u).mp hu).2.1
  cases u with
  | nil => exact (hn rfl).elim
  | cons i u =>
    obtain ⟨k,hk,rfl⟩ := (mem_nodePaths w S hu (i := i) rfl p).mp hp
    have hstart := (startsAt_keep w S hn i k).mpr ⟨rfl,hk⟩
    have hentrance := (ExchangeTree.starts_valid w S hr hstart).2.2
    exact ⟨i,k,hstart,(ExchangeTree.route_valid w k hentrance).2.2.1 g hpg⟩

private theorem nodePaths_nodup {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) {u : History s} (hu : u ∈ liveNodes w S) :
    ((nodePaths w S u).flatMap Prod.snd).Nodup := by
  have hn := ((mem_liveNodes w S u).mp hu).2.1
  cases u with
  | nil => exact (hn rfl).elim
  | cons i u =>
    let goods := ExchangeTree.keep w (s.projection.h - (i :: u).length) i
    have hg : nodePaths w S (i :: u) = goods.toList.map (keepTrail w i) := by
      simp [nodePaths, hu, goods]
    have hentr (g : Good s) (hg : g ∈ goods.toList) : ExchangeTree.entrance w g :=
      (ExchangeTree.starts_valid w S hr
        ((startsAt_keep w S hn i g).mpr ⟨rfl,Finset.mem_toList.mp hg⟩)).2.2
    rw [hg, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun g hg => (ExchangeTree.route_valid w g (hentr g hg)).2.1,?_⟩
    apply List.Pairwise.imp_of_mem _ goods.nodup_toList
    intro g k hg hk hne j hj hj'
    exact hne (ExchangeTree.disjoint w (hentr g hg) (hentr k hk)
      ((ExchangeTree.route_valid w g (hentr g hg)).2.2.1 j hj)
      ((ExchangeTree.route_valid w k (hentr k hk)).2.2.1 j hj'))

private theorem forestGoods_nodup {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots w S) :
    ((initialTrails w S).flatMap Prod.snd ++
      ((liveNodes w S).toList.flatMap (nodePaths w S)).flatMap Prod.snd).Nodup := by
  rw [List.flatMap_assoc]
  apply List.Nodup.append (ExchangeTree.initial_list w S hr.subset hr.size).2.2.1
  · apply List.nodup_flatMap.mpr
    refine ⟨fun u hu => nodePaths_nodup w S hr (Finset.mem_toList.mp hu),?_⟩
    apply List.Pairwise.imp_of_mem _ (liveNodes w S).nodup_toList
    intro u v hu hv hne g hgu hgv
    have hu' := Finset.mem_toList.mp hu
    have hv' := Finset.mem_toList.mp hv
    exact hne (ExchangeTree.reaches_unique w S hr u v g
      ⟨((mem_liveNodes w S u).mp hu').2.2,node_reaches w S hr hu' hgu⟩
      ⟨((mem_liveNodes w S v).mp hv').2.2,node_reaches w S hr hv' hgv⟩)
  · intro g hg hrest
    obtain ⟨u,hu,hgu⟩ := List.mem_flatMap.mp hrest
    have hu' := Finset.mem_toList.mp hu
    have hl := (mem_liveNodes w S u).mp hu'
    exact hl.2.1 (ExchangeTree.reaches_unique w S hr [] u g
      ⟨trivial,initial_reaches w S hr hg⟩ ⟨hl.2.2,node_reaches w S hr hu' hgu⟩).symm

private theorem firstGoods_nodePaths {s : SMExchangeInput} {a : SMAlloc s.rawInstance}
    (w : ExchangeTree.Trimmed (witnessProjection s a)) (S : Finset (Agent s))
    {u : History s} (hu : u ∈ liveNodes w S) {i : Agent s} (hi : u.head? = some i) :
    trailFirstGoods (nodePaths w S u) i = ExchangeTree.keep w (s.projection.h - u.length) i := by
  ext g
  constructor
  · intro hg
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hg)
    obtain ⟨k,hk,rfl⟩ := (mem_nodePaths w S hu hi p).mp (List.mem_filter.mp hp).1
    have hh : k = g := by simpa [keepTrail] using he
    exact hh ▸ hk
  · intro hg
    have hp := (mem_nodePaths w S hu hi (keepTrail w i g)).mpr ⟨g,hg,rfl⟩
    apply List.mem_toFinset.mpr
    exact List.mem_filterMap.mpr ⟨keepTrail w i g,
      List.mem_filter.mpr ⟨hp, by simp [keepTrail]⟩,rfl⟩

private theorem supportedNode_value (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (hscore : s.target ≤ smScore s.rawInstance a) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots (supportedWitness s a hscore) S) {u : History s}
    (hu : u ∈ liveNodes (supportedWitness s a hscore) S) {i : Agent s} (hi : u.head? = some i) :
    (1 / 2 : ℚ) ≤ s.valuation i (trailFirstGoods (nodePaths (supportedWitness s a hscore) S u) i) := by
  rw [firstGoods_nodePaths _ _ hu hi]
  let w := supportedWitness s a hscore
  obtain ⟨hdepth,hn,hl⟩ := (mem_liveNodes w S u).mp hu
  cases u with
  | nil => exact (hn rfl).elim
  | cons j u =>
    have he : j = i := Option.some.inj hi
    subst j
    have hdepth' : u.length ≤ s.projection.h := by simp at hdepth; omega
    obtain ⟨hhead,hviable⟩ := ExchangeTree.live_viable w S hr i u hl hdepth'
    have hx : s.projection.h - u.length = (s.projection.h - (i::u).length) + 1 := by
      simp at hdepth ⊢
      omega
    rw [hx] at hviable
    let kept := ExchangeTree.keep w (s.projection.h - (i :: u).length) i
    obtain ⟨hsmall,hvalue,_,_⟩ := ExchangeTree.keep_valid w _ i hhead hviable
    have hnone : ¬HasBig s a i := by
      intro hb
      change witnessHead s a i = none at hhead
      simp [witnessHead, hb] at hhead
    have hweights : (∑ g ∈ kept, witnessWeight s a i g) =
        ∑ g ∈ kept, (s.valuation i).supportWeights (witnessGoods s a i).toList g := by
      apply Finset.sum_congr rfl
      intro g hg
      have ha := (Finset.mem_filter.mp (hsmall hg)).2.1
      have hmem : g ∈ witnessGoods s a i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
      unfold witnessWeight
      rw [ite_eq_right (not_or.mpr ⟨hnone,not_not_intro hmem⟩)]
    exact (hvalue.trans_eq hweights).trans
      ((s.valuation i).sum_supportWeights_le _ (witnessGoods s a i).nodup_toList kept)

-- uses: ExchangeTree.initial_list ExchangeTree.live_unique
theorem supportedForest (s : SMExchangeInput) (a : SMAlloc s.rawInstance)
    (hscore : s.target ≤ smScore s.rawInstance a) (S : Finset (Agent s))
    (hr : ExchangeTree.Roots (supportedWitness s a hscore) S) :
    let w := supportedWitness s a hscore
    ∃ F : ViableForest s,
      (∀ u, u ∈ F.nodes ↔ u.length ≤ s.projection.h ∧ u ≠ [] ∧ ExchangeTree.live w S u) ∧
      (∀ u ∈ F.nodes, ∀ i, u.head? = some i →
        trailFirstGoods (F.paths u) i = ExchangeTree.keep w (s.projection.h - u.length) i) := by
  dsimp only
  let w := supportedWitness s a hscore
  obtain ⟨hsubset,hsize,hexits⟩ := hr
  let hr : ExchangeTree.Roots w S := ⟨hsubset,hsize,hexits⟩
  refine ⟨{
    initial := initialTrails w S
    nodes := liveNodes w S
    paths := nodePaths w S
    root_legal := ExchangeTree.initial_list w S hsubset hsize
    root_terminal := ?_
    root_nodes := liveNodes_initial w S hr
    child_nodes := fun _ hu i => liveNodes_child w S hr hu i
    depths := ?_
    unique_label := ?_
    empty_outside := fun u hu => by rw [nodePaths, ite_eq_right hu]
    legal_paths := ?_
    valuable := fun u hu i hi => supportedNode_value s a hscore S hr hu hi
    disjoint_goods := forestGoods_nodup w S hr },
    mem_liveNodes w S, fun u hu i hi => firstGoods_nodePaths w S hu hi⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hm := Finset.mem_toList.mp hi
    obtain ⟨j,hj,_⟩ := hexits i hm
    exact ⟨j,hj ▸ initialTrail_big w (hsubset hm)⟩
  · intro u hu
    have hp := (mem_liveNodes w S u).mp hu
    exact ⟨List.length_pos_iff.mpr hp.2.1,hp.1⟩
  · intro u v hu hv he
    exact ExchangeTree.live_unique w S hr u v ((mem_liveNodes w S u).mp hu).2.2
      ((mem_liveNodes w S v).mp hv).2.2 he
  · intro u hu p hp
    have hn := ((mem_liveNodes w S u).mp hu).2.1
    cases u with
    | nil => exact (hn rfl).elim
    | cons i u =>
      obtain ⟨g,hg,rfl⟩ := (mem_nodePaths w S hu (i := i) rfl p).mp hp
      exact ⟨rfl,keepTrail_legal w S hr hn rfl hg⟩

-- uses: smOpt_attained ExchangeTree.roots witnessProjection_fails supportedForest
theorem viableForest (s : SMExchangeInput) (hot : s.target ≤ smOpt s.rawInstance)
    (hfail : s.augmentationFails) : Nonempty (ViableForest s) := by
  obtain ⟨a,ha⟩ := smOpt_attained s.rawInstance
  have hscore : s.target ≤ smScore s.rawInstance a := by rwa [ha]
  let w := supportedWitness s a hscore
  obtain ⟨S,hsubset,hsize,hexits⟩ :=
    ExchangeTree.roots w (witnessProjection_fails s a hfail)
  obtain ⟨F,_,_⟩ := supportedForest s a hscore S ⟨hsubset,hsize,hexits⟩
  exact ⟨F⟩

end SantaClaus.Submodular
