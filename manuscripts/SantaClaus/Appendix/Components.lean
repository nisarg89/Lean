import SantaClaus.Appendix.ExplorationMoments

/-! The finite exploration, cut components and the shared label cache. -/
namespace SantaClaus
noncomputable section
open MeasureTheory Classical
open scoped ENNReal

/-- Actual vertices reached by the traversal, with the incoming edge excluded. -/
def walkSet {I : Inst} (ω : Labeling I) (g : Fin I.m) :
    ℕ → ColorVertex I.n → Finset (Fin I.n) → Finset (ColorVertex I.n)
  | 0, v, _ => {v}
  | d+1, v, A => insert v ((A.filter (fun j => g ∈ ω (edgeAt j v))).biUnion
      (fun j => walkSet ω g d (colorStep j * v) (Finset.univ.erase j)))

theorem mem_walkSet {I : Inst} {ω : Labeling I} {g : Fin I.m} {d : ℕ}
    {v w : ColorVertex I.n} {A : Finset (Fin I.n)} :
    w ∈ walkSet ω g (d+1) v A ↔ w = v ∨ ∃ j ∈ A,
      g ∈ ω (edgeAt j v) ∧ w ∈ walkSet ω g d (colorStep j * v) (Finset.univ.erase j) := by
  simp only [walkSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter]
  grind

theorem self_mem_walkSet {I : Inst} (ω : Labeling I) (g : Fin I.m) (d : ℕ)
    (v : ColorVertex I.n) (A : Finset (Fin I.n)) :
    v ∈ walkSet ω g d v A := by
  cases d <;> simp [walkSet]

-- uses: mem_walkSet self_mem_walkSet
theorem walkSet_subset {I : Inst} (ω : Labeling I) (g : Fin I.m) (d : ℕ)
    (v : ColorVertex I.n) (A : Finset (Fin I.n)) :
    walkSet ω g d v A ⊆ walkSet ω g (d+1) v A := by
  induction d generalizing v A with
  | zero => simp [walkSet]
  | succ d ih =>
    intro w hw
    rcases mem_walkSet.mp hw with rfl | ⟨j,hj,hg,hc⟩
    · exact self_mem_walkSet _ _ _ _ _
    · exact mem_walkSet.mpr (.inr ⟨j,hj,hg,ih _ _ hc⟩)

-- uses: mem_walkSet reduced_child outwardStep
theorem walkSet_suffix {I : Inst} {ω : Labeling I} {g : Fin I.m} {d : ℕ}
    {v w : ColorVertex I.n} {A : Finset (Fin I.n)} (h : Outward v A ∅)
    (hw : w ∈ walkSet ω g d v A) :
    (reducedVertex v).toList <:+ (reducedVertex w).toList := by
  induction d generalizing v A with
  | zero =>
    have he : w = v := by simpa [walkSet] using hw
    rw [he]
  | succ d ih =>
    rcases mem_walkSet.mp hw with rfl | ⟨j,hj,_,hc⟩
    · exact List.suffix_rfl
    · refine List.IsSuffix.trans ?_ (ih ⟨(outwardStep h hj).2.1, by simp⟩ hc)
      rw [reduced_child (h.1 j hj)]
      exact List.suffix_cons _ _

-- uses: walkSet_suffix reduced_child outwardStep visits_insert
theorem walkSet_card {I : Inst} (ω : Labeling I) (g : Fin I.m) (d : ℕ)
    {v : ColorVertex I.n} {A : Finset (Fin I.n)} (h : Outward v A ∅) :
    (walkSet ω g d v A).card = visits g d v A ∅ ω := by
  induction d generalizing v A with
  | zero => simp [walkSet, visits, prefixKept]
  | succ d ih =>
    let B := A.filter fun j => g ∈ ω (edgeAt j v)
    let T := fun j => walkSet ω g d (colorStep j * v) (Finset.univ.erase j)
    have ho (j : Fin I.n) (hj : j ∈ A) :
        Outward (colorStep j * v) (Finset.univ.erase j) ∅ :=
      ⟨(outwardStep h hj).2.1, by simp⟩
    have hs (j : Fin I.n) (hj : j ∈ B) (w : ColorVertex I.n) (hw : w ∈ T j) :
        ⟨j, Multiplicative.ofAdd (1 : ZMod 2)⟩ :: (reducedVertex v).toList <:+
          (reducedVertex w).toList := by
      have ha := (Finset.mem_filter.mp hj).1
      rw [← reduced_child (h.1 j ha)]
      exact walkSet_suffix (ho j ha) hw
    have hv : v ∉ B.biUnion T := by
      intro he
      obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp he
      have hz := (hs j hj _ hv).length_le
      simp at hz
    have hd : (B : Set _).PairwiseDisjoint T := by
      intro j hj k hk hne
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      have eq := (List.suffix_of_suffix_length_le (hs j hj w hw) (hs k hk w hw')
        (by simp)).eq_of_length (by simp)
      exact hne (congrArg Sigma.fst (List.cons.inj eq).1)
    have he : (prefixKept g ∅).indicator (fun _ => (1:ℕ)) ω = 1 := by simp [prefixKept]
    rw [walkSet, Finset.card_insert_of_notMem hv, Finset.card_biUnion hd, visits, he, add_comm _ 1]
    apply congrArg (1 + ·)
    unfold B T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih (ho j hj), visits_insert]

/-- Every incident kept edge is explored by the next depth, except a color
excluded at the initial vertex. Backtracking along an explored edge adds no vertex. -/
-- uses: mem_walkSet self_mem_walkSet edgeMirror_spec
theorem walkSet_step {I : Inst} {ω : Labeling I} {g : Fin I.m} {d : ℕ}
    {v w : ColorVertex I.n} {A : Finset (Fin I.n)} (hw : w ∈ walkSet ω g d v A)
    {j : Fin I.n} (hj : w = v → j ∈ A) (hg : g ∈ ω (edgeAt j w)) :
    colorStep j * w ∈ walkSet ω g (d+1) v A := by
  induction d generalizing v A with
  | zero =>
    have he : w = v := by simpa [walkSet] using hw
    subst w
    exact mem_walkSet.mpr (.inr ⟨j,hj rfl,hg,self_mem_walkSet _ _ _ _ _⟩)
  | succ d ih =>
    rcases mem_walkSet.mp hw with rfl | ⟨k,hk,hb,hc⟩
    · exact mem_walkSet.mpr (.inr ⟨j,hj rfl,hg,self_mem_walkSet _ _ _ _ _⟩)
    by_cases h : w = colorStep k * v ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h
      have hsq : colorStep j * colorStep j = 1 := (edgeMirror_spec j).2.2.1
      rw [← mul_assoc, hsq, one_mul]
      exact self_mem_walkSet _ _ _ _ _
    · exact mem_walkSet.mpr (.inr ⟨k,hk,hb,
        ih hc (fun he => Finset.mem_erase.mpr ⟨fun e => h ⟨he,e⟩, Finset.mem_univ _⟩)⟩)

/-- No allowed descendant branch encounters the deleted edge. -/
def avoidsCut {n : ℕ} (i : Fin n) (v : ColorVertex n) (A : Finset (Fin n)) : Prop :=
  ∀ j ∈ A, edgeAt i 1 ∉ childEdges v j

-- uses: mem_walkSet outwardStep coneStep
theorem walkSet_afterCut {I : Inst} {ω : Labeling I} {i : Fin I.n} {g : Fin I.m} {d : ℕ}
    {v w : ColorVertex I.n} {A : Finset (Fin I.n)} (h : Outward v A ∅)
    (ha : avoidsCut i v A) (hw : w ∈ walkSet ω g d v A) :
    Relation.ReflTransGen (afterCut ω i g) v w := by
  induction d generalizing v A with
  | zero =>
    have he : w = v := by simpa [walkSet] using hw
    rw [he]
  | succ d ih =>
    rcases mem_walkSet.mp hw with rfl | ⟨j,hj,hg,hc⟩
    · exact .refl
    · have h' : Outward (colorStep j * v) (Finset.univ.erase j) ∅ :=
        ⟨(outwardStep h hj).2.1, by simp⟩
      have hn := ha j hj
      have he : edgeAt j v ≠ edgeAt i 1 := fun he =>
        hn (Set.mem_insert_iff.mpr (.inl he.symm))
      refine Relation.ReflTransGen.head ⟨j, rfl, he, hg⟩ (ih h' ?_ hc)
      intro k hk hf
      exact hn (Set.mem_insert_of_mem _ ((coneStep (h'.1 _ hk)).1 hf))

-- uses: walkSet_card walkSet_subset walkSet_step walkSet_afterCut self_mem_walkSet
theorem sideSize_stopped {I : Inst} {ω : Labeling I} {i : Fin I.n} {g : Fin I.m} {d : ℕ}
    {v : ColorVertex I.n} {A : Finset (Fin I.n)} (h : Outward v A ∅)
    (ha : avoidsCut i v A) (hb : ∀ j, edgeAt j v ≠ edgeAt i 1 → j ∈ A)
    (hs : visits g (d+1) v A ∅ ω = visits g d v A ∅ ω) :
    sideSize ω i v g + 1 = visits g d v A ∅ ω := by
  let W := walkSet ω g d v A
  have hw : v ∈ W := self_mem_walkSet _ _ _ _ _
  have hs' : W = walkSet ω g (d+1) v A :=
    Finset.eq_of_subset_of_card_le (walkSet_subset _ _ _ _ _) (by
      unfold W
      rw [walkSet_card _ _ _ h, walkSet_card _ _ _ h, hs])
  have hm (w : ColorVertex I.n) : Relation.ReflTransGen (afterCut ω i g) v w ↔ w ∈ W := by
    refine ⟨?_, fun hh => walkSet_afterCut h ha hh⟩
    intro hr
    induction hr with
    | refl => exact hw
    | @tail w u _ he ih =>
      obtain ⟨j, rfl, hn, hg⟩ := he
      rw [hs']
      exact walkSet_step ih (fun h' => hb j (by subst w; exact hn)) hg
  have he : sideSize ω i v g = (W.erase v).card := by
    rw [sideSize]
    change Nat.card {w : ColorVertex I.n // Relation.ReflTransGen (afterCut ω i g) v w ∧ w ≠ v} = _
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro w
    simp [hm, and_comm]
  have hp : 0 < W.card := Finset.card_pos.mpr ⟨_,hw⟩
  rw [he, Finset.card_erase_of_mem hw, Nat.sub_add_cancel hp]
  exact walkSet_card _ _ _ h

-- uses: coneStep outwardRoot outwardStep edgeAt_back
theorem cutEndpoints {n : ℕ} (i : Fin n) (v : ColorVertex n) (hv : v = 1 ∨ v = colorStep i) :
    let A := Finset.univ.erase i
    Outward v A ∅ ∧ avoidsCut i v A ∧ ∀ j, edgeAt j v ≠ edgeAt i 1 → j ∈ A := by
  let A := Finset.univ.erase i
  let e := edgeAt i (1 : ColorVertex n)
  have h0 := outwardRoot n
  have hi : (reducedVertex (1 : ColorVertex n)).fstIdx ≠ some i := h0.1 _ (Finset.mem_univ _)
  have hback : edgeAt i (colorStep i) = e := by simpa using edgeAt_back i (1 : ColorVertex n)
  have hev : edgeAt i v = e := by rcases hv with rfl | rfl <;> first | rfl | exact hback
  refine ⟨?_, ?_, fun j hj => Finset.mem_erase.mpr ⟨fun h => hj (by subst j; exact hev), Finset.mem_univ _⟩⟩
  · rcases hv with rfl | rfl
    · exact ⟨fun j _ => h0.1 j (Finset.mem_univ _), by simp⟩
    · have h := (outwardStep h0 (Finset.mem_univ i)).2.1
      rw [mul_one] at h
      exact ⟨h, by simp⟩
  · intro j hj
    rcases hv with rfl | rfl
    · intro he
      rcases Set.mem_insert_iff.mp he with he | he
      · exact (Finset.mem_erase.mp hj).1 (congrArg (fun z => z.val.1) he.symm)
      · exact (coneStep (h0.1 _ (Finset.mem_univ j))).2 i he
    · have h := (outwardStep h0 (Finset.mem_univ i)).2.1
      rw [mul_one] at h
      have hn := (coneStep hi).2 i
      rw [mul_one] at hn
      exact fun he => hn ((coneStep (h j hj)).1 he)

-- uses: visits_insert
theorem splitVisits {I : Inst} {ω : Labeling I} {i : Fin I.n} {g : Fin I.m}
    (hg : g ∈ ω (edgeAt i 1)) (d : ℕ) :
    visits g (d+1) 1 Finset.univ ∅ ω =
      visits g (d+1) 1 (Finset.univ.erase i) ∅ ω +
      visits g d (colorStep i) (Finset.univ.erase i) ∅ ω := by
  let f := fun j : Fin I.n =>
    visits g d (colorStep j * 1) (Finset.univ.erase j) (insert (edgeAt j 1) ∅) ω
  have hf : f i = visits g d (colorStep i) (Finset.univ.erase i) ∅ ω := by
    unfold f
    rw [visits_insert, ite_eq_left hg, mul_one]
  simp only [visits]
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i), hf, add_assoc]

/-- The check at the root determines both cut sizes, without querying any
additional labels, whenever the root edge actually requests the good. -/
-- uses: visits_mono splitVisits cutEndpoints sideSize_stopped
theorem stoppedCuts {I : Inst} {ω : Labeling I} {i : Fin I.n} {g : Fin I.m} {d : ℕ}
    (hg : g ∈ ω (edgeAt i 1))
    (hs : visits g (d+2) 1 Finset.univ ∅ ω = visits g (d+1) 1 Finset.univ ∅ ω) :
    sideSize ω i 1 g + 1 = visits g (d+1) 1 (Finset.univ.erase i) ∅ ω ∧
    sideSize ω i (colorStep i) g + 1 = visits g d (colorStep i) (Finset.univ.erase i) ∅ ω := by
  have h₁ : visits g (d+1) 1 (Finset.univ.erase i) ∅ ω ≤
      visits g (d+2) 1 (Finset.univ.erase i) ∅ ω :=
    visits_mono (I := I) g 1 (Finset.univ.erase i) ∅ (Nat.le_succ (d+1)) ω
  have h₂ : visits g d (colorStep i) (Finset.univ.erase i) ∅ ω ≤
      visits g (d+1) (colorStep i) (Finset.univ.erase i) ∅ ω :=
    visits_mono (I := I) g (colorStep i) (Finset.univ.erase i) ∅ (Nat.le_succ d) ω
  have he : visits g (d+2) 1 (Finset.univ.erase i) ∅ ω +
      visits g (d+1) (colorStep i) (Finset.univ.erase i) ∅ ω =
      visits g (d+1) 1 (Finset.univ.erase i) ∅ ω +
      visits g d (colorStep i) (Finset.univ.erase i) ∅ ω :=
    (splitVisits hg (d+1)).symm.trans (hs.trans (splitVisits hg d))
  obtain ⟨h, ha, hb⟩ := cutEndpoints i 1 (.inl rfl)
  obtain ⟨h', ha', hb'⟩ := cutEndpoints i (colorStep i) (.inr rfl)
  have hl : visits g (d+2) 1 (Finset.univ.erase i) ∅ ω =
      visits g (d+1) 1 (Finset.univ.erase i) ∅ ω := by omega
  exact ⟨sideSize_stopped h ha hb hl, sideSize_stopped h' ha' hb' (by omega)⟩

def labelsAt {n : ℕ} (v : ColorVertex n) : Finset (ColorEdge n) :=
  Finset.univ.image fun j => edgeAt j v

/-- One cache shared by all goods, with every root label even for zero goods. -/
def cacheEdges {I : Inst} (ω : Labeling I) (d : ℕ) : Finset (ColorEdge I.n) :=
  labelsAt 1 ∪ Finset.univ.biUnion (fun g : Fin I.m =>
    (walkSet ω g d 1 Finset.univ).biUnion labelsAt)

-- uses: walkSet_card outwardRoot
theorem cacheEdges_card {I : Inst} (ω : Labeling I) (d : ℕ) :
    (cacheEdges ω d).card ≤ I.n + ∑ g : Fin I.m, I.n * visits g d 1 Finset.univ ∅ ω := by
  have hb (v : ColorVertex I.n) : (labelsAt v).card ≤ I.n :=
    Finset.card_image_le.trans (by simp)
  apply le_trans (Finset.card_union_le _ _)
  refine Nat.add_le_add (hb _) (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro g _
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun v _ => hb v)).trans ?_)
  rw [Finset.sum_const, walkSet_card ω g _ (outwardRoot _), smul_eq_mul, mul_comm]

-- uses: mem_walkSet self_mem_walkSet
theorem walkSet_local {I : Inst} {ω η : Labeling I} {g : Fin I.m} {d : ℕ}
    {v : ColorVertex I.n} {A : Finset (Fin I.n)}
    (he : ∀ w ∈ walkSet ω g d v A, ∀ j, ω (edgeAt j w) = η (edgeAt j w)) :
    walkSet ω g (d+1) v A = walkSet η g (d+1) v A := by
  induction d generalizing v A with
  | zero =>
    have hv := he v (self_mem_walkSet _ _ _ _ _)
    ext w
    simp only [walkSet, hv]
  | succ d ih =>
    have hv := he v (self_mem_walkSet _ _ _ _ _)
    have hc (j : Fin I.n) (hj : j ∈ A) (hg : g ∈ ω (edgeAt j v)) :
        walkSet ω g (d+1) (colorStep j * v) (Finset.univ.erase j) =
        walkSet η g (d+1) (colorStep j * v) (Finset.univ.erase j) :=
      ih fun w hw => he w (mem_walkSet.mpr (.inr ⟨j,hj,hg,hw⟩))
    ext w
    rw [mem_walkSet, mem_walkSet]
    apply or_congr_right
    apply exists_congr
    intro j
    rw [← hv]
    by_cases hj : j ∈ A
    · by_cases hg : g ∈ ω (edgeAt j v)
      · rw [hc j hj hg]
      · simp [hg]
    · simp [hj]

-- uses: mem_walkSet
theorem walkSet_mono_colors {I : Inst} {ω : Labeling I} {g : Fin I.m} {d : ℕ}
    {v : ColorVertex I.n} {A B : Finset (Fin I.n)} (h : A ⊆ B) :
    walkSet ω g d v A ⊆ walkSet ω g d v B := by
  cases d with
  | zero => simp [walkSet]
  | succ d =>
    intro w hw
    rcases mem_walkSet.mp hw with rfl | ⟨j,hj,hg,hc⟩
    · exact mem_walkSet.mpr (.inl rfl)
    · exact mem_walkSet.mpr (.inr ⟨j,h hj,hg,hc⟩)

-- uses: walkSet_subset walkSet_local
theorem walkSet_local_same {I : Inst} {ω η : Labeling I} {g : Fin I.m} {d : ℕ}
    {v : ColorVertex I.n} {A : Finset (Fin I.n)}
    (he : ∀ w ∈ walkSet ω g d v A, ∀ j, ω (edgeAt j w) = η (edgeAt j w)) :
    walkSet ω g d v A = walkSet η g d v A := by
  cases d with
  | zero => simp [walkSet]
  | succ d => exact walkSet_local fun w hw => he w (walkSet_subset _ _ _ _ _ hw)

-- uses: walkSet_local walkSet_local_same walkSet_card outwardRoot
theorem cacheEdges_local {I : Inst} {ω η : Labeling I} {d : ℕ}
    (he : Set.EqOn ω η (cacheEdges ω d)) :
    rootRequests I ω = rootRequests I η ∧
    ∀ g : Fin I.m, visits g d 1 Finset.univ ∅ ω = visits g d 1 Finset.univ ∅ η ∧
      visits g (d+1) 1 Finset.univ ∅ ω = visits g (d+1) 1 Finset.univ ∅ η := by
  constructor
  · funext i
    exact he (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  · intro g
    have hc (w) (hw : w ∈ walkSet ω g d 1 Finset.univ) (j) : ω (edgeAt j w) = η (edgeAt j w) :=
      he (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩)))
    simp only [← walkSet_card _ _ _ (outwardRoot _), walkSet_local_same hc, walkSet_local hc, and_self]

-- uses: explorationTerminates
theorem simultaneousStop {I : Inst} (D : RequestLaw I) (hD : D.fits) :
    ∀ᵐ ω ∂edgeMeasure D, ∃ d : ℕ, ∀ g : Fin I.m,
      visits g (d+2) 1 Finset.univ ∅ ω = visits g (d+1) 1 Finset.univ ∅ ω := by
  filter_upwards [explorationTerminates D hD] with ω h
  choose d hd using h
  refine ⟨Finset.univ.sup d, fun g => ?_⟩
  have hg : d g ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ _)
  exact (hd g _ (by omega)).trans (hd g _ (by omega)).symm

-- uses: walkSet_local_same
theorem cacheEdges_eq {I : Inst} {ω η : Labeling I} {d : ℕ}
    (he : Set.EqOn ω η (cacheEdges ω d)) :
    cacheEdges ω d = cacheEdges η d := by
  have hc (g : Fin I.m) : walkSet ω g d 1 Finset.univ = walkSet η g d 1 Finset.univ := by
    apply walkSet_local_same
    intro w hw j
    exact he (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩)))
  simp_rw [cacheEdges, hc]

-- uses: walkSet_local_same walkSet_mono_colors walkSet_card mem_walkSet cacheEdges_local stoppedCuts cutEndpoints
theorem stoppedCuts_local {I : Inst} {ω η : Labeling I} {i : Fin I.n} {g : Fin I.m} {d : ℕ}
    (hg : g ∈ ω (edgeAt i 1))
    (hs : visits g (d+2) 1 Finset.univ ∅ ω = visits g (d+1) 1 Finset.univ ∅ ω)
    (he : Set.EqOn ω η (cacheEdges ω (d+1))) :
    sideSize ω i 1 g = sideSize η i 1 g ∧
      sideSize ω i (colorStep i) g = sideSize η i (colorStep i) g := by
  obtain ⟨hR,hV⟩ := cacheEdges_local he
  have hg' : g ∈ η (edgeAt i 1) := by
    change g ∈ rootRequests I η i
    rw [← hR]
    exact hg
  have hs' : visits g (d+2) 1 Finset.univ ∅ η = visits g (d+1) 1 Finset.univ ∅ η :=
    (hV g).2.symm.trans (hs.trans (hV g).1)
  have hc (w) (hw : w ∈ walkSet ω g (d+1) 1 Finset.univ) (j) :
      ω (edgeAt j w) = η (edgeAt j w) :=
    he (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩)))
  have hl := (cutEndpoints i 1 (.inl rfl)).1
  have hr := (cutEndpoints i (colorStep i) (.inr rfl)).1
  constructor <;> apply (Nat.add_right_cancel (m := 1))
  · rw [(stoppedCuts hg hs).1, (stoppedCuts hg' hs').1,
      ← walkSet_card _ _ _ hl, ← walkSet_card _ _ _ hl]
    exact congrArg Finset.card (walkSet_local_same fun w hw =>
      hc w (walkSet_mono_colors (Finset.subset_univ _) hw))
  · rw [(stoppedCuts hg hs).2, (stoppedCuts hg' hs').2,
      ← walkSet_card _ _ _ hr, ← walkSet_card _ _ _ hr]
    exact congrArg Finset.card (walkSet_local_same fun w hw =>
      hc w (mem_walkSet.mpr (.inr ⟨i,Finset.mem_univ _,hg,by simpa using hw⟩)))

end
end SantaClaus
