import SantaClaus.Hardness.CliqueChecks
import SantaClaus.Hardness.BooleanConstraints
import SantaClaus.Hardness.Equality
import Algorithms.SC.Sources

/-! Pure source constructions and their local support budgets. -/
noncomputable section
namespace SantaClaus

open scoped Classical

def checkIndices (cs : List TruthCheck) (t : ℕ) (i : Fin t) : Finset (Fin cs.length) :=
  blockIndices cs.length t i

def groupedChecks (cs : List TruthCheck) (t : ℕ) : LocalChecks CheckName t where
  support i := (checkIndices cs t i).biUnion fun j =>
    let c := cs.get j
    {c.left, c.right, c.result}
  accept i a := ∀ j ∈ checkIndices cs t i, (cs.get j).holds a
  locality := by
    intro i a b hab
    have same (j : Fin cs.length) (hj : j ∈ checkIndices cs t i) :
        (cs.get j).holds a ↔ (cs.get j).holds b := by
      have he (x : CheckName) (h : x ∈ ({(cs.get j).left, (cs.get j).right,
          (cs.get j).result} : Finset CheckName)) : a x = b x :=
        hab x (Finset.mem_biUnion.mpr ⟨j, hj, h⟩)
      unfold TruthCheck.holds
      rw [he (cs.get j).left (by simp), he (cs.get j).right (by simp),
        he (cs.get j).result (by simp)]
    exact ⟨fun h j hj => (same j hj).mp (h j hj), fun h j hj => (same j hj).mpr (h j hj)⟩

-- uses: blockIndices_card
theorem checkIndices_card (cs : List TruthCheck) (t : ℕ) (i : Fin t) :
    (checkIndices cs t i).card ≤ cs.length / t + 1 := by
  exact blockIndices_card cs.length t i

-- uses:
theorem groupedChecks_iff (cs : List TruthCheck) {t : ℕ} (ht : 1 ≤ t) :
    (groupedChecks cs t).sat ↔ ∃ a, checkList cs a := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    intro c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    let i : Fin t := ⟨j.val % t, Nat.mod_lt _ ht⟩
    exact h i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · rintro ⟨a, h⟩
    exact ⟨a, fun _ j _ => h _ (List.get_mem cs j)⟩

-- uses: checkIndices_card satChecks_length
theorem satGroup_support (s : SATInput) {t H : ℕ} (ht : 1 ≤ t)
    (htN : t ≤ satSize s) (hbudget : 24 * satSize s ≤ H*t) (i : Fin t) :
    2 * ((groupedChecks (satChecks s) t).support i).card ≤ H := by
  let cs := satChecks s
  let vars (j : Fin cs.length) : Finset CheckName :=
    {(cs.get j).left, (cs.get j).right, (cs.get j).result}
  have hvars (j : Fin cs.length) : (vars j).card ≤ 3 := by
    unfold vars
    apply (Finset.card_insert_le ..).trans
    have h := Finset.card_insert_le (cs.get j).right ({(cs.get j).result} : Finset CheckName)
    rw [Finset.card_singleton] at h
    omega
  have hcard := Finset.card_biUnion_le_card_mul (checkIndices cs t i) vars 3
    (fun j _ => hvars j)
  have hlen : cs.length ≤ 2 * satSize s + 1 := satChecks_length s
  have hd := Nat.div_mul_le_self cs.length t
  apply le_trans (Nat.mul_le_mul_left 2 hcard)
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right 3 (checkIndices_card cs t i)))
  apply Nat.le_of_mul_le_mul_right (c := t) _ ht
  rw [show 2 * ((cs.length/t + 1)*3) * t = 6 * (cs.length/t * t + t) by ring]
  omega

/-- A finite local instance either has an empty list, or every enumeration
of its ports and choices yields an equivalent, valid equality instance. -/
def LocalGapCorrect {V : Type} {t : ℕ} (F : LocalChecks V t) (H : ℕ) (P : Prop) : Prop :=
    ((∃ i, IsEmpty (F.Choice i)) ∧ ¬P) ∨
      ((∀ i, Nonempty (F.Choice i)) ∧
        ∀ (choices : ∀ i, F.Choice i ≃ Fin (Fintype.card (F.Choice i)))
          (ports : ∀ i, F.Port i ≃ Fin (Fintype.card (F.Port i))),
          let x := F.gap choices ports H
          GapValid x ∧ x.K = t ∧ x.H = H ∧ x.d = 3 ∧ (gapYes x ↔ P))

-- uses: LocalChecks.of_sat LocalChecks.valid LocalChecks.gapYes_iff
theorem localGapCorrect {V : Type} {t H : ℕ} (F : LocalChecks V t) {P : Prop}
    (ht : 1 ≤ t) (hH : 1 ≤ H) (hs : ∀ i, 2*(F.support i).card ≤ H)
    (he : F.sat ↔ P) : LocalGapCorrect F H P := by
  by_cases h : ∀ i, Nonempty (F.Choice i)
  · exact Or.inr ⟨h, fun choices ports =>
      ⟨F.valid choices ports ht hH hs h, rfl, rfl, rfl, (F.gapYes_iff choices ports H).trans he⟩⟩
  · have hh := not_forall.mp h
    obtain ⟨i, hi⟩ := hh
    refine Or.inl ⟨⟨i, ⟨fun x => hi ⟨x⟩⟩⟩, ?_⟩
    intro hp
    obtain ⟨a, _⟩ := F.of_sat (he.mpr hp)
    exact hi ⟨a i⟩

/-- The grouped SAT instance permits any enumeration of the local assignments
and the ports. The early rejection case identifies a group with no assignment. -/
-- uses: groupedChecks_iff satChecks_iff satGroup_support localGapCorrect
theorem satGroupedGap (s : SATInput) {t H : ℕ} (ht : 1 ≤ t)
    (htN : t ≤ satSize s) (hbudget : 24 * satSize s ≤ H*t) :
    LocalGapCorrect (groupedChecks (satChecks s) t) H (satYes s) := by
  have hH : 1 ≤ H := by
    by_contra! h
    have he : H = 0 := by omega
    rw [he, zero_mul] at hbudget
    omega
  exact localGapCorrect _ ht hH (satGroup_support s ht htN hbudget)
    ((groupedChecks_iff _ ht).trans (satChecks_iff s))

-- uses:
theorem vertexLabels_budget {k V t H : ℕ} (ht : 1 ≤ t) (hV : 1 ≤ V)
    (hb : 8 * ((k : ℝ) * lg (2*V) / t) ≤ H) : 8*k*V.size ≤ H*t := by
  have hs : 0 < V.size := Nat.size_pos.mpr hV
  have hpow : 2^V.size ≤ 2*V := by
    have hp : 2^(V.size-1) ≤ V := by
      by_contra! h
      have := Nat.size_le.mpr h
      omega
    calc
      _ = 2 * 2^(V.size-1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have hpow' : (2 : ℝ)^(V.size : ℝ) ≤ 2 * V := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  have hlen : (V.size : ℝ) ≤ lg (2*V) :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr hpow'
  have ht' : (0 : ℝ) < t := by positivity
  rw [← mul_div_assoc, div_le_iff₀ ht'] at hb
  have hscale := mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 8*(k : ℝ))
  rw [← mul_assoc] at hb
  exact_mod_cast hscale.trans hb

-- uses: vertexLabels_budget blockPair_count CliqueRules.groups_size CliqueRules.groups_iff localGapCorrect ordinaryRules_iff
theorem cliqueGroupedGap (g : CliqueInput) {t H : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ g.k) (hk : g.k ≤ g.V) (hH : 1 ≤ H)
    (hb : 8 * ((Source.clique g).x / t) ≤ H)
    (order : Fin (Fintype.card (BlockPair t)) ≃ BlockPair t) :
    1 ≤ Fintype.card (BlockPair t) ∧ Fintype.card (BlockPair t) ≤ t^2 ∧
    LocalGapCorrect ((ordinaryRules g).groups order) H (IsCliqueYes g) := by
  have hv : 1 ≤ g.V := (ht.trans htk).trans hk
  have hb' := vertexLabels_budget (k := g.k) (H := H) ht hv (by
    simpa only [Source.x, Source.k, Source.V, max_eq_right hv] using hb)
  obtain ⟨h₁, h₂⟩ := blockPair_count ht
  exact ⟨h₁, h₂, localGapCorrect _ h₁ hH
    ((ordinaryRules g).groups_size order ht htk hb')
    (((ordinaryRules g).groups_iff order ht).trans (ordinaryRules_iff g))⟩

-- uses: vertexLabels_budget blockPair_count CliqueRules.groups_size CliqueRules.groups_iff localGapCorrect rowRules_iff
theorem gridGroupedGap (k : ℕ) (e : Fin (k*k) → Fin (k*k) → Bool) {t H : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hH : 1 ≤ H)
    (hb : 8 * ((Source.grid k e).x / t) ≤ H)
    (order : Fin (Fintype.card (BlockPair t)) ≃ BlockPair t) :
    1 ≤ Fintype.card (BlockPair t) ∧ Fintype.card (BlockPair t) ≤ t^2 ∧
    LocalGapCorrect ((rowRules k e).groups order) H (Source.grid k e).yes := by
  have hv : 1 ≤ k*k := Nat.mul_pos (ht.trans htk) (ht.trans htk)
  have hb' := vertexLabels_budget (k := k) (H := H) ht hv hb
  obtain ⟨h₁, h₂⟩ := blockPair_count ht
  exact ⟨h₁, h₂, localGapCorrect _ h₁ hH
    ((rowRules k e).groups_size order ht htk hb')
    (((rowRules k e).groups_iff order ht).trans (rowRules_iff k e))⟩

end SantaClaus
