import SantaClaus.Gap.WireRoute

/-! Each auxiliary word has one bit for every potential incidence.
Both ends read the bit of the endpoint of smaller address. -/
noncomputable section
namespace SantaClaus.ListData

variable (r : ListData)

def bitsPerAux := r.q * r.blockSize
def address (i a : ℕ) := i * r.blockSize + r.slot i a
def key (i a : ℕ) := min (r.address i a) (r.address (r.otherList i a) (r.otherPort i a))

def mark (i j s : ℕ) (P : ℕ → Prop) : Prop :=
  i < r.K ∧ ∃ a < r.width i, r.aux i a = j ∧ r.slot i a = s ∧ P a

def sourceMark (i j s k : ℕ) := r.mark i j s (fun a => r.bit i k a = true)

def copyMark (i j s k : ℕ) := r.mark i j s (fun a => k.testBit (r.key i a) = true)

def Consistent (f : ℕ → ℕ) : Prop :=
  ∀ i < r.K, ∀ a < r.width i,
    r.bit i (f i) a = r.bit (r.otherList i a) (f (r.otherList i a)) (r.otherPort i a)

def Match (f g : ℕ → ℕ) : Prop :=
  ∀ i < r.q, ∀ j < r.q, ∀ s < r.blockSize,
    r.sourceMark i j s (f i) ↔ r.copyMark i j s (g j)

variable {r}
namespace ValidWires

private theorem representBits (m : ℕ) (P : ℕ → Prop) :
    ∃ n < 2^m, ∀ k < m, n.testBit k = true ↔ P k := by
  classical
  let f : Fin m → Fin 2 := fun k => if P k then 1 else 0
  let n := finFunctionFinEquiv f
  refine ⟨n.val,n.isLt,fun k hk => ?_⟩
  have eq : n.val / 2^k % 2 = (f ⟨k,hk⟩).val :=
    congrArg (fun t : Fin m → Fin 2 => (t ⟨k,hk⟩).val)
      (finFunctionFinEquiv.symm_apply_apply f)
  rw [Nat.testBit_eq_decide_div_mod_eq,eq]
  by_cases hp : P k <;> simp [f,hp]

variable (h : r.ValidWires) {i a : ℕ}

include h

theorem ltq (hi : i < r.K) : i < r.q := by
  exact hi.trans_le (paddedBounds h.positive).1

theorem auxLt (i a : ℕ) : r.aux i a < r.q := by
  exact Nat.mod_lt _ h.qpos

theorem addrLt (hi : i < r.K) (ha : a < r.width i) : r.address i a < r.bitsPerAux := by
  have he := Nat.mul_le_mul_right r.blockSize (show i+1 ≤ r.q from h.ltq hi)
  rw [Nat.succ_mul] at he
  exact (Nat.add_lt_add_left (h.slotBound hi ha) (i*r.blockSize)).trans_le he

theorem keyBack (hi : i < r.K) (ha : a < r.width i) :
    r.key (r.otherList i a) (r.otherPort i a) = r.key i a := by
  simp only [key,h.backList i hi a ha,h.backPort i hi a ha,min_comm]

private theorem label (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ j, g j < 2^r.bitsPerAux) ∧
      ∀ i < r.K, ∀ a < r.width i,
        ((g (r.aux i a)).testBit (r.address i a) = true ↔ r.bit i (f i) a = true) := by
  let P (j n : ℕ) := ∃ i < r.K, ∃ a < r.width i,
    r.aux i a = j ∧ r.address i a = n ∧ r.bit i (f i) a = true
  choose g hg hu using fun j => representBits r.bitsPerAux (P j)
  refine ⟨g,hg,fun i hi a ha => ?_⟩
  rw [hu _ _ (h.addrLt hi ha)]
  refine ⟨?_,fun hb => ⟨i,hi,a,ha,rfl,rfl,hb⟩⟩
  rintro ⟨l,hl,b,hb,hj,he,hbit⟩
  have hi' : l = i := by
    unfold address at he
    have ba := h.slotBound hi ha
    have bb := h.slotBound hl hb
    rcases lt_trichotomy l i with ht|ht|ht
    · have hn := Nat.mul_le_mul_right r.blockSize (show l+1 ≤ i from ht)
      rw [Nat.succ_mul] at hn
      omega
    · exact ht
    · have hn := Nat.mul_le_mul_right r.blockSize (show i+1 ≤ l from ht)
      rw [Nat.succ_mul] at hn
      omega
  subst l
  have he' := h.unique hi hb ha hj (Nat.add_left_cancel he)
  rwa [he'] at hbit

private theorem match_iff (f g : ℕ → ℕ) :
    r.Match f g ↔ ∀ i < r.K, ∀ a < r.width i,
      (r.bit i (f i) a = true ↔ (g (r.aux i a)).testBit (r.key i a) = true) := by
  constructor
  · intro hm i hi a ha
    have hc := hm i (h.ltq hi) _ (h.auxLt i a) _ (h.slotBound hi ha)
    constructor
    · intro hb
      obtain ⟨_,b,hb',hj,hs,hk⟩ := hc.mp ⟨hi,a,ha,rfl,rfl,hb⟩
      have := h.unique hi hb' ha hj hs
      rwa [this] at hk
    · intro hk
      obtain ⟨_,b,hb,hj,hs,hbit⟩ := hc.mpr ⟨hi,a,ha,rfl,rfl,hk⟩
      have := h.unique hi hb ha hj hs
      rwa [this] at hbit
  · intro hm i _ j _ s _
    constructor
    · rintro ⟨hi,a,ha,rfl,rfl,hb⟩
      exact ⟨hi,a,ha,rfl,rfl,(hm i hi a ha).mp hb⟩
    · rintro ⟨hi,a,ha,rfl,rfl,hb⟩
      exact ⟨hi,a,ha,rfl,rfl,(hm i hi a ha).mpr hb⟩

theorem consistent_iff (f : ℕ → ℕ) :
    r.Consistent f ↔ ∃ g : ℕ → ℕ, (∀ j < r.q, g j < 2^r.bitsPerAux) ∧ r.Match f g := by
  constructor
  · intro hc
    obtain ⟨g,hg,hs⟩ := h.label f
    refine ⟨g,fun j _ => hg j,(h.match_iff f g).mpr ?_⟩
    intro i hi a ha
    unfold key
    rcases le_total (r.address i a) (r.address (r.otherList i a) (r.otherPort i a)) with he|he
    · rw [min_eq_left he]; exact (hs i hi a ha).symm
    · rw [min_eq_right he,hc i hi a ha,← h.auxBack hi ha]
      exact (hs _ (h.list i hi a ha) _ (h.port i hi a ha)).symm
  · rintro ⟨g,_,hm⟩ i hi a ha
    have he := (h.match_iff f g).mp hm
    have he' := he _ (h.list i hi a ha) _ (h.port i hi a ha)
    rw [h.auxBack hi ha,h.keyBack hi ha] at he'
    exact Bool.eq_iff_iff.mpr ((he i hi a ha).trans he'.symm)

end ValidWires

theorem Fits.equality_iff {x : GapSource} (h : r.Fits x) (hd : x.d = 3) :
    gapYes x ↔ ∃ f : ℕ → ℕ, (∀ i < r.K, f i < r.count i) ∧ r.Consistent f := by
  have transfer (u : ∀ i, Fin (x.count i)) (f : ℕ → ℕ) (hf : ∀ i : Fin x.K, f i = u i) :
      r.Consistent f ↔ ∀ z : Σ i, Fin (x.width i), x.entry z.1 (u z.1) z.2 =
        x.entry (x.mate z).1 (u (x.mate z).1) (x.mate z).2 := by
    have he (i : Fin x.K) (a : Fin (x.width i)) :
        (r.bit i (f i) a = r.bit (r.otherList i a) (f (r.otherList i a)) (r.otherPort i a)) ↔
        x.entry i (u i) a = x.entry (x.mate ⟨i,a⟩).1 (u (x.mate ⟨i,a⟩).1)
          (x.mate ⟨i,a⟩).2 := by
      rw [h.otherList,h.otherPort,hf,hf,h.bit,h.bit]
    constructor
    · rintro hc ⟨i,a⟩
      exact (he i a).mp (hc i (by rw [h.lists]; exact i.isLt) a (by rw [h.width]; exact a.isLt))
    · intro hc i hi a ha
      let j : Fin x.K := ⟨i,by rwa [h.lists] at hi⟩
      let b : Fin (x.width j) := ⟨a,by rw [← h.width]; exact ha⟩
      exact (he j b).mpr (hc ⟨j,b⟩)
  simp only [gapYes,hd,if_true]
  constructor
  · rintro ⟨u,hu⟩
    let f (i : ℕ) := if h : i < x.K then (u ⟨i,h⟩).val else 0
    have hf (i : Fin x.K) : f i = (u i).val := dif_pos i.isLt
    refine ⟨f,?_,(transfer u f hf).mpr hu⟩
    intro i hi
    let j : Fin x.K := ⟨i,by rwa [h.lists] at hi⟩
    change f j < r.count j
    rw [hf,h.count]
    exact (u j).isLt
  · rintro ⟨f,hf,hc⟩
    let u (i : Fin x.K) : Fin (x.count i) :=
      ⟨f i,by rw [← h.count]; exact hf i (by rw [h.lists]; exact i.isLt)⟩
    exact ⟨u,(transfer u f (fun _ => rfl)).mp hc⟩

end SantaClaus.ListData
