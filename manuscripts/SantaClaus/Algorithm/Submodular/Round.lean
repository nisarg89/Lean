import SantaClaus.Algorithm.Submodular.Exchange
import SantaClaus.Algorithm.Submodular.Slots
import SantaClaus.Algorithm.AugmentWords
import SantaClaus.Algorithm.ReleaseWords
import SantaClaus.Algorithm.RoundInvariant
import SantaClaus.Algorithm.ExchangeDeadline
import Algorithms.SC.Scale

/-! Augmentation or exchange preserves the new utility floor. -/
noncomputable section
namespace SantaClaus.Submodular

theorem roundFloor_gt (s : SMExchangeInput) (t : ℕ)
    (ht : 0 < t) (hmax : t ≤ 4 * roundsLog s.projection.I.n) :
    s.delta < roundFloor s t :=
  roundFloor_gt_bound s t ht hmax

-- uses: progress_exchange
theorem exchangeRound_progress {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (h : RoundInput s old t) (e : SMExchange s) (a : RoundOutput s (t + 1))
    (hsmall : Augment.Owners old ∪ e.active ⊆ Augment.Owners a.small)
    (hbig : Augment.Owners s.projection.M \ e.active ⊆ Augment.Owners a.big)
    (hoptional : s.nu - (e.active ∩ s.projection.R).card ≤
      2 * ((Augment.Owners a.big ∩ s.projection.R) \ e.active).card) :
    4 * a.uncovered.card ≤ 3 * s.projection.R.card := by
  classical
  let switched := e.active ∩ s.projection.R
  let matched := (Augment.Owners a.big ∩ s.projection.R) \ e.active
  have huncovered (i : Agent s) (hi : i ∈ a.uncovered) :
      i ∉ Augment.Owners a.big ∧ i ∉ Augment.Owners a.small := by
    simpa [RoundOutput.uncovered] using hi
  have huR : a.uncovered ⊆ s.projection.R := by
    intro i hi
    obtain ⟨hnotBig, hnotSmall⟩ := huncovered i hi
    rw [h.uncovered, Finset.mem_compl, Finset.mem_union]
    rintro (hPreviouslyBig | hPreviouslySmall)
    · by_cases hActive : i ∈ e.active
      · exact hnotSmall (hsmall (Finset.mem_union.mpr (Or.inr hActive)))
      · exact hnotBig (hbig (Finset.mem_sdiff.mpr ⟨hPreviouslyBig, hActive⟩))
    · exact hnotSmall (hsmall (Finset.mem_union.mpr (Or.inl hPreviouslySmall)))
  have hswR : switched ⊆ s.projection.R := Finset.inter_subset_right
  have hmR : matched ⊆ s.projection.R := Finset.sdiff_subset.trans Finset.inter_subset_right
  have hsm : Disjoint switched matched := Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).1
  have hum : Disjoint a.uncovered (switched ∪ matched) := by
    apply Finset.disjoint_left.mpr
    intro i hi hm
    obtain ⟨hB, hS⟩ := huncovered i hi
    rcases Finset.mem_union.mp hm with hs | hb
    · exact hS (hsmall (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hs).1)))
    · exact hB (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).1
  apply progress_exchange (switched := switched.card) (matched := matched.card)
  · have hbound : (s.projection.R.card + 1) / 2 - switched.card ≤ 2 * matched.card := hoptional
    omega
  · calc
      _ = (a.uncovered ∪ (switched ∪ matched)).card := by
        rw [Finset.card_union_of_disjoint hum, Finset.card_union_of_disjoint hsm]
        omega
      _ ≤ _ := Finset.card_le_card (Finset.union_subset huR (Finset.union_subset hswR hmR))

-- uses: Release.rest_iff SMValuation.deletion_loss
theorem augmentation_rest_loss {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (h : RoundInput s old t) (A : Alloc s.projection.I) (i : Agent s)
    (hi : i ∉ Release.drop old A) :
    s.valuation i (goodsOf old i) - s.valuation i (goodsOf (Release.rest old A) i) ≤ s.delta := by
  classical
  let lost := Release.lost old A i
  have hsub : lost ⊆ goodsOf old i := by
    intro g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hg).2).1⟩
  have hrest : goodsOf old i \ lost = goodsOf (Release.rest old A) i := by
    ext g
    by_cases hg : old g = some i <;> by_cases ha : A g = none <;>
      simp [goodsOf, lost, Release.lost, Release.rest_iff, hg, ha, hi]
  have hcount : lost.card ≤ 1 := by
    have hnot : ¬2 ≤ lost.card := fun hcard => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩)
    omega
  have hbound : ∑ g ∈ lost, s.valuation i {g} ≤ s.delta := by
    calc
      _ ≤ ∑ _g ∈ lost, s.delta := by
        apply Finset.sum_le_sum
        intro g hg
        have hold : old g = some i := ((Finset.mem_filter.mp hg).2).1
        have hsmall := (Finset.mem_filter.mp (h.small i g hold)).2.2
        change ((s.raw i).capAt s.target s.target_pos) {g} ≤ s.delta
        rw [← s.singleton]
        exact hsmall.le
      _ = (lost.card : ℚ) * s.delta := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_of_le_one_left (by unfold SMExchangeInput.delta; positivity)
        (by exact_mod_cast hcount)
  have hloss := (s.valuation i).deletion_loss (goodsOf old i) lost
  rw [hrest, Finset.inter_eq_right.mpr hsub] at hloss
  exact hloss.trans hbound

-- uses: Release.rest_iff
theorem augmentation_rest_disjoint {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (h : RoundInput s old t) {A : Alloc s.projection.I} (ha : Augment.Success s.projection A) :
    Disjoint (Augment.Owners A) (Augment.Owners (Release.rest old A)) := by
  apply Finset.disjoint_left.mpr
  intro i hA hi
  obtain ⟨g, hg⟩ := (Augment.mem _ _).mp hi
  have hOld : i ∈ Augment.Owners old := (Augment.mem _ _).mpr ⟨g, (Release.rest_iff i g).mp hg |>.1⟩
  rcases Finset.mem_union.mp (ha.starts hA) with hBig | hR
  · exact Finset.disjoint_left.mp h.disjoint hBig hOld
  · rw [h.uncovered, Finset.mem_compl, Finset.mem_union] at hR
    exact hR (Or.inr hOld)

private theorem legacyRound_for_count {s : SMExchangeInput} {old : Alloc s.projection.I}
    {t : ℕ} (h : RoundInput s old t) :
    SantaClaus.Round s.projection old (lossSC s.projection.I.n s.projection.h) := by
  refine ⟨h.outside, ?_, h.disjoint, h.uncovered, ?_⟩
  · intro i g hg
    exact (Finset.mem_filter.mp (h.small i g hg)).2.2
  · intro i _
    have hG := loss_pos_exchange s
    have hκ := kappa_pos s
    have hg : 0 < lossSC s.projection.I.n s.projection.h := by exact_mod_cast hG
    have hG' : (1 : ℚ) ≤ lossSC s.projection.I.n s.projection.h := by exact_mod_cast hg
    have hκ' : (1 : ℚ) ≤ s.kappa := by exact_mod_cast congestion_pos s.projection.I.n s.projection.h
    refine ⟨hg, ?_⟩
    have hf : SantaClaus.roundFloor s.projection.I.n s.projection.h
        (lossSC s.projection.I.n s.projection.h) ≤ 0 := by
      unfold SantaClaus.roundFloor
      rw [div_self hG.ne', sub_nonpos]
      change (1 : ℚ) / (128 * (s.kappa : ℚ) * ↑(lossSC s.projection.I.n s.projection.h)) ≤ 1
      apply (div_le_one (by positivity)).mpr
      nlinarith only [hG', hκ', mul_nonneg
        (show (0 : ℚ) ≤ (s.kappa : ℚ) - 1 by linarith)
        (show (0 : ℚ) ≤ (lossSC s.projection.I.n s.projection.h : ℚ) - 1 by linarith)]
    refine hf.trans (Finset.sum_nonneg fun g _ => ?_)
    split
    · exact s.projection.I.nonneg _ _
    · exact le_rfl

-- uses: augmentation_rest_loss roundFloor_for_augmentation
def augmentationOutput {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (h : RoundInput s old t) {A : Alloc s.projection.I} (ha : Augment.Success s.projection A) :
    RoundOutput s (t + 1) where
  big := A
  small := Release.rest old A
  single := ha.single
  bigVal := ha.big
  outside := fun i g hg => ((Release.rest_iff i g).mp hg).2.1
  smallVal := fun i g hg => h.small i g ((Release.rest_iff i g).mp hg).1
  disjoint := augmentation_rest_disjoint h ha
  value := by
    intro i hi
    obtain ⟨g, hg⟩ := (Augment.mem _ _).mp hi
    obtain ⟨hOld, _, hNotDrop⟩ := (Release.rest_iff i g).mp hg
    have hOwner := (Augment.mem _ _).mpr ⟨g, hOld⟩
    obtain ⟨ht, hvalue⟩ := h.value i hOwner
    have hloss := augmentation_rest_loss h A i hNotDrop
    exact (roundFloor_for_augmentation s ht hvalue).trans (by linarith)

-- uses: Release.losses progress_augment roundFloor_gt
theorem augmentationOutput_progress {s : SMExchangeInput} {old : Alloc s.projection.I} {t : ℕ}
    (h : RoundInput s old t) {A : Alloc s.projection.I} (ha : Augment.Success s.projection A)
    (ht : t + 1 ≤ 4 * roundsLog s.projection.I.n) :
    4 * (augmentationOutput h ha).uncovered.card ≤ 3 * s.projection.R.card := by
  classical
  let S := Release.rest old A
  let next := (augmentationOutput h ha).uncovered
  have hKeep : Augment.Owners old ⊆ Augment.Owners S ∪ Release.drop old A := by
    intro i hi
    by_cases hd : i ∈ Release.drop old A
    · exact Finset.mem_union.mpr (Or.inr hd)
    suffices hs : i ∈ Augment.Owners S by exact Finset.mem_union.mpr (Or.inl hs)
    by_contra hnone
    have hEmpty : goodsOf S i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g hg
      exact hnone ((Augment.mem _ _).mpr ⟨g, (Finset.mem_filter.mp hg).2⟩)
    have hzero : s.valuation i (goodsOf S i) = 0 := hEmpty ▸ (s.valuation i).empty
    have ⟨hOldT, hOld⟩ := h.value i hi
    have hLoss := augmentation_rest_loss h A i hd
    have hNew := roundFloor_for_augmentation s hOldT hOld
    have hPositive := (delta_pos s).trans (roundFloor_gt _ _ (Nat.succ_pos _) ht)
    change s.valuation i (goodsOf old i) - s.valuation i (goodsOf S i) ≤ s.delta at hLoss
    linarith
  have hRest := (Finset.card_le_card hKeep).trans (Finset.card_union_le _ _)
  have hDisjoint : Disjoint (Augment.Owners A) (Augment.Owners S) :=
    augmentation_rest_disjoint h ha
  have hNextCount : (Augment.Owners A).card + (Augment.Owners S).card + next.card =
      s.projection.I.n := by
    rw [← Finset.card_union_of_disjoint hDisjoint]
    change (Augment.Owners A ∪ Augment.Owners S).card +
      (Augment.Owners A ∪ Augment.Owners S)ᶜ.card = s.projection.I.n
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hLegacy := legacyRound_for_count h
  have hBefore := hLegacy.count
  have hAug := ha.count
  change 4 * next.card ≤ 3 * s.projection.R.card
  exact progress_augment (Release.losses hLegacy ha) (by omega)

def roundReply {s : SMExchangeInput} {t : ℕ} : Option (RoundOutput s t) → Word
  | none => pack [[false]]
  | some a => pack [[true], a.word]

-- uses: Augment.solve Release.rest_read Release.pack_read
theorem augmentationWords {α : Type} {enc : α → Word} {s : α → SMExchangeInput}
    {old : ∀ x, Alloc (s x).projection.I} {t : α → ℕ}
    (hs : ExchangeTree.Writer.Source enc (fun x => (s x).projection))
    (hold : ExchangeTree.Writer.W enc (fun x => out (s x).projection.I (old x)))
    (h : ∀ x, RoundInput (s x) (old x) (t x))
    (ht : ∀ x, t x + 1 ≤ 4 * roundsLog (s x).projection.I.n) :
    ∃ a : ∀ x, Option (RoundOutput (s x) (t x + 1)),
      ExchangeTree.Writer.W enc (fun x => roundReply (a x)) ∧
      (∀ x, a x = none → (s x).augmentationFails) ∧
      (∀ x o, a x = some o → 4 * o.uncovered.card ≤ 3 * (s x).projection.R.card) := by
  classical
  obtain ⟨ok, A, hok, hA, hSuccess, hFree⟩ := Augment.solve hs
  let a (x : α) : Option (RoundOutput (s x) (t x + 1)) :=
    if hy : ok x then some (augmentationOutput (h x) (hSuccess x hy)) else none
  have hRest := Release.rest_read hs.agents hs.goods hA hold
  have hWord := Release.pack_read hs.agents hs.goods hA hRest
  have hon : ExchangeTree.Writer.W enc (fun _ => [true]) :=
    ⟨_, Complexity.constFn_mem_FP [true], fun _ => rfl⟩
  have hoff : ExchangeTree.Writer.W enc (fun _ => pack [[false]]) :=
    ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  refine ⟨a, ?_, ?_, ?_⟩
  · refine (ForestWords.choice hok (hon.pair hWord) hoff).congr fun x => ?_
    by_cases hx : ok x <;> simp [a, hx, roundReply, RoundOutput.word, RoundOutput.uncovered,
      augmentationOutput]
  · intro x hx hFreeX
    have hy := hFree x hFreeX
    simp [a, hy] at hx
  · intro x o hx
    by_cases hy : ok x
    · have he : augmentationOutput (h x) (hSuccess x hy) = o :=
        Option.some.inj (by simpa [a, hy] using hx)
      rw [← he]
      exact augmentationOutput_progress (h x) (hSuccess x hy) (ht x)
    · simp [a, hy] at hx

private structure RoundTask where
  p : SearchInput
  old : Alloc p.val.projection.I
  t : ℕ
  legal : RoundInput p.val old t
  rounds : t + 1 ≤ 4 * roundsLog p.val.projection.I.n

namespace RoundTask

open Complexity ExchangeTree.Writer

abbrev value (x : RoundTask) := x.p.val

def input (x : RoundTask) : Word :=
  pack [x.value.word, out x.value.projection.I x.old, natBits (x.t + 1)]

def inputScale : Scale RoundTask where
  bound x := ((stageScale x.value : ℝ) + 1) * ((x.value.bits : ℝ) + x.input.length + 1)
  one x := by
    apply one_le_mul_of_one_le_of_one_le
    · linarith [Nat.cast_nonneg (α := ℝ) (stageScale x.value)]
    · linarith [Nat.cast_nonneg (α := ℝ) x.value.bits, Nat.cast_nonneg (α := ℝ) x.input.length]

def padded (x : RoundTask) : Word := frame x.input ++ exchangeExpanded x.value.projection

private theorem pack_member_length {w : Word} {l : List Word} (hw : w ∈ l) :
    w.length ≤ (pack l).length := by
  induction l with
  | nil => exact (List.not_mem_nil hw).elim
  | cons a l ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [pack, frame]
    · have hh := ih hw
      change w.length ≤ (frame a ++ pack l).length
      simpa only [List.length_append] using hh.trans (Nat.le_add_left _ _)

private theorem input_length : inputScale.Small (fun x => x.input.length) := by
  apply inputScale.self.mono
  intro x
  have hLarge : (1 : ℝ) ≤ (stageScale x.value : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (stageScale x.value)]
  have hLength : (x.input.length : ℝ) ≤ (x.value.bits : ℝ) + x.input.length + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) x.value.bits]
  exact hLength.trans (le_mul_of_one_le_left (by positivity) hLarge)

private theorem expansion_bound (x : RoundTask) :
    (exchangeWeight x.value.projection + 1 : ℝ) ≤ inputScale.bound x := by
  rw [exchangeWeight_exact]
  have hB : bits x.value.projection.I ≤ x.input.length :=
    (pack_member_length (l := [encode x.value.projection.I, natBits x.value.projection.h]) (by simp)).trans
      ((pack_member_length (l := [request x.value.projection.I x.value.projection.h,
          out x.value.projection.I x.value.projection.M, setBitsSC x.value.projection.R]) (by simp [request])).trans
        ((pack_member_length (l := [exchangeBits x.value.projection, ratBits x.value.target]) (by simp [exchangeBits])).trans
          (pack_member_length (l := [x.value.word, out x.value.projection.I x.old, natBits (x.t + 1)]) (by simp [SMExchangeInput.word]))))
  have hn : (x.value.projection.I.n : ℝ) ^ x.value.projection.h ≤ (stageScale x.value : ℝ) + 1 := by
    rw [stageScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_succ]
    nlinarith only [mul_nonneg (show 0 ≤ (x.value.projection.I.n : ℝ) ^ x.value.projection.h by positivity)
      (Nat.cast_nonneg (α := ℝ) x.value.projection.I.m)]
  have hbit : (bits x.value.projection.I + 1 : ℝ) ≤ (x.value.bits : ℝ) + x.input.length + 1 := by
    have hh : (bits x.value.projection.I : ℝ) ≤ x.input.length := by exact_mod_cast hB
    linarith [Nat.cast_nonneg (α := ℝ) x.value.bits]
  exact mul_le_mul hn hbit (by positivity) (by positivity)

-- uses: Scale.Call.retain exchange_expansion
private theorem padding : inputScale.Call input padded := by
  let rd (w : Word) := fieldAt (fieldAt w 0) 0
  have hRead : rd ∈ FP := fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 0)) (UnaryFn.const 0)
  have hExtract : inputScale.Call input (fun x => exchangeBits x.value.projection) :=
    inputScale.fp input_length hRead (fun x => by simp [rd, input, SMExchangeInput.word, fieldAt_pack])
  obtain ⟨M, C, d, hM⟩ := exchange_expansion
  have hExp : inputScale.Call (fun x => exchangeBits x.value.projection)
      (fun x => exchangeExpanded x.value.projection) := by
    refine ⟨M, _, ⟨C, d, fun x => ?_⟩, fun x => hM x.value.projection⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (expansion_bound x) _) (by positivity)
  exact (hExtract.trans hExp).retain input_length

private theorem read_input : ExchangeTree.Writer.W padded input :=
  ⟨frameBody, frameBody_fp, fun x => (frame_split x.input _).1⟩

private theorem read_projection : ExchangeTree.Writer.Source padded (fun x => x.value.projection) := by
  refine ⟨frameRest, frameRest_fp, fun x => ?_⟩
  exact (frame_split x.input (exchangeExpanded x.value.projection)).2

private theorem read_old : ExchangeTree.Writer.W padded (fun x => out x.value.projection.I x.old) :=
  (read_input.field (N.const 1)).congr (fun x => by simp [input, fieldAt_pack])

private theorem read_value : ExchangeTree.Writer.W padded (fun x => x.value.word) :=
  (read_input.field (N.const 0)).congr (fun x => by simp [input, fieldAt_pack])

-- uses: augmentationWords
theorem select :
    ∃ (a : ∀ x : RoundTask, Option (RoundOutput x.value (x.t + 1))) (M : Machine) (C d : ℕ),
      (∀ x, a x = none → x.value.augmentationFails) ∧
      (∀ x o, a x = some o → 4 * o.uncovered.card ≤ 3 * x.value.projection.R.card) ∧
      ∀ x, Runs M x.input
        (branchInput (a x).isSome
          (if (a x).isSome then roundReply (a x) else pack [x.input, x.value.word]))
        ((C : ℝ) * inputScale.bound x ^ d) := by
  obtain ⟨a, hA, hFailure, hProgress⟩ := augmentationWords read_projection read_old
    (fun x => x.legal) (fun x => x.rounds)
  have hTest : ExchangeTree.Writer.P padded (fun x => (a x).isSome = true) := by
    refine (hA.field (N.const 0)).bit.congr fun x => ?_
    cases a x <;> simp [roundReply, fieldAt_pack]
  have hf (b : Bool) : ExchangeTree.Writer.W padded (fun _ => [b]) := ⟨_, constFn_mem_FP _, fun _ => rfl⟩
  have hYes := (hf true).pair hA
  have hNo := (hf false).pair (read_input.pair read_value)
  have hFull : ExchangeTree.Writer.W padded (fun x => branchInput (a x).isSome
      (if (a x).isSome then roundReply (a x) else pack [x.input, x.value.word])) := by
    refine (ForestWords.choice hTest hYes hNo).congr fun x => ?_
    cases a x <;> simp [branchInput]
  obtain ⟨f, hf, h⟩ := hFull
  obtain ⟨M, C, d, hM⟩ := (padding.map hf h).time
  exact ⟨a, M, C, d, hFailure, hProgress, hM⟩

end RoundTask

namespace RoundTask

open Complexity ExchangeTree.Writer

def exchangeInput (x : RoundTask) : Word := pack [x.input, x.value.word]

def exchangeOutput (x : RoundTask) (e : Option (SMExchange x.value)) : Word :=
  pack [x.input, exchangeReply e]

def branchExchangeInput (x : RoundTask) : Option (SMExchange x.value) → Word
  | none => roundReply (none : Option (RoundOutput x.value (x.t + 1)))
  | some e => RoundReader.inputWord x.value x.old x.t e

theorem exchange_select :
    ∃ M : Machine, ∃ C d : ℕ, ∀ (x : RoundTask) (e : Option (SMExchange x.value)),
      Runs M (x.exchangeOutput e)
      (branchInput e.isSome (x.branchExchangeInput e))
      ((C : ℝ) * ((x.exchangeOutput e).length + 1 : ℝ) ^ d) := by
  let Domain := Σ x : RoundTask, Option (SMExchange x.value)
  let w (z : Domain) := z.1.exchangeOutput z.2
  have h := ExchangeTree.Writer.W.self w
  have hInput : ExchangeTree.Writer.W w (fun z => z.1.input) :=
    (h.field (N.const 0)).congr (fun z => by simp [w, exchangeOutput, fieldAt_pack])
  have hExchange : ExchangeTree.Writer.W w (fun z => exchangeReply z.2) :=
    (h.field (N.const 1)).congr (fun z => by simp [w, exchangeOutput, fieldAt_pack])
  have hTag : ExchangeTree.Writer.P w (fun z => z.2.isSome = true) := by
    refine (hExchange.field (N.const 0)).bit.congr fun z => ?_
    cases z.2 <;> simp [exchangeReply, fieldAt_pack]
  have hs := hInput.field (N.const 0)
  have hold := hInput.field (N.const 1)
  have hTime := hInput.field (N.const 2)
  have hData := hExchange.field (N.const 1)
  have hTrue : ExchangeTree.Writer.W w (fun _ => [true]) := ⟨_, constFn_mem_FP _, fun _ => rfl⟩
  have hFalse : ExchangeTree.Writer.W w (fun _ => branchInput false (pack [[false]])) :=
    ⟨_, constFn_mem_FP _, fun _ => rfl⟩
  have hYes := hTrue.pair (ForestWords.append (ForestWords.framed hs) (ForestWords.append
    (ForestWords.framed hold) (hTime.pair hData)))
  have hRead : ExchangeTree.Writer.W w (fun z => branchInput z.2.isSome (z.1.branchExchangeInput z.2)) := by
    refine (ForestWords.choice hTag hYes hFalse).congr fun z => ?_
    have hS : fieldAt z.1.input 0 = z.1.value.word := by simp [input, fieldAt_pack]
    have hO : fieldAt z.1.input 1 = out z.1.value.projection.I z.1.old := by simp [input, fieldAt_pack]
    have hT : fieldAt z.1.input 2 = natBits (z.1.t + 1) := by simp [input, fieldAt_pack]
    cases z.2 with
    | none => simp [branchInput, branchExchangeInput, roundReply]
    | some e =>
      have hE : fieldAt (exchangeReply (some e)) 1 = e.word := by simp [exchangeReply, fieldAt_pack]
      simp [hS, hO, hT, hE, branchInput, branchExchangeInput, RoundReader.inputWord, pack]
  obtain ⟨f, hf, he⟩ := hRead
  obtain ⟨M, C, d, hM⟩ := runs_of_fp hf
  refine ⟨M, C, d, fun x e => ?_⟩
  have hx := hM (w ⟨x, e⟩)
  rw [he ⟨x, e⟩] at hx
  exact hx

private theorem oracleTrace_length {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {input output : Word} {calls : List OracleCall} {step : ℕ}
    (h : OracleTrace P oracle M input output calls step) :
    output.length ≤ step := by
  induction h with
  | done => omega
  | ask _ _ _ ih => omega

theorem oracleRuns_length {P : OracleProgram} {oracle : WordOracle} {input output : Word}
    {calls : ℕ} {time : ℝ} (h : OracleRuns P oracle input output calls time) :
    (output.length : ℝ) ≤ time := by
  obtain ⟨_, steps, ht, _, hBound⟩ := h
  exact (by exact_mod_cast oracleTrace_length ht : (output.length : ℝ) ≤ steps).trans hBound

theorem stage_n (x : RoundTask) : x.value.projection.I.n ≤ stageScale x.value := by
  unfold stageScale
  exact (Nat.le_self_pow (by have h := x.value.projection.depth.1; omega) _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem stage_m (x : RoundTask) : x.value.projection.I.m ≤ stageScale x.value := by
  unfold stageScale
  have hn := x.value.projection.I.hn
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem real_stage_le (x : RoundTask) :
    ((stageScale x.value : ℝ) + 1) ≤ inputScale.bound x := by
  apply le_mul_of_one_le_right (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) x.value.bits, Nat.cast_nonneg (α := ℝ) x.input.length]

theorem scale_agents : inputScale.Small (fun x => x.value.projection.I.n) :=
  inputScale.self.mono fun x => (by exact_mod_cast (x.stage_n.trans (Nat.le_succ _)) : _ ≤
    (stageScale x.value : ℝ) + 1).trans (real_stage_le x)

theorem scale_goods : inputScale.Small (fun x => x.value.projection.I.m) :=
  inputScale.self.mono fun x => (by exact_mod_cast (x.stage_m.trans (Nat.le_succ _)) : _ ≤
    (stageScale x.value : ℝ) + 1).trans (real_stage_le x)

theorem scale_bits : inputScale.Small (fun x => x.value.bits) := by
  apply inputScale.self.mono
  intro x
  have hp : (1 : ℝ) ≤ (stageScale x.value : ℝ) + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hb : (x.value.bits : ℝ) ≤ (x.value.bits : ℝ) + x.input.length + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) x.input.length]
  exact hb.trans (le_mul_of_one_le_left (by positivity) hp)

theorem exchange_time_le (x : RoundTask) (C d : ℕ) :
    (C : ℝ) * ((stageScale x.value + 1 : ℕ) : ℝ) ^ d *
      ((x.value.bits + x.value.word.length + 1 : ℕ) : ℝ) ^ d ≤
      (C : ℝ) * inputScale.bound x ^ d := by
  have hw : x.value.word.length ≤ x.input.length :=
    pack_member_length (l := [x.value.word, out x.value.projection.I x.old, natBits (x.t + 1)]) (by simp)
  simp only [inputScale, Nat.cast_add, Nat.cast_one, mul_pow]
  rw [mul_assoc]
  gcongr

theorem exchange_queries_le (x : RoundTask) (C d : ℕ) :
    C * (stageScale x.value + 1) ^ d + 2 * x.value.projection.I.n * x.value.projection.I.m ≤
      (C + 2) * (stageScale x.value + 1) ^ (d + 2) := by
  let s := stageScale x.value + 1
  have hs : 1 ≤ s := by simp [s]
  have hn : x.value.projection.I.n ≤ s := x.stage_n.trans (Nat.le_succ _)
  have hm : x.value.projection.I.m ≤ s := x.stage_m.trans (Nat.le_succ _)
  have ha : C * s ^ d ≤ C * s ^ (d + 2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  have hb : 2 * x.value.projection.I.n * x.value.projection.I.m ≤ 2 * s ^ (d + 2) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hm).trans ?_
    rw [Nat.mul_assoc, ← pow_two]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hb

end RoundTask

namespace RoundTask

open Complexity

private def ExchangeRuns (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ x : RoundTask, x.value.augmentationFails →
    ∃ e : Option (SMExchange x.value),
      (e = none → smOpt x.value.rawInstance < x.value.target) ∧
      StageRuns P x.value.rawInstance x.value.word (exchangeReply e)
        (C * (stageScale x.value + 1) ^ d)
        ((C : ℝ) * ((stageScale x.value + 1 : ℕ) : ℝ) ^ d *
          ((x.value.bits + x.value.word.length + 1 : ℕ) : ℝ) ^ d)

private def SlotRuns (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ (x : RoundTask) (e : SMExchange x.value),
    ∃ a : RoundOutput x.value (x.t + 1),
      4 * a.uncovered.card ≤ 3 * x.value.projection.R.card ∧
      let w := x.branchExchangeInput (some e)
      StageRuns P x.value.rawInstance w a.word
        (2 * x.value.projection.I.n * x.value.projection.I.m)
        (wordBudget C d x.value.projection.I.n x.value.projection.I.m x.value.bits w.length)

-- uses: OracleProgram.retain OracleProgram.branch OracleProgram.seq
set_option maxHeartbeats 1800000 in
theorem conduct {Ex Slot : OracleProgram} {CE DE CS DS : ℕ}
    (hEx : ExchangeRuns Ex CE DE) (hSlot : SlotRuns Slot CS DS) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ x : RoundTask,
      ∃ a : Option (RoundOutput x.value (x.t + 1)),
        (a = none → smOpt x.value.rawInstance < x.value.target) ∧
        (∀ o, a = some o → 4 * o.uncovered.card ≤ 3 * x.value.projection.R.card) ∧
        StageRuns P x.value.rawInstance x.input (roundReply a) (C * (stageScale x.value + 1) ^ d)
          ((C : ℝ) * inputScale.bound x ^ d) := by
  obtain ⟨a, Aug, ca, da, hNoAug, hAugProgress, hAug⟩ := select
  obtain ⟨Dec, cd, dd, hDec⟩ := exchange_select
  obtain ⟨Ret, cr, dr, hRet⟩ := OracleProgram.retain Ex
  obtain ⟨Id, ci, di, hId⟩ := OracleProgram.implementPure (show (fun u : Word => u) ∈ FP from id_mem_FP)
  let tag (w : Word) := pack [[true], w]
  have hTagFp : tag ∈ FP := SlotWords.pairPack_fp (constFn_mem_FP [true]) id_mem_FP
  obtain ⟨Tag, ct, dt, hTag⟩ := OracleProgram.implementPure hTagFp
  obtain ⟨TagSlot, cs, ds, hTagSlot⟩ := OracleProgram.seq Slot Tag
  obtain ⟨Finish, cf, df, hFinish⟩ := OracleProgram.branch Dec TagSlot Id
  obtain ⟨ExPipe, cp, dp, hExPipe⟩ := OracleProgram.seq Ret Finish
  obtain ⟨P, cb, db, hP⟩ := OracleProgram.branch Aug Id ExPipe
  let scale := inputScale
  let tAug (x : RoundTask) := (ca : ℝ) * scale.bound x ^ da
  let tEx (x : RoundTask) := (CE : ℝ) * scale.bound x ^ DE
  let tRet (x : RoundTask) := (cr : ℝ) * (tEx x + x.input.length + x.value.word.length + 1) ^ dr
  let tDec (x : RoundTask) := (cd : ℝ) * (tRet x + 1) ^ dd
  let tSlot (x : RoundTask) := (CS : ℝ) *
    ((x.value.projection.I.n : ℝ) + x.value.projection.I.m + x.value.bits + tDec x + 1) ^ DS
  let tTag (x : RoundTask) := (ct : ℝ) * (tSlot x + 1) ^ dt
  let tId (x : RoundTask) := (ci : ℝ) * (tAug x + tDec x + 1) ^ di
  let tTagSlot (x : RoundTask) := (cs : ℝ) * (tSlot x + tTag x + 1) ^ ds
  let tFinish (x : RoundTask) := (cf : ℝ) * (tDec x + (tTagSlot x + tId x) + 1) ^ df
  let tPipe (x : RoundTask) := (cp : ℝ) * (tRet x + tFinish x + 1) ^ dp
  let time (x : RoundTask) := (cb : ℝ) * (tAug x + (tId x + tPipe x) + 1) ^ db
  have hInput := input_length
  have hWord (x : RoundTask) : x.value.word.length ≤ x.input.length :=
    pack_member_length (l := [x.value.word, out x.value.projection.I x.old, natBits (x.t + 1)]) (by simp)
  have hWordSmall : scale.Small (fun x => x.value.word.length) :=
    hInput.mono (fun x => by exact_mod_cast hWord x)
  have hAugSmall : scale.Small tAug := ⟨ca, da, fun _ => le_rfl⟩
  have hExSmall : scale.Small tEx := ⟨CE, DE, fun _ => le_rfl⟩
  have hRetSmall : scale.Small tRet := ((hExSmall.add hInput).add hWordSmall).poly
    (fun _ => by dsimp [tEx, scale, inputScale]; positivity) cr dr
  have hDecSmall : scale.Small tDec := hRetSmall.poly
    (fun _ => by dsimp [tRet, tEx, scale, inputScale]; positivity) cd dd
  have hSlotSmall : scale.Small tSlot := (((scale_agents.add scale_goods).add scale_bits).add hDecSmall).poly
    (fun _ => by dsimp [tDec, tRet, tEx, scale, inputScale]; positivity) CS DS
  have hTagSmall : scale.Small tTag := hSlotSmall.poly
    (fun _ => by dsimp [tSlot, tDec, tRet, tEx, scale, inputScale]; positivity) ct dt
  have hIdSmall : scale.Small tId := (hAugSmall.add hDecSmall).poly
    (fun _ => by dsimp [tAug, tDec, tRet, tEx, scale, inputScale]; positivity) ci di
  have hTagSlotSmall : scale.Small tTagSlot := (hSlotSmall.add hTagSmall).poly
    (fun _ => by dsimp [tTag, tSlot, tDec, tRet, tEx, scale, inputScale]; positivity) cs ds
  have hFinishSmall : scale.Small tFinish := (hDecSmall.add (hTagSlotSmall.add hIdSmall)).poly
    (fun _ => by dsimp [tTagSlot, tId, tTag, tSlot, tAug, tDec, tRet, tEx, scale, inputScale]; positivity) cf df
  have hPipeSmall : scale.Small tPipe := (hRetSmall.add hFinishSmall).poly
    (fun _ => by dsimp [tFinish, tTagSlot, tId, tTag, tSlot, tAug, tDec, tRet, tEx, scale, inputScale];
                 positivity) cp dp
  have hTimeSmall : scale.Small time := (hAugSmall.add (hIdSmall.add hPipeSmall)).poly
    (fun _ => by dsimp [tPipe, tFinish, tTagSlot, tId, tTag, tSlot, tAug, tDec, tRet, tEx, scale, inputScale];
                 positivity) cb db
  have select_length {M : Machine} {u v : Word} {b : Bool} {t : ℝ}
      (h : Runs M u (branchInput b v) t) : (v.length : ℝ) ≤ t :=
    (by exact_mod_cast (pack_member_length (l := [[b], v]) (by simp)) : (v.length : ℝ) ≤
      (branchInput b v).length).trans h.length_le
  have id_run (x : RoundTask) (w : Word) (hLe : (w.length : ℝ) ≤ tAug x + tDec x) :
      OracleRuns Id (valueOracle x.value.rawInstance) w w 0 (tId x) := by
    apply (hId _ _).mono
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hLe]) _) (by positivity)
  have hExchangeBranch (x : RoundTask) (hx : a x = none) :
      ∃ (result : Option (RoundOutput x.value (x.t + 1))) (q : ℕ),
        (result = none → smOpt x.value.rawInstance < x.value.target) ∧
        (∀ o, result = some o → 4 * o.uncovered.card ≤ 3 * x.value.projection.R.card) ∧
        q ≤ CE * (stageScale x.value + 1) ^ DE + 2 * x.value.projection.I.n * x.value.projection.I.m ∧
        OracleRuns ExPipe (valueOracle x.value.rawInstance) x.exchangeInput (roundReply result) q (tPipe x) := by
    let oracle := valueOracle x.value.rawInstance
    obtain ⟨e, heNone, q, hq, hRun⟩ := hEx x (hNoAug x hx)
    have hr : OracleRuns Ret oracle x.exchangeInput (x.exchangeOutput e) q (tRet x) :=
      hRet oracle x.input x.value.word (exchangeReply e) q (tEx x)
        (hRun.mono (x.exchange_time_le CE DE))
    have hd : Runs Dec (x.exchangeOutput e) (branchInput e.isSome (x.branchExchangeInput e)) (tDec x) :=
      (hDec x e).mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only [oracleRuns_length hr]) _) (by positivity))
    have hLength := select_length hd
    have htAug : 0 ≤ tAug x := by dsimp [tAug, scale, inputScale]; positivity
    have htSlot : 0 ≤ tTagSlot x := by
      dsimp [tTagSlot, tTag, tSlot, tDec, tRet, tEx, scale, inputScale]
      positivity
    have htId : 0 ≤ tId x := by
      dsimp [tId, tAug, tDec, tRet, tEx, scale, inputScale]
      positivity
    suffices he : ∃ (result : Option (RoundOutput x.value (x.t + 1))) (q' : ℕ),
        (result = none → smOpt x.value.rawInstance < x.value.target) ∧
        (∀ o, result = some o → 4 * o.uncovered.card ≤ 3 * x.value.projection.R.card) ∧
        q' ≤ 2 * x.value.projection.I.n * x.value.projection.I.m ∧
        OracleRuns (if e.isSome then TagSlot else Id) oracle (x.branchExchangeInput e)
          (roundReply result) q' (tTagSlot x + tId x) by
      obtain ⟨result, q', hNone, hProgress, hq', hLast⟩ := he
      have hh := hFinish oracle _ _ _ e.isSome q' (tDec x) _ hd hLast
      exact ⟨result, q + q', hNone, hProgress, Nat.add_le_add hq hq',
        hExPipe oracle _ _ _ q q' (tRet x) (tFinish x) hr hh⟩
    cases e with
    | none =>
      refine ⟨none, 0, fun _ => heNone rfl, by simp, Nat.zero_le _, ?_⟩
      have hLe : ((x.branchExchangeInput none).length : ℝ) ≤ tAug x + tDec x := by
        linarith
      exact (id_run x _ hLe).mono (le_add_of_nonneg_left htSlot)
    | some e =>
      obtain ⟨o, hProgress, q', hq', hFinishSlot⟩ := hSlot x e
      have hS : OracleRuns Slot oracle (x.branchExchangeInput (some e)) o.word q' (tSlot x) := by
        apply hFinishSlot.mono
        unfold wordBudget tSlot
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith only [hLength]) _) (by positivity)
      have hTag' : OracleRuns Tag oracle o.word (roundReply (some o)) 0 (tTag x) :=
        (hTag oracle o.word).mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith only [oracleRuns_length hS]) _) (by positivity))
      have hST := hTagSlot oracle _ _ _ q' 0 (tSlot x) (tTag x) hS hTag'
      have hST' : OracleRuns TagSlot oracle (x.branchExchangeInput (some e))
          (roundReply (some o)) q' (tTagSlot x) := by
        simpa only [Nat.add_zero] using hST
      refine ⟨some o, q', by simp, ?_, hq', hST'.mono (le_add_of_nonneg_right htId)⟩
      intro o' hEq
      exact (Option.some.inj hEq) ▸ hProgress
  obtain ⟨K, D, hTime⟩ := hTimeSmall
  let C := K + CE + 2
  let d := D + DE + 2
  have hFinalTime (x : RoundTask) : time x ≤ (C : ℝ) * scale.bound x ^ d := by
    refine (hTime x).trans (mul_le_mul ?_ ?_ (pow_nonneg (zero_le_one.trans (scale.one x)) _) (by positivity))
    · exact_mod_cast (show K ≤ C by dsimp [C]; omega)
    · exact pow_le_pow_right₀ (scale.one x) (by dsimp [d]; omega)
  have hQueries (x : RoundTask) :
      CE * (stageScale x.value + 1) ^ DE + 2 * x.value.projection.I.n * x.value.projection.I.m ≤
        C * (stageScale x.value + 1) ^ d := by
    refine (x.exchange_queries_le CE DE).trans (Nat.mul_le_mul ?_ ?_)
    · dsimp [C]
      omega
    · exact Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [d]; omega)
  refine ⟨P, C, d, fun x => ?_⟩
  let oracle := valueOracle x.value.rawInstance
  have hAug' : Runs Aug x.input _ (tAug x) := hAug x
  cases hx : a x with
  | none =>
    obtain ⟨result, q, hNone, hProgress, hq, hDone⟩ := hExchangeBranch x hx
    rw [hx] at hAug'
    have htId : 0 ≤ tId x := by
      dsimp [tId, tAug, tDec, tRet, tEx, scale, inputScale]
      positivity
    have h := hP oracle x.input x.exchangeInput (roundReply result) false q (tAug x)
      (tId x + tPipe x) hAug' (hDone.mono (le_add_of_nonneg_left htId))
    exact ⟨result, hNone, hProgress, q, hq.trans (hQueries x), h.mono (hFinalTime x)⟩
  | some result =>
    rw [hx] at hAug'
    have hLength : ((roundReply (some result)).length : ℝ) ≤ tAug x + tDec x := by
      exact (select_length hAug').trans (le_add_of_nonneg_right (by
        dsimp [tDec, tRet, tEx, scale, inputScale]; positivity))
    have hId' := id_run x _ hLength
    have hp : 0 ≤ tPipe x := by
      dsimp [tPipe, tFinish, tTagSlot, tId, tTag, tSlot, tAug, tDec, tRet, tEx, scale, inputScale]
      positivity
    have h := hP oracle x.input (roundReply (some result)) (roundReply (some result)) true 0 (tAug x)
      (tId x + tPipe x) hAug' (hId'.mono (le_add_of_nonneg_right hp))
    have hp (o : RoundOutput x.value (x.t + 1)) (ho : some result = some o) :
        4 * o.uncovered.card ≤ 3 * x.value.projection.R.card :=
      (Option.some.inj ho) ▸ hAugProgress x result hx
    exact ⟨some result, by simp, hp, 0, Nat.zero_le _, h.mono (hFinalTime x)⟩

end RoundTask

-- uses: submodularExchange supportedRound roundFloor_gt progress_augment progress_exchange
-- uses: supportedRound exchangeRound_progress
set_option maxHeartbeats 850000 in
theorem roundStep_of_exchange (exchange :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ p : SearchInput, p.val.augmentationFails →
      let s := p.val
      ∃ e : Option (SMExchange s),
        (e = none → smOpt s.rawInstance < s.target) ∧
        StageRuns P s.rawInstance s.word (exchangeReply e)
          (C * (stageScale s + 1) ^ d)
          ((C : ℝ) * ((stageScale s + 1 : ℕ) : ℝ) ^ d *
            ((s.bits + s.word.length + 1 : ℕ) : ℝ) ^ d)) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (p : SearchInput) (old : Alloc p.val.projection.I)
      (t : ℕ), RoundInput p.val old t → t + 1 ≤ 4 * roundsLog p.val.projection.I.n →
      let s := p.val
      let w := pack [s.word, out s.projection.I old, natBits (t + 1)]
      ∃ a : Option (RoundOutput s (t + 1)),
        (a = none → smOpt s.rawInstance < s.target) ∧
        (∀ o, a = some o → 4 * o.uncovered.card ≤ 3 * s.projection.R.card) ∧
        StageRuns P s.rawInstance w (roundReply a) (C * (stageScale s + 1) ^ d)
          ((C : ℝ) * ((stageScale s + 1 : ℕ) : ℝ) ^ d *
            ((s.bits + w.length + 1 : ℕ) : ℝ) ^ d) := by
  obtain ⟨Ex, CE, DE, hEx⟩ := exchange
  obtain ⟨Slot, CS, DS, hSlot⟩ := supportedRound
  have hEx' : RoundTask.ExchangeRuns Ex CE DE := fun x hx => hEx x.p hx
  have hSlot' : RoundTask.SlotRuns Slot CS DS := by
    intro x e
    obtain ⟨a, hs, hb, hc, hRun⟩ := hSlot x.value x.old x.t e x.legal x.rounds
    exact ⟨a, exchangeRound_progress x.legal e a hs hb hc, hRun⟩
  obtain ⟨P, C, d, hP⟩ := RoundTask.conduct hEx' hSlot'
  refine ⟨P, C, d, fun p old t h ht => ?_⟩
  let x : RoundTask := ⟨p, old, t, h, ht⟩
  obtain ⟨a, hNone, hProgress, q, hq, hRun⟩ := hP x
  refine ⟨a, hNone, hProgress, q, hq, ?_⟩
  have hScale : RoundTask.inputScale.bound x =
      ((stageScale p.val + 1 : ℕ) : ℝ) * ((p.val.bits + x.input.length + 1 : ℕ) : ℝ) := by
    change ((stageScale p.val : ℝ) + 1) *
      ((p.val.bits : ℝ) + (x.input.length : ℝ) + 1) = _
    simp only [Nat.cast_add, Nat.cast_one]
  rw [hScale, mul_pow, ← mul_assoc] at hRun
  exact hRun

theorem roundStep :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (p : SearchInput) (old : Alloc p.val.projection.I)
      (t : ℕ), RoundInput p.val old t → t + 1 ≤ 4 * roundsLog p.val.projection.I.n →
      let s := p.val
      let w := pack [s.word, out s.projection.I old, natBits (t + 1)]
      ∃ a : Option (RoundOutput s (t + 1)),
        (a = none → smOpt s.rawInstance < s.target) ∧
        (∀ o, a = some o → 4 * o.uncovered.card ≤ 3 * s.projection.R.card) ∧
        StageRuns P s.rawInstance w (roundReply a) (C * (stageScale s + 1) ^ d)
          ((C : ℝ) * ((stageScale s + 1 : ℕ) : ℝ) ^ d *
            ((s.bits + w.length + 1 : ℕ) : ℝ) ^ d) := by
  exact roundStep_of_exchange submodularExchange

end SantaClaus.Submodular
