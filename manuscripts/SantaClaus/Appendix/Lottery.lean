import SantaClaus.Appendix.CappedSearch
import SantaClaus.Appendix.SlotRuntime

/-! Proposition 1. The same output distribution works for all agents and all thresholds. -/
noncomputable section
namespace SantaClaus

namespace Capped
open Complexity FairDivision.Optimization UniformLaxProgramFP
open SlotWords (sumWords sumWords_fp sumWords_exact numeric numeric_fp numeric_exact ix)
open scoped Classical

def target (w : Word) :=
  thresholdWord (ratOp .add) (ratOp .mul) trial w

def shares (w : Word) := fetchTable (withTarget w (target w))

def packet (w : Word) := pack [w, shares w, target w]

def noItems : Word := pack [pack [ratBits 1, []]]

def mix (r : Word → Word) (w : Word) :=
  if goodsField (packet w) = 0 then noItems else r (packet w)

def termOut (p : Word) (k : ℕ) := fieldAt (fieldAt p k) 1

def threshold (z : Word) (k : ℕ) :=
  ratOp .mul (ratOp .mul (numeric k)
    (recoverRat (RationalWordOrderFP.inverseNat (agentsField z)))) (fieldAt z 1)

def checkEntry (u : Word) :=
  let a := pairSnd (pairFst (pairFst u))
  let z := pairFst (pairFst (pairFst u))
  let i := ix (pairFst u)
  let g := ix u
  if cappedNat (fieldAt a g) (agentsField z) = i+1 then valueField z i g else ratBits 0

def utility (w : Word) := sumWords (fun y => goodsField (pairFst (pairFst y))) checkEntry w

def successes (z a : Word) (k : ℕ) :=
  ((Finset.range (agentsField z)).filter fun i =>
    ratLE (threshold z k) (utility (child (pair z a) i))).card

def choose (z p : Word) (k : ℕ) :=
  let good (i : ℕ) := ∀ j < packedCount p,
    successes z (termOut p j) k ≤ successes z (termOut p i) k
  termOut p ((List.range (packedCount p)).findIdx fun i => decide (good i))

set_option maxHeartbeats 600000 in
theorem primitive_fp : target ∈ FP ∧ packet ∈ FP := by
  have ht : target ∈ FP := thresholdWord_fp (add := ratOp .add) (mul := ratOp .mul)
    (fun hx hy => ratOp_fp .add hx hy) (fun hx hy => ratOp_fp .mul hx hy) trial_fp
  have hx := mem_FP_comp (withTarget_fp id_mem_FP ht) fetchTable_fp
  have hp := Cobham.appendFn_mem_FP (frame_fp id_mem_FP)
    (Cobham.appendFn_mem_FP (frame_fp hx) (frame_fp ht))
  refine ⟨ht, ?_⟩
  apply mem_FP_of_eq hp
  intro w
  simp only [Function.comp_apply, shares, packet, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    id_eq]

-- uses: thresholdWord_correct oracle_correct
theorem target_exact (I : Inst) : ∃ (T : ℚ) (x : SharesSC I),
    target (encode I) = ratBits T ∧ packet (encode I) = pack [encode I, sharesBits I x, ratBits T] ∧
    opt I ≤ T ∧ 0 ≤ T ∧ fractionalSC I x ∧ ∀ i, T ≤ ∑ g, x i g * min T (I.v i g) := by
  obtain ⟨T, ht, ho, hn, hf⟩ := thresholdWord_correct (add := ratOp .add) (mul := ratOp .mul)
    (ratOp_exact .add) (ratOp_exact .mul) trial I (fun t h => (oracle_correct I t h).1)
  change target (encode I) = ratBits T at ht
  obtain ⟨x, hx, hfrac, hu⟩ := (oracle_correct I T hn).2 hf
  refine ⟨T, x, ht, ?_, ho, hn, hfrac, hu⟩
  rw [packet, shares, ht, withTarget_exact, hx]

set_option maxHeartbeats 900000 in
theorem choose_fp {z p : Word → Word} {k : Word → ℕ} (hz : z ∈ FP) (hp : p ∈ FP)
    (hk : UnaryFn k) : (fun w => choose (z w) (p w) (k w)) ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hs := Cobham.sndBlock_mem_FP
  have hff := mem_FP_comp hf hf
  have hfff := mem_FP_comp hff hf
  have hi : UnaryFn ix := UnaryFn.index
  obtain ⟨hn, hm⟩ := field_dimensions_fp
  have hutil : utility ∈ FP := by
    have ha := mem_FP_comp hff hs
    have hread := cappedNat_fp (fieldAt_fp ha hi) (hn.comp hfff)
    have htest := FPPred.eq hread (hi.lift.add (UnaryFn.const 1))
    have hv := fieldAt_fp (fieldAt_fp (fieldAt_fp (fieldAt_fp hfff
      (UnaryFn.const 0)) (UnaryFn.const 2)) hi.lift) hi
    have hentry : checkEntry ∈ FP := htest.ite_mem_FP hv (constFn_mem_FP _)
    exact sumWords_fp (hm.comp hff) hentry
  have hc {u v : Word → Word} {r : Word → ℕ}
      (hu : u ∈ FP) (hv : v ∈ FP) (hr : UnaryFn r) :
      UnaryFn (fun w => successes (u w) (v w) (r w)) := by
    have hn' := hn.comp hu
    have hd := mem_FP_comp (RationalWordOrderFP.inverse_fp hn') recoverRat_fp
    have ht := ratOp_fp .mul (ratOp_fp .mul (numeric_fp hr) hd)
      (fieldAt_fp hu (UnaryFn.const 1))
    have hh := SlotWords.child_fp (mem_FP_comp hf (mem_FP_pair hu hv)) hi
    have test := ratLE_fp (mem_FP_comp hf ht) (mem_FP_comp hh hutil)
    refine (hn'.count test).of_eq ?_
    intro w
    simp only [successes, threshold, Function.comp_apply, pairFst_pair, ix, pairSnd_pair,
      List.length_replicate]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    exact Iff.rfl
  have hterm {q : Word → Word} {u : Word → ℕ} (hq : q ∈ FP) (hu : UnaryFn u) :
      (fun w => termOut (q w) (u w)) ∈ FP :=
    fieldAt_fp (fieldAt_fp hq hu) (UnaryFn.const 1)
  have hp' := mem_FP_comp hff hp
  have hz' := mem_FP_comp hff hz
  have hj := hc hz' (hterm hp' hi) hk.lift.lift
  have ht := hc hz' (hterm hp' hi.lift) hk.lift.lift
  have hlen := packedCount_fp.comp hp
  have hgood := FPPred.forall_lt hlen.lift (FPPred.le hj ht)
  have hx := hlen.find hgood
  refine mem_FP_of_eq (hterm hp hx) ?_
  intro w
  simp only [choose, Function.comp_apply, ix, pairFst_pair, pairSnd_pair, List.length_replicate]

set_option maxHeartbeats 700000 in
theorem choose_exact (I : Inst) (T : ℚ) (p : Mix I) (hp : distributionSC I p) (k : ℕ) :
    ∃ a : Alloc I, choose (queryWord I T) (mixBits I p) k = out I a ∧
      ∀ t ∈ p, tally I T k t.2 ≤ tally I T k a := by
  let z := queryWord I T
  let y := mixBits I p
  obtain ⟨hn, hm, ht, hv⟩ := access I T
  have hna : 0 < I.n := I.hn
  have he (a : Alloc I) (i : Fin I.n) :
      utility (child (pair z (out I a)) i) = ratBits (util I a i) := by
    refine sumWords_exact _ _ _ (fun g => if a g = some i then I.v i g else 0) ?_ ?_
    · simp [z, child, hm]
    intro g
    simp only [checkEntry, z, child, ix, pairFst_pair, pairSnd_pair, List.length_replicate,
      out, fieldAt_tab, hn, hv, apply_ite ratBits]
    cases a g with
    | none =>
      simp [Option.elim, cappedNat_bits (Nat.zero_le I.n)]
    | some j =>
      have hj : j.val + 1 ≤ I.n := j.isLt
      simp [Option.elim, cappedNat_bits hj, Fin.ext_iff]
  have hscore (a : Alloc I) : successes z (out I a) k = tally I T k a := by
    have hq : threshold z k = ratBits ((k : ℚ) / I.n * T) := by
      rw [threshold, show agentsField z = _ from hn, show fieldAt z 1 = _ from ht,
        RationalWordOrderFP.inverse_exact hna, recoverRat_rat, numeric_exact,
        ratOp_exact, ratOp_exact]
      simp [RationalWordOpsFP.Op.eval, div_eq_mul_inv]
    rw [successes, tally, Finset.card_filter, Finset.card_filter,
      show agentsField z = _ from hn, Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [dite_eq_left h, he a ⟨j,h⟩, hq]
    simp only [ratLE_exact, meets]
    exact congrArg (fun d => @ite ℕ ((k : ℚ) / I.n * T ≤ util I a ⟨j, h⟩) d 1 0)
      (Subsingleton.elim _ _)
  have hlen : packedCount y = p.length := by
    unfold y mixBits
    rw [packedCount_pack, List.length_map]
  have ha (j : ℕ) (hj : j < p.length) : termOut y j = out I p[j].2 := by
    unfold termOut y mixBits
    rw [fieldAt_pack _ _ (by simpa using hj), List.getElem_map,
      fieldAt_pack _ _ (by simp)]
    rfl
  let scoreAt (j : ℕ) := successes z (termOut y j) k
  let good (i : ℕ) := ∀ j < packedCount y, scoreAt j ≤ scoreAt i
  let r := List.range (packedCount y)
  let pred := fun i => decide (good i)
  have hn' : 0 < packedCount y := by
    rw [hlen]
    cases p with
    | nil => simp [distributionSC] at hp
    | cons t p => simp
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range (packedCount y))
    scoreAt ⟨0, Finset.mem_range.mpr hn'⟩
  have hk : r.findIdx pred < r.length :=
    List.findIdx_lt_length_of_exists ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi),
      decide_eq_true (show good i from fun j hj => hmax j (Finset.mem_range.mpr hj))⟩
  have hl : r.findIdx pred < p.length := by simpa [r, hlen] using hk
  have hw := List.findIdx_getElem (w := hk)
  rw [List.getElem_range] at hw
  have hgood : good (r.findIdx pred) := of_decide_eq_true hw
  refine ⟨p[r.findIdx pred].2, ha _ hl, ?_⟩
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ht
  have hs := hgood j (by rw [hlen]; exact hj)
  unfold scoreAt at hs
  rw [ha j hj, ha _ hl, hscore, hscore] at hs
  exact hs


def Rounded (r : Word → Word) : Prop :=
  ∀ s : SlotInput, ∃ p : Mix s.I,
    r (SlotWords.source s) = mixBits s.I p ∧ distributionSC s.I p ∧ p.length ≤ (s.I.m + s.I.n)^2 ∧
    (∀ i g, (p.map fun t => if t.2 g = some i then t.1 else 0).sum = s.x i g) ∧
    ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility s.I s.T t.2 i ≤
      cappedUtility s.I s.T u.2 i + s.T

theorem mix_fp {r : Word → Word} (hr : r ∈ FP) : mix r ∈ FP := by
  have hp := primitive_fp.2
  have he := FPPred.eq (field_dimensions_fp.2.comp hp) (UnaryFn.const 0)
  have h := he.ite_mem_FP (constFn_mem_FP noItems) (mem_FP_comp hp hr)
  exact h

-- uses: target_exact empty_goods mean_capped
theorem mix_correct {r : Word → Word} (hr : Rounded r) (I : Inst) :
    ∃ (T : ℚ) (p : Mix I), target (encode I) = ratBits T ∧ mix r (encode I) = mixBits I p ∧
      distributionSC I p ∧ p.length ≤ (I.m + I.n)^2 ∧ opt I ≤ T ∧
      (∀ i, T ≤ (p.map fun t => t.1 * cappedUtility I T t.2 i).sum) ∧
      ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility I T t.2 i ≤ cappedUtility I T u.2 i + T := by
  obtain ⟨T,x,ht,hp,ho,hn,hx,hu⟩ := target_exact I
  have hm : goodsField (packet (encode I)) = I.m := by
    rw [hp]
    have h : fieldAt (pack [encode I, sharesBits I x, ratBits T]) 0 =
        fieldAt (queryWord I T) 0 := by
      unfold queryWord
      rw [fieldAt_pack _ _ (by simp), fieldAt_pack _ _ (by simp)]
      rfl
    unfold goodsField
    rw [h]
    exact (access I T).2.1
  rcases Nat.eq_zero_or_pos I.m with hz | hz
  · obtain ⟨_,hd,hl,_⟩ := empty_goods I hz
    have he : T ≤ 0 := (hu ⟨0,I.hn⟩).trans_eq
      (Finset.sum_eq_zero (fun g _ => by have := g.isLt; omega))
    have he' : out I (fun _ => none) = [] := by
      unfold out tab
      change pack (List.ofFn (fun _ : Fin I.m => natBits 0)) = pack []
      apply congrArg pack
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_ofFn, hz]
    refine ⟨T,[(1,fun _ => none)],ht,?_,hd,hl,ho,?_,?_⟩
    · simp [mix,hm,hz,mixBits,noItems,he']
    · intro i
      have : cappedUtility I T (fun _ => none) i = 0 := by simp [cappedUtility]
      simpa [this] using he
    · intro a ha b hb i
      simp only [List.mem_singleton] at ha hb
      rw [ha,hb]
      exact le_add_of_nonneg_right hn
  let s : SlotInput := ⟨I,x,hx,T,hn,hz⟩
  obtain ⟨p,hw,hd,hl,hmar,hwidth⟩ := hr s
  refine ⟨T,p,ht,?_,hd,hl,ho,?_,hwidth⟩
  · rw [mix,hm,ite_eq_right hz.ne',hp]
    exact hw
  · intro i
    rw [mean_capped I T p x hmar i]
    exact hu i

theorem half_index (n : ℕ) (hn : 0 < n) : ⌈(1/2 : ℝ) * n⌉₊ = (n+1)/2 := by
  apply (Nat.ceil_eq_iff (by omega)).mpr
  have h₁ : 2 * (((n+1)/2 - 1 : ℕ) : ℝ) < n := by
    exact_mod_cast (show 2*((n+1)/2-1) < n by omega)
  have h₂ : (n : ℝ) ≤ 2 * (((n+1)/2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2*((n+1)/2) by omega)
  constructor <;> linarith

-- uses: mix_correct choose_exact selection
theorem choose_correct {r : Word → Word} (hr : Rounded r) (I : Inst) (k : ℕ) :
    ∃ a : Alloc I, choose (withTarget (encode I) (target (encode I))) (mix r (encode I)) k =
        out I a ∧ ∀ ε : ℝ, 0 < ε → ⌈ε * I.n⌉₊ = k → manyAgents I a ε := by
  obtain ⟨T,p,ht,he,hd,_,ho,hmean,hw⟩ := mix_correct hr I
  obtain ⟨a,ha,hmax⟩ := choose_exact I T p hd k
  refine ⟨a, ?_, selection I T p hd ho hmean hw k a hmax⟩
  rw [ht,withTarget_exact,he,ha]

-- uses: choose_correct choose_fp mix_fp half_index
theorem realization {r : Word → Word} (hr : r ∈ FP) (h : Rounded r) :
    Poly (fun z : Inst × ℕ => request z.1 z.2)
      (fun z w => ∃ a : Alloc z.1, w = out z.1 a ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ⌈ε * z.1.n⌉₊ = z.2 → manyAgents z.1 a ε) ∧
    Poly encode (fun I w => ∃ a : Alloc I, w = out I a ∧ manyAgents I a (1/2)) := by
  let z (w : Word) := withTarget w (target w)
  have hz : z ∈ FP := withTarget_fp id_mem_FP primitive_fp.1
  have hz' (I : Inst) : agentsField (z (encode I)) = I.n := by
    obtain ⟨T,_,ht,_⟩ := target_exact I
    unfold z
    rw [ht,withTarget_exact]
    exact (access I T).1
  have hcount := field_dimensions_fp.1.comp hz
  constructor
  · have hi := fieldAt_fp id_mem_FP (UnaryFn.const 0)
    have hk := cappedNat_fp (fieldAt_fp id_mem_FP (UnaryFn.const 1)) (hcount.comp hi)
    have hf := choose_fp (mem_FP_comp hi hz) (mem_FP_comp hi (mix_fp hr)) hk
    refine poly_of_fp hf ?_
    rintro ⟨I,k⟩
    obtain ⟨a,hw,hgood⟩ := choose_correct h I (min k I.n)
    have h₀ : fieldAt (request I k) 0 = encode I :=
      fieldAt_pack [encode I,natBits k] 0 (by simp)
    have h₁ : fieldAt (request I k) 1 = natBits k :=
      fieldAt_pack [encode I,natBits k] 1 (by simp)
    refine ⟨a,?_,?_⟩
    · simp only [Function.comp_apply,id_eq,h₀,h₁,hz',cappedNat,natBits,Nat.fromBitsLE_bits]
      exact hw
    · intro ε he hu hε
      change ⌈ε * I.n⌉₊ = k at hε
      have hle : k ≤ I.n := by
        rw [←hε]
        exact Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hu)
      exact hgood ε he (hε.trans (min_eq_left hle).symm)
  · have hk := (hcount.add (UnaryFn.const 1)).div (UnaryFn.const 2)
    have hf := choose_fp hz (mix_fp hr) hk
    refine poly_of_fp hf ?_
    intro I
    obtain ⟨a,hw,hgood⟩ := choose_correct h I ((I.n+1)/2)
    refine ⟨a, ?_, hgood _ (by norm_num) (half_index _ I.hn)⟩
    simp only [hz']
    exact hw

end Capped

-- endpoint
-- uses: SlotWords.rounded_fp Capped.mix_fp Capped.mix_correct Capped.support_bound Capped.guarantee
theorem individualLottery :
    ∃ C d : ℕ, Poly encode (fun I w => ∃ p : Mix I, w = mixBits I p ∧
      distributionSC I p ∧ p.length ≤ C * (bits I + 1)^d ∧ agentGuarantee I p) := by
  obtain ⟨r,hr,h⟩ := SlotWords.rounded_fp
  refine ⟨1,2,poly_of_fp (Capped.mix_fp hr) ?_⟩
  intro I
  obtain ⟨T,p,_,he,hd,hl,ho,hmean,hw⟩ := Capped.mix_correct h I
  exact ⟨p,he,hd,hl.trans (Capped.support_bound I),Capped.guarantee I T p hd ho hmean hw⟩

/-- Supply k = ceil(εn). Choosing at threshold kT/n gives at least n−k+1
successful agents, even for real ε. The word carries a finite index. -/
-- endpoint
-- uses: SlotWords.rounded_fp Capped.realization
theorem individualDeterministic :
    Poly (fun z : Inst × ℕ => request z.1 z.2)
      (fun z w => ∃ a : Alloc z.1, w = out z.1 a ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ⌈ε * z.1.n⌉₊ = z.2 → manyAgents z.1 a ε) ∧
    Poly encode (fun I w => ∃ a : Alloc I, w = out I a ∧ manyAgents I a (1/2)) := by
  obtain ⟨r,hr,h⟩ := SlotWords.rounded_fp
  exact Capped.realization hr h

end SantaClaus
