import SantaClaus.Algorithm.Main
import SantaClaus.Hardness.Parameters
import SantaClaus.Hardness.ScoreVerifier
import Algorithms.SC.Poly
import Algorithms.SC.Output
import SantaClaus.Appendix.SamplerSize

/-! Positive-optimum algorithm hypotheses imply the original all-instance hypotheses. -/
noncomputable section
open scoped Classical
namespace SantaClaus.PositiveDomain
open Complexity

abbrev RestrictedPositive :=
  {I : Inst // Restricted I ∧ 0 < opt I}

def Approx (u : SizeMode) (α : ℕ → ℝ) : Prop :=
  Factor α ∧ Poly (fun I : RestrictedPositive => encode I.val)
    (fun I w => ∃ a : Alloc I.val, out I.val a = w ∧
      (opt I.val : ℝ) ≤ α (sizeOfSC u I.val) * (score I.val a : ℝ))

def AccuracyScheme (u v : SizeMode) (c g : ℕ → ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ (M : Machine) (d : ℕ), ∀ b : ℕ, 0 < b → 0 < c b ∧ 0 < g b ∧ 0 ≤ p b ∧
    ∀ I : Inst, Restricted I → 0 < opt I → ∃ a : Alloc I,
      Runs M (request I b) (out I a)
        ((g b : ℝ) * (sizeOfSC v I : ℝ) ^ p b * ((bits I : ℝ) + 1) ^ d) ∧
      (opt I : ℝ) ≤ c b * (sizeOfSC u I : ℝ) ^ (1 / (b : ℝ)) * (score I a : ℝ)

theorem positive_score_threshold (I : Inst) (hI : Restricted I) (a : Alloc I) :
    0 < score I a ↔ 1 / (I.n : ℚ) ≤ score I a := by
  classical
  rcases hI with ⟨_, D, e, hD, hDn, hval⟩
  have hn : (0 : ℚ) < I.n := by exact_mod_cast I.hn
  have hpos : 0 < D := by rw [hD]; positivity
  constructor
  · intro h
    change 1 / (I.n : ℚ) ≤ Finset.univ.inf' _ (util I a)
    refine (Finset.le_inf'_iff _ _).mpr (fun i hi => ?_)
    have hu : 0 < util I a i :=
      h.trans_le (Finset.inf'_le (util I a) hi)
    obtain ⟨g, hg⟩ : ∃ g : Fin I.m, 0 < (if a g = some i then I.v i g else 0) := by
      by_contra! hnone
      exact (not_le_of_gt hu) (Finset.sum_nonpos (fun g _ => hnone g))
    have ha : a g = some i := by
      by_contra hnot
      simp [hnot] at hg
    have hvg : 0 < I.v i g := by simpa [ha] using hg
    have hg_le : I.v i g ≤ util I a i := by
      have he := Finset.single_le_sum (f := fun k => if a k = some i then I.v i k else 0)
        (fun k _ => by split; exact I.nonneg i k; rfl) (Finset.mem_univ g)
      simpa [ha, util] using he
    apply le_trans ?_ hg_le
    rcases hval i g with he | he | he
    · simp [he] at hvg
    · rw [he]
      exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hDn)
    · rw [he]
      exact (div_le_one hn).mpr (by exact_mod_cast I.hn)
  · exact (div_pos zero_lt_one hn).trans_le

private def checkInput (w : Word) : Word :=
  let table := fieldAt (frameBody w) 0
  frame (pack [table, fieldAt table 0]) ++ frameRest w

private theorem checkInput_fp : checkInput ∈ FP := by
  have ht := fieldAt_fp frameBody_fp (UnaryFn.const 0)
  have hn := fieldAt_fp ht (UnaryFn.const 0)
  exact Cobham.appendFn_mem_FP (frame_fp (SlotWords.pairPack_fp ht hn)) frameRest_fp

set_option maxHeartbeats 800000 in
private theorem positiveReply (I : Inst) (hI : Restricted I) (a : Alloc I) (scale : ℝ)
    (hscale : 0 ≤ scale) (ha : (opt I : ℝ) ≤ scale * (score I a : ℝ)) :
    [decide (ScoreTest.passed (checkInput (frame (request I 1) ++ out I a)))] =
      [decide (0 < opt I)] := by
  have he : checkInput (frame (request I 1) ++ out I a) =
      frame (pack [encode I, natBits I.n]) ++ out I a := by
    obtain ⟨hbody,hrest⟩ := frame_split (request I 1) (out I a)
    have ht : fieldAt (request I 1) 0 = encode I := by
      unfold request
      exact fieldAt_pack _ _ (by simp)
    have hn : fieldAt (encode I) 0 = natBits I.n := by
      unfold encode
      exact fieldAt_pack _ _ (by simp)
    simp only [checkInput, hbody, hrest, ht, hn]
  have hopt : score I a ≤ opt I := Finset.le_sup' (score I) (Finset.mem_univ a)
  have hpos : 0 < opt I ↔ 0 < score I a := by
    refine ⟨fun hp => ?_, fun hp => hp.trans_le hopt⟩
    by_contra! hp'
    have hz : scale * (score I a : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hscale (by exact_mod_cast hp')
    exact (not_le_of_gt (by exact_mod_cast hp : (0 : ℝ) < opt I)) (ha.trans hz)
  rw [he]
  exact congrArg (fun bit => [bit]) (decide_eq_decide.mpr
    ((ScoreTest.exact_test I I.n a I.hn le_rfl).trans
      ((positive_score_threshold I hI a).symm.trans hpos.symm)))

-- uses: uniformApproximation ScoreTest.exact_test ScoreTest.passed_fp positive_score_threshold Poly.bind Poly.retain
theorem positiveOptMachine :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ (I : Inst), Restricted I →
      Runs M (encode I) [decide (0 < opt I)] ((C : ℝ) * ((bits I : ℝ) + 1) ^ d) := by
  classical
  obtain ⟨M, C, d, _, hM⟩ := uniformApproximation
  let R := {I : Inst // Restricted I}
  let scale (x : R) : ℝ := (C : ℝ) * ((x.val.n : ℝ) ^ (1 / (1 : ℝ)) + lg x.val.n ^ 3)
  let result (x : R) (w : Word) : Prop :=
    ∃ a : Alloc x.val, out x.val a = w ∧ (opt x.val : ℝ) ≤ scale x * (score x.val a : ℝ)
  have hcall : Poly (fun x : R => request x.val 1) result := by
    refine ⟨M, C, C+d, fun x => ?_⟩
    obtain ⟨a, hr, ha⟩ := hM x.val 1 le_rfl
    refine ⟨_, hr.mono ?_, a, rfl, ?_⟩
    · have hlen : bits x.val ≤ (request x.val 1).length := by
        simp [request, bits, pack, frame]
      have hn : x.val.n ≤ (request x.val 1).length + 1 :=
        (Capped.dimensions x.val).2.trans (Nat.add_le_add_right hlen 1)
      rw [mul_one, pow_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) C
      · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hlen 1) d
      · positivity
      · positivity
    · simpa [scale] using ha
  let retained (x : R) (w : Word) : Prop :=
    ∃ a : Alloc x.val, w = frame (request x.val 1) ++ out x.val a ∧
      (opt x.val : ℝ) ≤ scale x * (score x.val a : ℝ)
  have hkeep : Poly (fun x : R => request x.val 1) retained :=
    hcall.retain.map (fun x w ⟨u, hw, a, ha, hs⟩ =>
      ⟨a, hw.trans (congrArg (fun z => frame (request x.val 1) ++ z) ha.symm), hs⟩)
  have hrequest : Poly (fun x : R => encode x.val) (fun x z => z = request x.val 1) := by
    apply poly_of_fp (f := fun w => pack [w,natBits 1])
      (SlotWords.pairPack_fp id_mem_FP (constFn_mem_FP (natBits 1)))
    intro x
    rfl
  have hstart : Poly (fun x : R => encode x.val) retained := by
    apply hrequest.bind
    obtain ⟨N, E, e, hN⟩ := hkeep
    refine ⟨N, E, e, ?_⟩
    rintro ⟨⟨x,w⟩,hw⟩
    change w = request x.val 1 at hw
    simpa [hw] using hN x
  have htest : Poly (fun x : R => encode x.val) (fun x z => z = [decide (0 < opt x.val)]) := by
    apply hstart.bind
    apply poly_of_fp (f := fun w => [decide (ScoreTest.passed (checkInput w))])
      (mem_FP_comp checkInput_fp ScoreTest.passed_fp.flag_mem_FP)
    rintro ⟨⟨x,w⟩,hret⟩
    obtain ⟨a,hw,ha⟩ := hret
    change w = frame (request x.val 1) ++ out x.val a at hw
    change [decide (ScoreTest.passed (checkInput w))] = [decide (0 < opt x.val)]
    rw [hw]
    apply positiveReply x.val x.property a (scale x) ?_ ha
    have hl := Real.log_natCast_nonneg x.val.n
    have hlog : 0 ≤ lg x.val.n := div_nonneg hl (by positivity)
    unfold scale
    positivity
  obtain ⟨N, E, e, hN⟩ := htest
  refine ⟨N, E+1, e, by omega, fun I hI => ?_⟩
  obtain ⟨_, hr, rfl⟩ := hN ⟨I,hI⟩
  apply hr.mono
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private def selectInput (w : Word) : Word :=
  if (frameRest w)[0]?.getD false then frameBody w else []

private theorem selectInput_fp : selectInput ∈ FP :=
  (FPPred.getBit frameRest_fp (UnaryFn.const 0)).ite_mem_FP frameBody_fp (constFn_mem_FP [])

private theorem selectInput_exact (w : Word) (flag : Bool) :
    selectInput (frame w ++ [flag]) = if flag then w else [] := by
  obtain ⟨hb,hr⟩ := frame_split w [flag]
  simp [selectInput, hb, hr]

private def finishAllocation (table : Word → Word) (w : Word) : Word :=
  let input := table (frameBody w)
  if frameRest w = [] then
    List.replicate (cappedNat (fieldAt input 1) (input.length + 1)) false
  else frameRest w

private theorem finishAllocation_fp {table : Word → Word} (ht : table ∈ FP) :
    finishAllocation table ∈ FP := by
  have hi := mem_FP_comp frameBody_fp ht
  have hc := cappedNat_fp (fieldAt_fp hi (UnaryFn.const 1))
    ((UnaryFn.length hi).add (UnaryFn.const 1))
  have hp := FPPred.eq (UnaryFn.length frameRest_fp) (UnaryFn.const 0)
  apply mem_FP_of_eq (hp.ite_mem_FP (hc.replicate_mem_FP false) frameRest_fp)
  intro w
  simp [finishAllocation]

private theorem emptyOut (I : Inst) :
    out I (fun _ => none) = List.replicate I.m false := by
  simp [out, tab, pack, List.ofFn_const, List.flatMap_replicate, frame, natBits]

private theorem finishAllocation_exact {table : Word → Word} (I : Inst)
    {x : Word} (h : table x = encode I) (y : Word) :
    finishAllocation table (frame x ++ y) = if y = [] then out I (fun _ => none) else y := by
  obtain ⟨hb,hr⟩ := frame_split x y
  have hm : fieldAt (encode I) 1 = natBits I.m := by
    unfold encode
    exact fieldAt_pack _ _ (by simp)
  have hc : cappedNat (natBits I.m) ((encode I).length + 1) = I.m :=
    cappedNat_bits (Capped.dimensions I).1
  simp only [finishAllocation, hb, hr, h, hm, emptyOut, hc]

private theorem emptyOut_of_answer_empty (I : Inst) (a : Alloc I) (h : out I a = []) :
    out I (fun _ => none) = [] := by
  change pack (List.ofFn (fun g : Fin I.m => natBits ((a g).elim 0 fun i => i.val + 1))) =
    pack [] at h
  have hm : I.m = 0 := by
    simpa using congrArg List.length (pack_injective h)
  simp [emptyOut, hm]

private theorem guardedCall {table : Word → Word} (hf : table ∈ FP) (check action : Machine) :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ (I : Inst) (x : Word) (a : Alloc I)
      (flag : Bool) (u t : ℝ), table x = encode I → x ≠ [] → 0 ≤ t →
      Runs check (table x) [flag] u →
      (flag = true → Runs action x (out I a) t) →
      Runs M x (if flag then out I a else out I (fun _ => none))
        ((C : ℝ) * (((x.length + (out I a).length + 1 : ℕ) : ℝ) ^ d) + u + t) := by
  obtain ⟨P, A, e, hP⟩ := runs_of_fp hf
  obtain ⟨S, B, f, hS⟩ := runs_of_fp selectInput_fp
  obtain ⟨F, E, j, hF⟩ := runs_of_fp (finishAllocation_fp hf)
  let G := compose (SantaClaus.retain (compose P check)) S
  let d := e + f + j + 1
  let C := 2*A + B*3^f + E*2^j + 20
  refine ⟨compose (SantaClaus.retain (compose G (skipEmpty action))) F,
    C, d, by dsimp [C]; omega, ?_⟩
  intro I x a flag u t hI hx ht hc ha
  let input := if flag then x else []
  let answer := if flag then out I a else []
  let size : ℝ := (x.length + (out I a).length + 1 : ℕ)
  have hp := hP x
  have hr := (hp.comp hc).retain
  have hs := hS (frame x ++ [flag])
  rw [selectInput_exact] at hs
  have hcall : Runs (skipEmpty action) input answer (t+1) := by
    cases flag
    · exact (skipEmpty_nil action).mono (by linarith)
    · exact (ha rfl).skipEmpty hx
  have hres := hF (frame x ++ answer)
  rw [finishAllocation_exact I hI] at hres
  have hpost : (if answer = [] then out I (fun _ => none) else answer) =
      if flag then out I a else out I (fun _ => none) := by
    cases flag
    · simp [answer]
    · by_cases hh : out I a = []
      · simp [answer, hh, emptyOut_of_answer_empty I a hh]
      · simp [answer, hh]
  rw [hpost] at hres
  apply (((hr.comp hs).comp hcall).retain.comp hres).mono
  have hbase : 1 ≤ size := by
    dsimp [size]
    exact_mod_cast (show 1 ≤ x.length + (out I a).length + 1 by omega)
  have hpow (k : ℕ) (hk : k ≤ d) : size ^ k ≤ size ^ d := pow_le_pow_right₀ hbase hk
  have hx_size : (x.length : ℝ) + 1 ≤ size := by
    dsimp [size]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (out I a).length]
  have hi_len : input.length ≤ x.length := by cases flag <;> simp [input]
  have ha_len : answer.length ≤ (out I a).length := by cases flag <;> simp [answer]
  have ha_lenR : (answer.length : ℝ) ≤ (out I a).length := by exact_mod_cast ha_len
  have hsel_len : ((frame x ++ [flag]).length : ℝ) + 1 ≤ 3 * size := by
    simp [frame, size]
    linarith
  have hend_len : ((frame x ++ answer).length : ℝ) + 1 ≤ 2 * size := by
    simp [frame, size]
    linarith [Nat.cast_nonneg (α := ℝ) (out I a).length]
  have hPmax : (A : ℝ) * ((x.length : ℝ) + 1) ^ e ≤ A * size ^ d :=
    mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hx_size e).trans (hpow e (by dsimp [d]; omega)))
      (by positivity)
  have hSmax : (B : ℝ) * (((frame x ++ [flag]).length : ℝ) + 1) ^ f ≤
      B * (3 : ℝ)^f * size ^ d := by
    calc
      _ ≤ (B : ℝ) * (3 * size)^f := by gcongr
      _ = (B : ℝ) * (3 : ℝ)^f * size^f := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; dsimp [d]; omega
  have hFmax : (E : ℝ) * (((frame x ++ answer).length : ℝ) + 1) ^ j ≤
      E * (2 : ℝ)^j * size ^ d := by
    calc
      _ ≤ (E : ℝ) * (2 * size)^j := by gcongr
      _ = (E : ℝ) * (2 : ℝ)^j * size^j := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; dsimp [d]; omega
  have hsmax := hpow 1 (by dsimp [d]; omega)
  rw [pow_one] at hsmax
  have hlen := hp.length_le
  have hin : (input.length : ℝ) ≤ x.length := by exact_mod_cast hi_len
  change ((if flag then x else []).length : ℝ) ≤ x.length at hin
  have linearCost : 11 * (x.length : ℝ) + answer.length + 14 ≤ 20 * size ^ d := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsmax (by norm_num))
    dsimp [size]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) x.length, Nat.cast_nonneg (α := ℝ) (out I a).length]
  simp only [frame, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil] at hSmax hFmax ⊢
  dsimp [C, size] at hPmax hSmax hFmax linearCost ⊢
  push_cast at hPmax hSmax hFmax linearCost ⊢
  nlinarith [hPmax, hSmax, hFmax, linearCost]

private theorem out_size (I : Inst) (a : Alloc I) :
    (out I a).length ≤ 3 * (bits I + 1)^2 := by
  let L := bits I + 1
  have ⟨hm,hn⟩ := Capped.dimensions I
  have hword (g : Fin I.m) : (natBits ((a g).elim 0 fun i => i.val+1)).length ≤ L := by
    refine (sampledBits_length _).trans ?_
    cases a g with
    | none => exact Nat.zero_le _
    | some i => exact i.isLt.trans_le hn
  apply (sampledTable_length _ hword).trans
  calc
    _ ≤ L * (3*L) := Nat.mul_le_mul hm (by dsimp [L]; omega)
    _ = _ := by dsimp [L]; ring

private theorem request_size (I : Inst) (b : ℕ) :
    (request I b).length = 2 * bits I + 2 * (natBits b).length + 2 := by
  simp [request, pack, frame, bits]
  omega

private theorem overheadBound (I : Inst) (a : Alloc I) (b C k : ℕ) (x : Word)
    (hx : x.length ≤ (request I b).length) :
    (C : ℝ) * (((x.length + (out I a).length + 1 : ℕ) : ℝ) ^ k) ≤
      (C * 8^k : ℕ) * ((b : ℝ) + 1)^k * ((bits I : ℝ) + 1)^(2*k) := by
  let L : ℝ := (bits I : ℝ) + 1
  have hL : 1 ≤ L := by dsimp [L]; simp
  have hbl := sampledBits_length b
  have hr : x.length ≤ 2 * bits I + 2*b + 2 := by
    rw [request_size] at hx
    omega
  have hq : (1 : ℝ) ≤ L^2 := one_le_pow₀ hL
  have hq' : L ≤ L^2 := by nlinarith
  have hbb : (b : ℝ) ≤ b*L^2 := le_mul_of_one_le_right (by positivity) hq
  have hout := out_size I a
  have hsize : ((x.length + (out I a).length + 1 : ℕ) : ℝ) ≤ 8 * ((b : ℝ)+1) * L^2 := by
    have hr' : (x.length : ℝ) ≤ 2*L+2*b := by
      have h : (x.length : ℝ) ≤ 2*(bits I : ℝ)+2*(b : ℝ)+2 := by exact_mod_cast hr
      dsimp [L]
      linarith
    have ho : ((out I a).length : ℝ) ≤ 3*L^2 := by dsimp [L]; exact_mod_cast hout
    push_cast
    nlinarith
  calc
    _ ≤ (C : ℝ) * (8 * ((b : ℝ)+1) * L^2)^k := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; push_cast; dsimp [L]; ring

private theorem score_empty (I : Inst) : score I (fun _ => none) = 0 := by
  unfold score
  have hzero : util I (fun _ => none) = fun _ => 0 := by
    funext i
    simp [util]
  rw [hzero]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0,I.hn⟩))
    ((Finset.le_inf'_iff _ _).mpr (fun _ _ => le_rfl))

-- uses: positiveOptMachine
theorem approxAll {u : SizeMode} {α : ℕ → ℝ} (h : Approx u α) :
    SantaClaus.Approx u α := by
  rcases h with ⟨hα, M, A, d, hM⟩
  obtain ⟨P,E,e,_,hP⟩ := positiveOptMachine
  obtain ⟨N,C,k,_,hN⟩ := guardedCall id_mem_FP P M
  let K := 2*k+e+d
  refine ⟨hα,N,C*8^k+E+A,K,?_⟩
  intro I
  let L : ℝ := (bits I.val : ℝ)+1
  let positive := 0 < opt I.val
  obtain ⟨a,t,ht,htime,ha,hcorrect⟩ :
      ∃ (a : Alloc I.val) (t : ℝ), 0 ≤ t ∧ t ≤ (A : ℝ)*L^d ∧
        (positive → Runs M (encode I.val) (out I.val a) t) ∧
        (opt I.val : ℝ) ≤ α (sizeOfSC u I.val) *
          (score I.val (if positive then a else fun _ => none) : ℝ) := by
    by_cases hp : positive
    · obtain ⟨_,hr,a,rfl,ha⟩ := hM ⟨I.val,I.property,hp⟩
      exact ⟨a,_,(Runs.pos hr).le,le_rfl,fun _ => hr,by simpa [hp] using ha⟩
    · refine ⟨fun _ => none,0,le_rfl,by positivity,fun h => (hp h).elim,?_⟩
      simp only [ite_eq_right hp, score_empty, Rat.cast_zero, mul_zero]
      exact_mod_cast le_of_not_gt hp
  let answer : Alloc I.val := if positive then a else fun _ => none
  have hx : encode I.val ≠ [] := by simp [encode, pack, frame]
  have hr := hN I.val (encode I.val) a (decide positive) _ t rfl hx ht
    (hP I.val I.property) (fun hh => ha (of_decide_eq_true hh))
  refine ⟨out I.val answer, ?_, answer, rfl, hcorrect⟩
  have ho : (if decide positive then out I.val a else out I.val (fun _ => none)) =
      out I.val answer := by by_cases hh : positive <;> simp [answer, hh]
  rw [ho] at hr
  apply hr.mono
  have hpL : 1 ≤ L := by dsimp [L]; simp
  have hlen : (encode I.val).length ≤ (request I.val 0).length := by
    rw [request_size]
    unfold bits
    omega
  have ho := overheadBound I.val a 0 C k (encode I.val) hlen
  have hpow (j : ℕ) (hj : j ≤ K) : L^j ≤ L^K := pow_le_pow_right₀ hpL hj
  have h1 := mul_le_mul_of_nonneg_left (hpow (2*k) (by dsimp [K]; omega))
    (show (0 : ℝ) ≤ (↑(C * 8^k : ℕ) : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (hpow e (by dsimp [K]; omega))
    (show (0 : ℝ) ≤ E from by positivity)
  have h3 := mul_le_mul_of_nonneg_left (hpow d (by dsimp [K]; omega))
    (show (0 : ℝ) ≤ A from by positivity)
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at ho
  change _ ≤ (↑(C * 8^k + E + A) : ℝ) * L^K
  push_cast at h1 ho ⊢
  linarith

-- uses: positiveOptMachine Runs.comp
theorem accuracySchemeAll {u v : SizeMode} {c g : ℕ → ℕ} {p : ℕ → ℝ}
    (h : AccuracyScheme u v c g p) :
    ∃ C k : ℕ, 0 < C ∧
      SantaClaus.AccuracyScheme u v c (fun b => C * (g b + (b + 1) ^ k + 1)) p := by
  obtain ⟨M,d,hM⟩ := h
  obtain ⟨P,E,e,_,hP⟩ := positiveOptMachine
  obtain ⟨N,C,k,_,hN⟩ := guardedCall (fieldAt_fp id_mem_FP (UnaryFn.const 0)) P M
  let K := 2*k+e+d
  let J := C*8^k + E + 1
  refine ⟨J,k,by dsimp [J]; omega,N,K,?_⟩
  intro b hb
  obtain ⟨hc,hg,hp,hM⟩ := hM b hb
  refine ⟨hc, by dsimp [J]; positivity, hp, ?_⟩
  intro I hI
  let L : ℝ := (bits I : ℝ)+1
  let R : ℝ := (sizeOfSC v I : ℝ)^p b
  let α : ℝ := c b * (sizeOfSC u I : ℝ)^(1 / (b : ℝ))
  let positive := 0 < opt I
  have hsize : 1 ≤ sizeOfSC v I := by
    cases v with
    | agents => exact I.hn
    | goods => simp [sizeOfSC]
    | length =>
      apply Nat.one_le_iff_ne_zero.mpr
      simp [sizeOfSC, bits, encode, pack, frame]
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hsize) hp
  obtain ⟨a,t,ht,htime,ha,hcorrect⟩ :
      ∃ (a : Alloc I) (t : ℝ), 0 ≤ t ∧ t ≤ (g b : ℝ)*R*L^d ∧
        (positive → Runs M (request I b) (out I a) t) ∧
        (opt I : ℝ) ≤ α * (score I (if positive then a else fun _ => none) : ℝ) := by
    by_cases hp : positive
    · obtain ⟨a,hr,ha⟩ := hM I hI hp
      exact ⟨a,_,(Runs.pos hr).le,le_rfl,fun _ => hr,by simpa [hp,α] using ha⟩
    · refine ⟨fun _ => none,0,le_rfl,?_,fun h => (hp h).elim,?_⟩
      · exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      · simp only [ite_eq_right hp, score_empty, Rat.cast_zero, mul_zero]
        exact_mod_cast le_of_not_gt hp
  let answer : Alloc I := if positive then a else fun _ => none
  have hx : request I b ≠ [] := by simp [request, pack, frame]
  have hx' : fieldAt (request I b) 0 = encode I := by
    unfold request
    exact fieldAt_pack _ _ (by simp)
  have hcheck : Runs P (fieldAt (request I b) 0) [decide positive] ((E : ℝ)*L^e) := by
    rw [hx']
    exact hP I hI
  have hr := hN I (request I b) a (decide positive) _ t hx' hx ht hcheck
    (fun hh => ha (of_decide_eq_true hh))
  have hout : (if decide positive then out I a else out I (fun _ => none)) = out I answer := by
    by_cases hh : positive <;> simp [answer, hh]
  rw [hout] at hr
  refine ⟨answer,hr.mono ?_,hcorrect⟩
  have hpL : 1 ≤ L := by dsimp [L]; simp
  have hpow (j : ℕ) (hj : j ≤ K) : L^j ≤ L^K := pow_le_pow_right₀ hpL hj
  have ho := overheadBound I a b C k (request I b) le_rfl
  have hD : (↑(C*8^k : ℕ) : ℝ) ≤ J := by exact_mod_cast (show C*8^k ≤ J by dsimp [J]; omega)
  have hE : (E : ℝ) ≤ J := by exact_mod_cast (show E ≤ J by dsimp [J]; omega)
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by dsimp [J]; omega)
  have hbK : 2*k ≤ K := by dsimp [K]; omega
  have heK : e ≤ K := by dsimp [K]; omega
  have hdK : d ≤ K := by dsimp [K]; omega
  have h1 : (↑(C*8^k : ℕ) : ℝ) * ((b : ℝ)+1)^k * L^(2*k) ≤
      J * ((b : ℝ)+1)^k * R * L^K := by
    calc
      _ ≤ (J : ℝ) * ((b : ℝ)+1)^k * L^K :=
        mul_le_mul (by gcongr) (hpow _ hbK) (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hR) (by positivity)
  have h2 : (E : ℝ) * L^e ≤ J * R * L^K := by
    calc
      _ ≤ (J : ℝ) * L^K :=
        mul_le_mul hE (hpow _ heK) (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hR) (by positivity)
  have h3 : (g b : ℝ) * R * L^d ≤ J * (g b : ℝ) * R * L^K := by
    calc
      _ ≤ (g b : ℝ) * R * L^K := mul_le_mul_of_nonneg_left (hpow _ hdK)
        (mul_nonneg (by positivity) (by linarith))
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) hJ) (by linarith)) (by positivity)
  change _ ≤ (↑(J * (g b + (b+1)^k + 1) : ℕ) : ℝ) * R * L^K
  push_cast at ho h1 ⊢
  linarith

end SantaClaus.PositiveDomain
