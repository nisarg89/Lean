import SantaClaus.Hardness.TrialFamily
import SantaClaus.Hardness.ScanControl
import Algorithms.SC.Poly
import Algorithms.SC.Scale

/-! Use one grouped source to answer a promise or to decide the source question. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity
open scoped Classical

def Check : Prop :=
  ∃ f : Word → Word, f ∈ FP ∧ ∀ (I : Inst) (A : ℕ) (a : Alloc I),
    1 ≤ A → A ≤ I.n → Restricted I → I.n ≤ I.m →
    f (frame (pack [encode I,natBits A]) ++ out I a) = [decide (1 / (A : ℚ) ≤ score I a)]

def prepared (s : Source) (t H b : ℕ) :=
  frame (natBits b) ++ pack [s.bits,natBits t,natBits H]

def Result (s : Source) (C t H : ℕ) (w : Word) :=
  (w = [] ∧ ¬s.yes) ∨ ∃ (I : Inst) (A : ℕ),
    w = pack [encode I,natBits A] ∧ Restricted I ∧ I.n ≤ I.m ∧
    1 ≤ A ∧ A ≤ I.n ∧ (∀ u, (H:ℝ) ≤ C * lg (sizeOfSC u I) ∧ lg (sizeOfSC u I) ≤ C * (H:ℝ)) ∧
    (H:ℝ) ≤ C * lg A * (t : ℝ) ^ s.a ∧ (s.yes → opt I = 1) ∧
      (¬s.yes → opt I < 1 / (A : ℚ))

def input (uniform : Bool) (z : Word) :=
  let w := frameRest z
  if w.length = 0 then [] else
  if uniform then pack [fieldAt w 0,frameBody z] else fieldAt w 0

def verdict (f : Word → Word) (z : Word) :=
  let w := frameRest (frameBody z)
  if w.length = 0 then [false] else f (frame w ++ frameRest z)

theorem input_fp (uniform : Bool) : input uniform ∈ FP := by
  have he := FPPred.eq (UnaryFn.length frameRest_fp) (UnaryFn.const 0)
  have hx := fieldAt_fp frameRest_fp (UnaryFn.const 0)
  cases uniform
  · exact he.ite_mem_FP (constFn_mem_FP []) hx
  · exact he.ite_mem_FP (constFn_mem_FP []) (Cobham.appendFn_mem_FP (frame_fp hx)
      (Cobham.appendFn_mem_FP (frame_fp frameBody_fp) (constFn_mem_FP [])))

theorem verdict_fp {f : Word → Word} (hf : f ∈ FP) : verdict f ∈ FP := by
  have hw := mem_FP_comp frameBody_fp frameRest_fp
  exact (FPPred.eq (UnaryFn.length hw) (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP [false]) (mem_FP_comp (Cobham.appendFn_mem_FP (frame_fp hw) frameRest_fp) hf)

theorem with_source {X : Type} {T : Scale X} {raw : X → Word} {C : ℕ} {M : Machine}
    {s : X → Source} {t H b : X → ℕ}
    (hp : T.Call raw (fun x => prepared (s x) (t x) (H x) (b x)))
    (hg : ∀ x, GroupingRun M C (s x) (t x) (H x) (H x))
    (hc : T.Small (fun x => (2:ℝ)^(C * (H x:ℝ)))) :
    ∃ w : X → Word, T.Call raw (fun x => frame (natBits (b x)) ++ w x) ∧
      ∀ x, Result (s x) C (t x) (H x) (w x) := by
  unfold GroupingRun at hg
  choose w hr hs using hg
  have hG : T.Call (fun x => pack [(s x).bits,natBits (t x),natBits (H x)]) w :=
    ⟨M,_,hc,hr⟩
  have h₁ := Scale.fp hp.size frameRest_fp
    (b := fun x => pack [(s x).bits,natBits (t x),natBits (H x)])
    (fun x => (frame_split _ _).2)
  have h₂ := hp.extend (h₁.trans hG)
  refine ⟨w,h₂.map (Cobham.appendFn_mem_FP
    (frame_fp (mem_FP_comp frameBody_fp frameBody_fp)) frameRest_fp) ?_,hs⟩
  intro x
  simp only [Function.comp_apply,prepared,(frame_split _ _).1,(frame_split _ _).2]

variable {u v : SizeMode} {e g : ℕ → ℕ} {p : ℕ → ℝ} (F : Family u v e g p)

theorem Family.test {s : Source} {C t H b : ℕ} {w : Word} (h : Result s C t H w)
    (hC : 0 < C) (ht : 1 ≤ t) (hb : b = accuracy C s.a t)
    (hr : reserve C s.a t (e b) ≤ H) (f : Word → Word)
    (hf : ∀ (I : Inst) (A : ℕ) (a : Alloc I), 1 ≤ A → A ≤ I.n → Restricted I → I.n ≤ I.m →
      f (frame (pack [encode I,natBits A]) ++ out I a) = [decide (1 / (A : ℚ) ≤ score I a)]) :
    let z := frame (natBits b) ++ w
    let B := cost C H (p b) (g b)
    ∃ y, Runs (skipEmpty F.M) (input F.uniform z) y (B * (B+1)^F.d + 1) ∧
      verdict f (frame z ++ y) = [decide s.yes] := by
  subst b
  let b := accuracy C s.a t
  let B := cost C H (p b) (g b)
  have hpos : 0 < b := accuracy_pos hC ht
  have hp := F.positive b hpos
  dsimp only
  rcases h with ⟨rfl,hn⟩ | ⟨I,A,rfl,hI,hm,ha,hA,hs,hg,hy,hn⟩
  · refine ⟨[],?_,?_⟩
    · have hq : input F.uniform (frame (natBits b) ++ []) = [] := by
        simp only [input,(frame_split _ _).2,List.length_nil,ite_true]
      rw [hq]
      exact (skipEmpty_nil _).mono (le_add_of_nonneg_left (by unfold cost; positivity))
    · simp only [verdict,(frame_split _ _).1,(frame_split _ _).2,List.length_nil,ite_true,
        decide_eq_false hn]
  obtain ⟨he,hmarg⟩ := margin hC ht (sizeOfSC_pos u I) ha hr (hs u).1 (hs u).2 hg
  obtain ⟨a,r,run,hr₁,hr₂,hok⟩ := F.run b hpos I hI he
  have htest := gapThreshold ha hy hn hr₁
    ((mul_le_mul_of_nonneg_left hr₂ (by norm_num : (0:ℝ) ≤ 2)).trans hmarg) a hok
  let w := pack [encode I,natBits A]
  have hw : w.length ≠ 0 := by simp [w,pack,frame]
  refine ⟨out I a,?_,?_⟩
  · have hq : input F.uniform (frame (natBits b) ++ w) = ask F.uniform I b := by
      simp only [input, (frame_split _ _).1,(frame_split _ _).2, if_neg hw]
      rw [show fieldAt w 0 = encode I from fieldAt_pack _ 0 (by simp)]
      rfl
    have hnon : ask F.uniform I b ≠ [] := by
      cases F.uniform <;> simp [ask,request,encode,pack,frame]
    rw [hq]
    exact (run.skipEmpty hnon).mono
      (add_le_add_left (cost_hi hp _ _ I v (fun z => (hs z).2)) _)
  · change verdict f (frame (frame (natBits b) ++ w) ++ out I a) = _
    simp only [verdict,(frame_split _ _).1,(frame_split _ _).2,if_neg hw]
    rw [hf I A a ha hA hI hm]
    exact congrArg (fun b => [b]) (decide_eq_decide.mpr htest)

include F in
theorem Family.decision {X : Type} {T : Scale X} {raw : X → Word} {C : ℕ} {M : Machine}
    {s : X → Source} {t H b : X → ℕ}
    (chk : Check) (hC : 0 < C) (ht : ∀ x, 1 ≤ t x)
    (hb : ∀ x, b x = accuracy C (s x).a (t x))
    (hr : ∀ x, reserve C (s x).a (t x) (e (b x)) ≤ H x)
    (hp : T.Call raw (fun x => prepared (s x) (t x) (H x) (b x)))
    (hg : ∀ x, GroupingRun M C (s x) (t x) (H x) (H x))
    (hc : T.Small (fun x => cost C (H x) (p (b x)) (g (b x)))) :
    T.Call raw (fun x => [decide (s x).yes]) := by
  obtain ⟨f,hf,htest⟩ := chk
  let B (x : X) := cost C (H x) (p (b x)) (g (b x))
  have hpos (x : X) : 0 < b x := (hb x).symm ▸ accuracy_pos hC (ht x)
  have hnon (x : X) : 0 ≤ B x := by unfold B cost; positivity
  obtain ⟨w,h₁,hs⟩ := with_source hp hg
    (hc.mono (fun x => cost_lo _ _ (F.positive _ (hpos x)) _))
  choose y hruns hek using fun x => F.test (hs x) hC (ht x) (hb x) (hr x) f htest
  have hpow : T.Small (fun x => (B x + 1)^F.d) := by
    simpa only [Nat.cast_one,one_mul] using hc.poly hnon 1 F.d
  have hcost : T.Small (fun x => B x * (B x + 1)^F.d + 1) := by
    simpa only [Nat.cast_one] using (hc.mul hpow hnon
      (fun x => pow_nonneg (add_nonneg (hnon x) zero_le_one) _)).add (T.const 1)
  let z (x : X) := frame (natBits (b x)) ++ w x
  have ha : T.Call (fun x => input F.uniform (z x)) y := ⟨_,_,hcost,hruns⟩
  have hq := Scale.fp h₁.size (input_fp F.uniform) (b := fun x => input F.uniform (z x))
    (fun _ => rfl)
  exact (h₁.extend (hq.trans ha)).map (verdict_fp hf) hek

end SantaClaus.Trial
