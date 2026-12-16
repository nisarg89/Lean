import SantaClaus.Applications.RandomBuilder
import SantaClaus.Applications.RandomSweep

/-! Instantiate the approximation scheme at each candidate group count. -/
noncomputable section
namespace SantaClaus
open Complexity Trial
open scoped ENNReal

structure RandomScheme (u : SizeMode) (c g : ℕ → ℕ) (p : ℕ → ℝ) where
  M : RandomMachine
  δ : ℝ
  d : ℕ
  positive : ∀ b, 0 < b → 0 < c b ∧ 0 < g b ∧ 0 ≤ p b
  run : ∀ I : Inst, Restricted I → ∀ b : ℕ, 0 < b →
    RandomScore M (request I b) I (c b * (sizeOfSC u I : ℝ) ^ (1 / (b : ℝ))) δ ∧
    MeanTime M (request I b) ≤ ENNReal.ofReal
      (g b * (sizeOfSC u I : ℝ) ^ p b * (bits I + 1 : ℝ)^d)

def accuracyPacket (a : ℕ) (z : Word) := packetOf a (Trial.input true z) (frameRest z)

variable {u : SizeMode} {c g : ℕ → ℕ} {p : ℕ → ℝ} (F : RandomScheme u c g p)
  {X : Type} {raw : X → Word} {s : X → Source}

-- uses: Trial.input_fp packetOf_fp
theorem accuracyPacket_fp (a : ℕ) : accuracyPacket a ∈ FP := by
  exact packetOf_fp a (Trial.input_fp true) frameRest_fp

theorem TrialClaim.mono {M : RandomMachine} {check : Word → Bool} {P : Prop}
    {w : Word} {T U : ℝ} (h : TrialClaim M check P w T) (hle : T ≤ U) :
    TrialClaim M check P w U := by
  rcases h with h|h|⟨x,y,a,he,ha,ht,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨x,y,a,he,ha,ht.trans (ENNReal.ofReal_le_ofReal hle),h⟩)

-- uses: frame_split fieldAt_pack packetOf_request
theorem accuracyPacket_request (a b : ℕ) (I : Inst) {A : ℕ} (hA : A ≤ I.n) :
    accuracyPacket a (frame (natBits b) ++ request I A) = scorePacket (request I b) I A a := by
  have he : fieldAt (request I A) 0 = encode I :=
    fieldAt_pack [encode I,natBits A] 0 (by simp)
  have hw : (request I A).length ≠ 0 := by simp [request,pack,frame]
  simp only [accuracyPacket,Trial.input,(frame_split _ _).1,(frame_split _ _).2,
    ite_eq_right hw,ite_true,he]
  exact packetOf_request a (request I b) _ hA

-- uses: Trial.accuracy_pos Trial.margin Trial.cost_hi sizeOfSC_pos accuracyPacket_request scoreTrialClaim frame_split
theorem RandomScheme.packet (B : Builder) {s : Source} {t H b a : ℕ} {w : Word}
    {check : Word → Bool} (hc : ScoreCheck check) (ha : MinGroup.Chance a 1 F.δ)
    (h : Result s B.C t H w) (ht : 1 ≤ t) (hb : b = accuracy B.C s.a t)
    (hr : reserve B.C s.a t (c b) ≤ H) :
    let D := cost B.C H (p b) (g b)
    TrialClaim F.M check s.yes (accuracyPacket a (frame (natBits b) ++ w)) (D * (D+1)^F.d) := by
  subst b
  let b := accuracy B.C s.a t
  have hb : 0 < b := accuracy_pos B.pos ht
  obtain ⟨hcb,_,hpb⟩ := F.positive b hb
  dsimp only
  rcases h with ⟨rfl,hn⟩|⟨I,A,rfl,hi,hm,hA,hAn,hs,hg,hy,hn⟩
  · exact .inr (.inl ⟨by simp only [accuracyPacket,(frame_split _ _).2,packetOf,List.length_nil,
      ite_true],hn⟩)
  · obtain ⟨_,hmargin⟩ := Trial.margin B.pos ht (sizeOfSC_pos u I) hA hr (hs u).1 (hs u).2 hg
    obtain ⟨hscore,htime⟩ := F.run I hi b hb
    have hn' : (1:ℝ) ≤ sizeOfSC u I := by exact_mod_cast sizeOfSC_pos u I
    have hrpow := Real.one_le_rpow hn' (show (0:ℝ) ≤ 1/(b:ℝ) by positivity)
    have hf := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hcb : (1:ℝ) ≤ c b) hrpow
    have hc' : (c b:ℝ) ≤ (2:ℝ)^(c b) := by exact_mod_cast (Nat.lt_two_pow_self (n:=c b)).le
    have hfactor := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans hrpow)) (by norm_num : (0:ℝ) ≤ 2)).trans hmargin
    change TrialClaim F.M check s.yes (accuracyPacket a (frame (natBits b) ++ request I A)) _
    rw [accuracyPacket_request _ _ _ hAn]
    exact scoreTrialClaim hc hscore ha (htime.trans (ENNReal.ofReal_le_ofReal
      (cost_hi hpb _ _ I u fun z => (hs z).2))) hi hm hA hAn hf hfactor hy hn

include F in
-- uses: Trial.prepare Trial.constructor_run Trial.with_source Trial.cost_lo Trial.accuracy_pos checkScore MinGroup.chance RandomScheme.packet accuracyPacket_fp Scale.Call.map Scale.Small.poly Scale.Small.mul Scale.Small.add Runs.mono Runs.pos TrialClaim.mono
theorem prepareRandom (B : Builder) {t : X → ℕ} (R : Read raw s t 6)
    (hc : Computable c) (chk : Trial.Check) :
    ∃ σ : ℕ → ℕ, ∀ T : Scale X, T.Small (fun x => (raw x).length) →
      T.Small (fun x => σ (parameter (a:=6) B (t x))) →
      T.Small (fun x => let b := parameter (a:=6) B (t x)
        cost B.C (height (a:=6) B c (s x) (t x)) (p b) (g b)) →
      RandomPlan T raw (fun x => (s x).yes) := by
  obtain ⟨σ,_,hrun⟩ := prepare B R hc
  obtain ⟨check,hfp,hcheck⟩ := checkScore chk
  obtain ⟨a,ha⟩ := MinGroup.chance F.δ (by norm_num : (0:ℝ) < 1)
  refine ⟨σ,?_⟩
  intro T hl hd hs
  let b := fun x => parameter (a:=6) B (t x)
  let H := fun x => height (a:=6) B c (s x) (t x)
  let D := fun x => cost B.C (H x) (p (b x)) (g (b x))
  have hp (x : X) : 0 ≤ p (b x) := (F.positive _ (accuracy_pos B.pos (R.start x))).2.2
  have hn (x : X) : 0 ≤ D x := by unfold D cost; positivity
  have hs' : T.Small D := hs
  obtain ⟨w,hu,hw⟩ := with_source (hrun T hl hd) (constructor_run B R c)
    (hs'.mono (fun x => cost_lo B.C (H x) (hp x) (g (b x))))
  let v := fun x => accuracyPacket a (frame (natBits (b x)) ++ w x)
  have hv : T.Call raw v := hu.map (accuracyPacket_fp a) (fun _ => rfl)
  obtain ⟨Q,r,hsmall,hQ⟩ := hv
  have hpow : T.Small (fun x => (D x + 1)^F.d) := by
    simpa only [Nat.cast_one,one_mul] using hs'.poly hn 1 F.d
  have hcost := hs'.mul hpow hn (fun x => pow_nonneg (add_nonneg (hn x) zero_le_one) _)
  refine ⟨Q,F.M,check,v,_,hfp,hsmall.add hcost,?_⟩
  intro x
  have hb : b x = accuracy B.C (s x).a (t x) := by rw [R.degree x]; rfl
  have hres : reserve B.C (s x).a (t x) (c (b x)) ≤ H x := by
    rw [R.degree x]
    exact Nat.le_add_left _ _
  have htrial := F.packet B hcheck ha (hw x) (R.start x) hb hres
  exact ⟨(hQ x).mono (le_add_of_nonneg_right (by unfold D cost; positivity)),
    htrial.mono (le_add_of_nonneg_left (hQ x).pos.le)⟩

include F in
-- uses: Trial.indexed_read prepareRandom Scale.self Scale.Small.mono planRace
theorem schemeRace (B : Builder) (R : Read raw s (fun x => (s x).k) 6)
    (hc : Computable c) (chk : Trial.Check) :
    ∃ σ : ℕ → ℕ, RandomRun (scaleAt B c g σ p raw s) raw (fun x => (s x).yes) := by
  obtain ⟨R'⟩ := indexed_read R
  obtain ⟨σ,hσ⟩ := prepareRandom F B R' hc chk
  let T := scaleAt B c g σ p raw s
  have hl : T.Small (fun z => (indexed raw z).length) := by
    apply T.self.mono
    intro z
    dsimp only [T,scaleAt,weight,cost]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one)
      (by positivity)
  refine ⟨σ,planRace hl (hσ T hl ?_ ?_)⟩
  · apply T.self.mono
    intro z
    dsimp only [T,scaleAt,weight,cost]
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) zero_le_one)
      (by positivity)
  · apply T.self.mono
    intro z
    dsimp only [T,scaleAt,weight]
    exact le_add_of_nonneg_left (by positivity)

end SantaClaus
