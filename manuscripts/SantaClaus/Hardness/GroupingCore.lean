import SantaClaus.Hardness.GroupingRun
import SantaClaus.Hardness.EqualityMachine
import Algorithms.SC.SupportPermutation

/-! The uniform time and size bounds follow from the list compiler and the
allocation constructor. Both stages pay for writing their output. -/
noncomputable section
namespace SantaClaus.GroupingCore

def Prepared (s : Source) (t H : ℕ) (w : Word) : Prop :=
  (w = [] ∧ ¬s.yes) ∨ ∃ x : GapSource, w = gapBits x ∧ GapValid x ∧
    x.H = H ∧ x.K ^ x.d ≤ t ^ s.a ∧ (gapYes x ↔ s.yes)

def Builder (Q : Source → Prop) : Prop :=
  ∃ (P : Machine) (B D : ℕ), 0 < B ∧ ∀ s, Q s →
    ∀ t H : ℕ, 1 ≤ t → t ≤ s.k → t ≤ H → B * (s.x / t) ≤ H →
    ∃ w, Runs P (EqualityMachine.input s t H) w ((2 : ℝ)^((D : ℝ)*H)) ∧ Prepared s t H w

def Master : Prop :=
  ∃ (c C : ℝ) (M : Machine), 0 < c ∧ 0 < C ∧
    ∀ x : GapSource, GapValid x → x.K ^ x.d ≤ x.H →
    ∃ (I : Inst) (A : ℕ), GapOutput x I A c C ∧
      Runs M (gapBits x) (pack [encode I, natBits A]) ((2 : ℝ) ^ (C * x.H))

variable {s : Source} {t H B D L R : ℕ} {c C scale : ℝ}

-- uses: EqualityMachine.uniform
theorem equality : Builder EqualityMachine.Admissible := by
  obtain ⟨P,D,_,h⟩ := EqualityMachine.uniform
  refine ⟨P,24,D,by decide,?_⟩
  intro s hs t H ht htk htH hb
  obtain ⟨w,hw,h'|⟨x,hx,hv,he,hd,hk,hy⟩⟩ := h s hs t H ht htk htH (by simpa using hb)
  · exact ⟨_,hw, Or.inl h'⟩
  refine ⟨_,hw,Or.inr ⟨x,hx,hv,he,?_,hy⟩⟩
  rw [hd]
  have hpow := Nat.pow_le_pow_left hk 3
  rw [← pow_mul] at hpow
  rcases hs with ⟨q,rfl⟩ | ⟨g,rfl,_⟩ | ⟨k,e,rfl⟩ <;> exact hpow

-- uses: table_width EqualityMachine.pack_length
theorem size_bounds (u : SizeMode) (I : Inst) (A : ℕ) (h : I.n ≤ I.m) (h' : I.m ≤ 2*I.n) :
    I.n ≤ sizeOfSC u I ∧ sizeOfSC u I ≤ 2*I.n + (pack [encode I,natBits A]).length := by
  have hn := I.hn
  cases u with
  | agents => simp only [sizeOfSC]; omega
  | goods => simp only [sizeOfSC]; omega
  | length =>
    have htab := table_width (fun i : Fin I.n => tab fun g : Fin I.m => ratBits (I.v i g))
    simp only [sizeOfSC, bits,encode, EqualityMachine.pack_length]
    omega

-- uses:
theorem time (hH : 1 ≤ H) (hscale : ((L : ℝ)+3)*H ≤ R*scale) :
    5*(2 : ℝ)^((L : ℝ)*H) ≤ (2 : ℝ)^((R : ℝ)*scale) := by
  calc
    _ ≤ (2 : ℝ)^((L : ℝ)*H) * (2 : ℝ)^(3 : ℝ) := by
      rw [Real.rpow_ofNat]
      linarith [show 0 ≤ (2 : ℝ)^((L : ℝ)*H) by positivity]
    _ = (2 : ℝ)^((L : ℝ)*H+3) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith)

-- uses: time size_bounds
theorem estimates (_ht : 1 ≤ t) (hH : 1 ≤ H) (hs : scale ≤ H)
    (hscale : ((L : ℝ)+3)*H ≤ R*scale) (hc : 0 < c)
    (hr : 1 ≤ R*c) (hl : C ≤ L)
    {x : GapSource} (hv : GapValid x) (he : x.H = H) (hk : x.K ^ x.d ≤ t ^ s.a)
    {I : Inst} {A : ℕ} (ho : GapOutput x I A c C)
    (hw : ((pack [encode I,natBits A]).length : ℝ) ≤ (2 : ℝ)^(C*x.H)) :
    1 ≤ A ∧ (∀ u, scale ≤ R * lg (sizeOfSC u I) ∧ lg (sizeOfSC u I) ≤ R * scale) ∧
      scale ≤ R * lg A * (t : ℝ)^s.a := by
  obtain ⟨_,hnm,hmn,hn,hu,ha,_,_,_⟩ := ho
  have hk₀ := hv.1
  have hs' : scale ≤ (x.H : ℝ) := by rwa [he]
  have hx : 0 < x.H := by rwa [he]
  have hr' : scale ≤ (R : ℝ) * (c*x.H) := by
    rw [← mul_assoc]
    exact hs'.trans (le_mul_of_one_le_left (by positivity) hr)
  have hA : 1 ≤ A := by
    have h : (1 : ℝ) ≤ A := (Real.one_le_rpow (by norm_num) (by positivity)).trans ha
    exact_mod_cast h
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ)^(C*x.H) ≤ (2 : ℝ)^((L : ℝ)*H) := by
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le h₂.le
      (mul_le_mul_of_nonneg_right hl (by positivity))
  refine ⟨hA,?_,?_⟩
  · intro u
    obtain ⟨hlow,hup⟩ := size_bounds u I A hnm hmn
    have hp : 0 < (sizeOfSC u I : ℝ) := by exact_mod_cast (show 0 < sizeOfSC u I from I.hn.trans_le hlow)
    constructor
    · apply hr'.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.le_logb_iff_rpow_le h₂ hp).mpr (hn.trans (Nat.cast_le.mpr hlow))
    · apply (Real.logb_le_iff_le_rpow h₂ hp).mpr
      apply le_trans _ (time hH hscale)
      have hm : (sizeOfSC u I : ℝ) ≤ 2 * (I.n : ℝ) + (pack [encode I,natBits A]).length :=
        by exact_mod_cast hup
      linarith only [hm,hu,hw,hpow,
        show 0 ≤ (2 : ℝ)^((L : ℝ)*H) by positivity]
  · have ha' : c*x.H / (x.K : ℝ)^x.d ≤ lg A :=
      (Real.le_logb_iff_rpow_le h₂ (by positivity : 0 < (A : ℝ))).mpr ha
    have hA' : 0 ≤ lg A := Real.logb_nonneg h₂ (by exact_mod_cast hA)
    have hk' : (x.K : ℝ)^x.d ≤ (t : ℝ)^s.a := by exact_mod_cast hk
    rw [mul_assoc]
    apply hr'.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ((div_le_iff₀ (by positivity : 0 < (x.K : ℝ)^x.d)).mp ha').trans
      (mul_le_mul_of_nonneg_left hk' hA')

-- uses: time estimates Runs.length_le Runs.comp Runs.skipEmpty skipEmpty_nil Runs.mono
theorem amplify (ht : 1 ≤ t) (hH : 1 ≤ H) (hs : scale ≤ H)
    (hscale : ((L : ℝ)+3)*H ≤ R*scale) (hk : t^s.a ≤ H)
    (hc : 0 < c) (hr : 1 ≤ R*c) (hl : C ≤ L) (hd : D ≤ L)
    {M P : Machine} (hm : ∀ x : GapSource, GapValid x → x.K ^ x.d ≤ x.H →
      ∃ (I : Inst) (A : ℕ), GapOutput x I A c C ∧
        Runs M (gapBits x) (pack [encode I,natBits A]) ((2 : ℝ) ^ (C * x.H)))
    (hp : ∃ w, Runs P (EqualityMachine.input s t H) w ((2 : ℝ)^((D : ℝ)*H)) ∧ Prepared s t H w) :
    GroupingRun (compose P (skipEmpty M)) R s t H scale := by
  let W := (2 : ℝ)^((L : ℝ)*H)
  have h₁ : 1 ≤ W := Real.one_le_rpow (by norm_num) (by positivity)
  have hD : (2 : ℝ)^((D : ℝ)*H) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity))
  have hC : (2 : ℝ)^(C*H) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hl (by positivity))
  have hw : 5*W ≤ (2 : ℝ)^((R : ℝ)*scale) := time hH hscale
  obtain ⟨w,hp,⟨rfl,hn⟩|⟨x,rfl,hv,he,hk',hy⟩⟩ := hp
  · refine ⟨[],(hp.comp (skipEmpty_nil M)).mono ?_,Or.inl ⟨rfl,hn⟩⟩
    simp only [List.length_nil,Nat.cast_zero]
    linarith only [hD,h₁,hw]
  · have hxh : x.K^x.d ≤ x.H := by rw [he]; exact hk'.trans hk
    obtain ⟨I,A,ho,hrun⟩ := hm x hv hxh
    obtain ⟨ha,hu,hg⟩ := estimates ht hH hs hscale hc hr hl hv he hk' ho hrun.length_le
    have hn : gapBits x ≠ [] := by
      intro hz
      have hl := congrArg List.length hz
      simp only [gapBits, EqualityMachine.pack_length, List.length_nil] at hl
      omega
    obtain ⟨hi,hm,_,_,_,_,hA,hy',hn'⟩ := ho
    refine ⟨_,(hp.comp (hrun.skipEmpty hn)).mono ?_,
      Or.inr ⟨I,A,rfl,hi,hm,ha,hA,hu,hg,fun h => hy' (hy.mpr h),
        fun h => hn' (fun h' => h (hy.mp h'))⟩⟩
    rw [he]
    linarith only [hp.length_le,hD,hC,h₁,hw]

-- uses:
theorem parameters (hb : 0 < B) (ht : 1 ≤ t) (ha : (t : ℝ)^(s.a+1) ≤ s.x) :
    let H := ⌈(B : ℝ) * s.x / t⌉₊
    B * max (s.x / t) ((t : ℝ)^s.a) ≤ H ∧ s.x / t ≤ H ∧ (H : ℝ) ≤ (B+1)*(s.x/t) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
  rw [pow_succ] at ha
  have h : (t : ℝ)^s.a ≤ s.x / t := (le_div_iff₀ (by positivity : (0 : ℝ) < t)).mpr ha
  have h₁ := (one_le_pow₀ ht' (n := s.a)).trans h
  have h₀ : 0 ≤ s.x / t := by linarith
  rw [max_eq_left h, mul_div_assoc]
  have hlo := Nat.le_ceil ((B : ℝ)*(s.x/t))
  have hup := Nat.ceil_lt_add_one (show 0 ≤ (B : ℝ)*(s.x/t) by positivity)
  exact ⟨hlo,(le_mul_of_one_le_left h₀ hb').trans hlo, by linarith⟩

-- uses: parameters amplify
theorem combine {Q : Source → Prop} (builder : Builder Q) (master : Master) :
    ∃ (M : Machine) (C₀ C : ℕ), 0 < C₀ ∧ 0 < C ∧
      ∀ s : Source, Q s → ∀ t : ℕ, 1 ≤ t → t ≤ s.k →
      (∀ H : ℕ, C₀ * max (s.x / t) ((t : ℝ) ^ s.a) ≤ H →
        GroupingRun M C s t H H) ∧
      ((t : ℝ) ^ (s.a + 1) ≤ s.x →
        GroupingRun M C s t ⌈(C₀ : ℝ) * s.x / t⌉₊ (s.x / t)) := by
  obtain ⟨P,B,D,hB,hP⟩ := builder
  obtain ⟨c,C,M,hc,hC,hm⟩ := master
  let L := D + ⌈C⌉₊
  let R := (L+3)*(B+1) + ⌈1/c⌉₊
  have hd : D ≤ L := Nat.le_add_right _ _
  have hl : C ≤ L := (Nat.le_ceil C).trans
    (Nat.cast_le.mpr (show ⌈C⌉₊ ≤ L from Nat.le_add_left _ _))
  have hr : 1 ≤ (R : ℝ)*c := by
    rw [← div_le_iff₀ hc]
    exact (Nat.le_ceil (1/c)).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hrs : ((L : ℝ)+3)*(B+1) ≤ R := by
    exact_mod_cast (show (L+3)*(B+1) ≤ R from Nat.le_add_right _ _)
  refine ⟨compose P (skipEmpty M),B,R,hB,by unfold R; positivity,?_⟩
  intro s hs t ht hk
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have step (H : ℕ) (scale : ℝ) (h : B * max (s.x / t) ((t : ℝ)^s.a) ≤ H)
      (hscl : 0 ≤ scale) (hsH : scale ≤ H) (hHs : (H : ℝ) ≤ (B+1)*scale) :
      GroupingRun (compose P (skipEmpty M)) R s t H scale := by
    have ha : t^s.a ≤ H := by
      have := ((le_mul_of_one_le_left (by positivity) hb').trans
        (mul_le_mul_of_nonneg_left (le_max_right (s.x/t) ((t : ℝ)^s.a))
          (Nat.cast_nonneg B))).trans h
      exact_mod_cast this
    have hth := (Nat.le_self_pow (show s.a ≠ 0 by cases s <;> simp [Source.a]) t).trans ha
    have hp := hP s hs t H ht hk hth
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg B)).trans h)
    have hcost : ((L : ℝ)+3)*H ≤ R*scale := by
      apply (mul_le_mul_of_nonneg_left hHs (by positivity : 0 ≤ (L : ℝ)+3)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hrs hscl
    exact amplify ht (ht.trans hth) hsH hcost ha hc hr hl hd hm hp
  constructor
  · intro H h
    exact step H H h (by positivity) le_rfl
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · intro ha
    obtain ⟨hh,hsH,hHs⟩ := parameters hB ht ha
    have h₀ : 0 ≤ s.x := (show (0 : ℝ) ≤ (t : ℝ)^(s.a+1) by positivity).trans ha
    exact step _ _ hh (by positivity) hsH hHs

end SantaClaus.GroupingCore
