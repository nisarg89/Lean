import SantaClaus.Hardness.RoundedPower
import SantaClaus.Hardness.RateCompiler
import SantaClaus.Hardness.ListRead
import SantaClaus.Hardness.ListLengths

/-! The selected grouping parameter is one of two binary power estimates
with an explicit unary cap. The same machine covers all five source tags. -/
noncomputable section
namespace SantaClaus.ListRound
open PowerControl RateCompiler RoundedPower Complexity
open scoped Classical

def basis (s : Source) := s.k * roundsLog s.V
def read (w : Word) := ListRead.k w * roundsLog (ListRead.V w)
def raw (s : Source) (m n : ℕ) := frame (frame s.bits ++ natBits m) ++ natBits n

def write (D a : ℕ) (w m : Word) :=
  let t := cappedNat m (ListRead.k w)
  pack [w,natBits t,natBits (height D a (ListRead.k w) (ListRead.V w) t)]

def output (D : ℕ) (w : Word) :=
  let v := frameBody w
  let z := frameBody v
  if ListRead.a z = 4 then write D 4 z (frameRest v) else write D 6 z (frameRest w)

variable {ε : ℝ} {s : Source} {X : Type} {src : X → Source} {D m n : ℕ}

-- uses: ListRead.params_fp roundsLog_eq
theorem read_fp : UnaryFn read := by
  obtain ⟨hk,hv,_⟩ := ListRead.params_fp
  unfold read
  simp_rw [roundsLog_eq]
  exact hk.mul ((UnaryFn.const 2).clog ((UnaryFn.const 2).mul hv))

-- uses: ListRead.exact_read
theorem read_eq (hs : ListRead.Clean s) : read s.bits = basis s := by
  obtain ⟨hk,hv,_⟩ := ListRead.exact_read hs
  rw [read,hk,hv]
  rfl

-- uses: roundsLog_bounds ListLengths.positive
theorem basis_pos (hk : 1 ≤ s.k) : 1 ≤ basis s := by
  exact Nat.mul_pos hk (roundsLog_bounds (ListLengths.positive hk)).2.2.2.1

-- uses: ListRead.params_fp RateCompiler.setup_fp cappedNat_fp
theorem write_fp (D a : ℕ) {w m : Word → Word} (hw : w ∈ FP) (hm : m ∈ FP) :
    (fun z => write D a (w z) (m z)) ∈ FP := by
  obtain ⟨hk,hv,_⟩ := ListRead.params_fp
  exact setup_fp D a hw (hk.comp hw) (hv.comp hw) (cappedNat_fp hm (hk.comp hw))

-- uses: write_fp ListRead.params_fp frameBody_fp frameRest_fp
theorem output_fp (D : ℕ) : output D ∈ FP := by
  have v := mem_FP_comp frameBody_fp frameBody_fp
  have ht := ListRead.params_fp.2.2.comp v
  exact (FPPred.eq ht (UnaryFn.const 4)).ite_mem_FP
    (write_fp D 4 v (mem_FP_comp frameBody_fp frameRest_fp)) (write_fp D 6 v frameRest_fp)

-- uses: roundsLog_bounds ListLengths.positive RateCompiler.size PowerControl.split RateCompiler.degree
theorem choice (hε : 0 < ε) (hk : 1 ≤ s.k)
    (hr : Rounded (ε/(s.a+ε)) (basis s) m) : Choice ε s (min m s.k) := by
  have hv := ListLengths.positive hk
  obtain ⟨_,hl,hu,_,_⟩ := roundsLog_bounds hv
  have hb : s.x ≤ (basis s:ℝ) := by
    rw [basis,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  have hb' : (basis s:ℝ) ≤ 2*s.x := by
    rw [basis,Nat.cast_mul,Source.x,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  have hx := RateCompiler.size hk hv
  have ha := (degree s).1
  let p := ε/((s.a:ℝ)+ε)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) s.a]
  have hn : count s.x s.a ε ≤ m :=
    (Real.rpow_le_rpow (zero_le_one.trans hx) hb hp).trans hr.1
  have h₁ := (PowerControl.split hx ha hε).1
  have hm : 1 ≤ m := by exact_mod_cast h₁.trans hn
  refine ⟨le_min hm hk,min_le_right _ _,?_,?_⟩
  · apply ((Nat.cast_le.mpr (min_le_left m s.k)).trans hr.2).trans
    have h := Real.rpow_le_rpow (by positivity) hb' hp
    rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hx)] at h
    have h₂ := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp').trans_eq
      (Real.rpow_one _)
    have h₃ : 0 ≤ s.x^p := Real.rpow_nonneg (zero_le_one.trans hx) _
    have h₄ := mul_le_mul_of_nonneg_right h₂ h₃
    change 2 * (basis s:ℝ)^p ≤ 4 * s.x^p
    linarith only [h,h₄]
  · rcases le_total s.k m with h|h
    · exact Or.inl (min_eq_right h)
    · right
      rw [min_eq_left h]
      linarith only [hn,h₁]

-- uses: ListRead.exact_read frame_split
theorem output_eq (hs : ListRead.Clean s) :
    output D (raw s m n) = setup D s (min (if s.a = 4 then m else n) s.k) := by
  obtain ⟨hk,hv,ha⟩ := ListRead.exact_read hs
  have hd : s.a = 4 ∨ s.a = 6 := by
    cases s <;> simp_all only [ListRead.Clean,Source.a] <;> decide
  unfold output raw write setup
  simp only [(frame_split _ _).1,(frame_split _ _).2,hk,hv,ha,cappedNat,natBits,Nat.fromBitsLE_bits]
  rcases hd with h|h <;> simp only [h,↓reduceIte]
  rfl

-- uses: read_eq read_fp basis_pos RoundedPower.retain Poly.bind Poly.map frame_split
theorem round (h₄ : PowerRounding (ε/(4+ε))) (h₆ : PowerRounding (ε/(6+ε)))
    (hc : ∀ x, ListRead.Clean (src x)) (hk : ∀ x, 1 ≤ (src x).k) :
    Poly (fun x => (src x).bits) (fun x w => ∃ m n,
      w = raw (src x) m n ∧ Rounded (ε/(4+ε)) (basis (src x)) m ∧
        Rounded (ε/(6+ε)) (basis (src x)) n) := by
  have h₁ := RoundedPower.retain (raw := fun x => (src x).bits)
    (n := fun x => basis (src x)) read_fp (fun x => read_eq (hc x))
    (fun x => basis_pos (hk x)) h₄
  apply h₁.bind
  let Y := {p : X × Word // ∃ m, p.2 = frame (src p.1).bits ++ natBits m ∧
    Rounded (ε/(4+ε)) (basis (src p.1)) m}
  have hi (p : Y) : read (frameBody p.val.2) = basis (src p.val.1) := by
    obtain ⟨m,hm,_⟩ := p.property
    rw [hm,(frame_split _ _).1,read_eq (hc _)]
  have h₂ := RoundedPower.retain (raw := fun p : Y => p.val.2)
    (n := fun p => basis (src p.val.1)) (read_fp.comp frameBody_fp) hi
    (fun p => basis_pos (hk _)) h₆
  apply h₂.map
  rintro p w ⟨n,hw,hn⟩
  obtain ⟨m,hm,h⟩ := p.property
  refine ⟨m,n,?_,h,hn⟩
  rw [hw,hm]
  rfl

-- uses: round output_fp output_eq choice Poly.bind poly_of_fp
theorem select (D : ℕ) (hε : 0 < ε)
    (h₄ : PowerRounding (ε/(4+ε))) (h₆ : PowerRounding (ε/(6+ε)))
    (hc : ∀ x, ListRead.Clean (src x)) (hk : ∀ x, 1 ≤ (src x).k) :
    Poly (fun x => (src x).bits) (fun x w => ∃ t, Choice ε (src x) t ∧ w = setup D (src x) t) := by
  apply (round h₄ h₆ hc hk).bind
  apply poly_of_fp (output_fp D)
  intro p
  obtain ⟨m,n,h,hm,hn⟩ := p.property
  rw [h,output_eq (hc _)]
  refine ⟨_,choice hε (hk _) ?_,rfl⟩
  have hs := hc p.val.1
  have hd : (src p.val.1).a = 4 ∨ (src p.val.1).a = 6 := by
    generalize src p.val.1 = s at hs ⊢
    cases s <;> simp_all only [ListRead.Clean,Source.a] <;> decide
  rcases hd with he|he
  · simpa only [he,Nat.cast_ofNat,↓reduceIte] using hm
  · simpa [he] using hn

end SantaClaus.ListRound
